#ifndef MUNCH_LIBS_DFA_INCLUDE_MUNCH_DFA_SPLIT_WINDOW_HPP
#define MUNCH_LIBS_DFA_INCLUDE_MUNCH_DFA_SPLIT_WINDOW_HPP

#include <cstddef>
#include <cstdint>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

#include "munch/dfa/simulator.hpp"

namespace munch::dfa
{
/**
 * @brief What a search for a shortest certified window found, shortest_split_window()'s over the cloud model or
 *        verifier::shortest_vocabulary_window()'s over a vocabulary: a shortest certified window, a proof that none
 *        exists, or an exhausted budget.
 */
struct Shortest_window
{
    /**
     * @brief How the search ended.
     */
    enum class Outcome : std::uint8_t
    {
        /**
         * @brief A shortest certified window was found.
         */
        found,

        /**
         * @brief No window of any length is certified, or, for verifier::shortest_vocabulary_window(), certified and
         *        contained in some completely tokenizable input.
         */
        none,

        /**
         * @brief The budget ran out before either was established.
         */
        budget
    };

    /**
     * @brief How the search ended.
     */
    Outcome outcome{Outcome::none};

    /**
     * @brief A shortest certified window, when one was found: for shortest_split_window() one is_split_window()
     *        certifies, its bytes one representative per class of bytes the tables do not tell apart, and for
     *        verifier::shortest_vocabulary_window() one certified and contained in some completely tokenizable input.
     */
    std::string window{};

    /**
     * @brief Its certified origin.
     */
    std::size_t origin{};
};

/**
 * @brief The number of search nodes shortest_split_window() visits before giving up unless told otherwise, a few
 *        hundred megabytes at a few thousand states.
 */
inline constexpr std::size_t shortest_window_budget{1U << 20U};

/**
 * @brief The cloud of hypotheses is_split_window() decides by, read a byte at a time: after each byte, whether the
 *        bytes read since the walk began are a certified split window, and at which origin.
 *
 * Each live state holds one of three statuses: empty; single, holding one hypothesis whose token began inside the bytes
 * read, with that origin kept beside it; or blocked, holding a hypothesis whose token began before them or more than
 * one. These are the split-windows paper's three statuses, which decide the cloud's verdict, and a single state's
 * origin moves with its one hypothesis, so after every byte the walk holds exactly the verdict is_split_window()
 * reaches on the bytes read: certified when no state is blocked and one alone is single, at that state's origin. The
 * walk is built and reset in constant time, since the cloud before the first byte, every live state blocked, is left
 * implicit, and the first step reads it off the simulator in time linear in the states; every later step reads each
 * occupied state a fixed number of times, and none sorts, so one walk decides every window beginning where it began, of
 * every length up to the bytes read, at a cost linear in the states plus those bytes times one more than the live
 * states, and is_split_window() is this walk read after the window's last byte, or where its cloud empties, since a
 * walk that empties stays empty, which no walk over a factor of a completely tokenizable input does. A reset returns
 * the walk to no bytes read, keeping its storage, so one walk serves every start a caller walks from.
 *
 * After the first byte the occupied states sit at the front of one array with room for every state, taken at the walk's
 * first step, each entry holding the state, whether it is blocked and a single state's origin. A step writes the next
 * cloud at that front over the entries it has read, since each state it reads moves to at most one, and a second array
 * keeps where each state was last written, which holds it in the next cloud exactly when that place lies in the part
 * written and the entry there names it. On x86-64 the two take 20 bytes for every state.
 */
class Window_walk
{
public:
    /**
     * @brief Constructs the walk over no bytes, every live state blocked, since every hypothesis began before them.
     * @param simulator The compiled token set; it must outlive the walk.
     */
    explicit Window_walk(const Simulator& simulator);

    /**
     * @brief Copies a walk, the copy going on from the same bytes read in storage of its own.
     * @param other The walk to copy.
     */
    Window_walk(const Window_walk& other) = default;

    /**
     * @brief Takes a walk's cloud and storage over, leaving the source with no hypothesis, as a walk whose cloud
     *        emptied, until it is reset.
     * @param other The walk to move from.
     */
    Window_walk(Window_walk&& other) noexcept;

    /**
     * @brief Returns the walk to no bytes read, every live state blocked, as constructed, in constant time, keeping its
     *        storage.
     */
    void reset();

    /**
     * @brief Reads one more byte into the cloud.
     *
     * Every hypothesis advances or dies; a token begins at this byte where some hypothesis accepted before it, and
     * reading from a non-re-entrant initial state begins one here too, whatever the hypothesis carried in.
     * @param byte The byte read.
     */
    void step(unsigned char byte);

    /**
     * @brief Returns whether some hypothesis survives the bytes read.
     * @return True while the cloud is nonempty.
     */
    [[nodiscard]] bool alive() const noexcept;

    /**
     * @brief Returns the origin at which the bytes read are certified, is_split_window()'s verdict on them.
     * @return The in-window origin every surviving hypothesis agrees on, or std::nullopt when the bytes read are
     *         refused.
     */
    [[nodiscard]] std::optional<std::size_t> certified() const noexcept;

private:
    /**
     * @brief An occupied state, blocked or single with the origin of its one hypothesis.
     */
    struct Occupant
    {
        /**
         * @brief The state, a number below 2^32 - 1, the bound the simulator's tables put on the states.
         */
        std::uint32_t state{0};

        /**
         * @brief Whether the state holds a hypothesis whose token began before the bytes read, or more than one.
         */
        bool blocked{};

        /**
         * @brief The origin of the one hypothesis of a single state, an offset into the bytes read.
         */
        std::size_t origin{0};
    };

    /**
     * @brief Reads the first byte into the cloud of every live state, blocked, taking the storage when the walk has
     *        none.
     *
     * Each live state's hypothesis advances or dies as in step(), and a token begins at this byte wherever the initial
     * state is live, since every live state is reachable from it and so some accepting state is live.
     * @param byte The byte read.
     */
    void first_step(unsigned char byte);

    /**
     * @brief The number of bytes read, the origin of a token that begins at the next byte; a walk moved from holds
     *        one, its cloud empty.
     */
    std::size_t read_{0};

    /**
     * @brief The compiled token set.
     */
    const Simulator& simulator_;

    /**
     * @brief Room for every state from the walk's first step on, the first count_ entries the states occupied after
     *        the bytes read.
     */
    std::vector<Occupant> occupied_{};

    /**
     * @brief The number of states occupied after the bytes read, and zero before the first byte, where the cloud is
     *        every live state, blocked, read off the simulator.
     */
    std::size_t count_{0};

    /**
     * @brief Where each state was last written in occupied_, by state, its place while it is occupied.
     */
    std::vector<std::uint32_t> places_{};
};

/**
 * @brief Decides whether the given byte string is a certified split window, returning the covering origin.
 *
 * A certified split window (W, o) promises: in every completely tokenizable input containing W, the token covering the
 * occurrence's final byte begins exactly o bytes into the occurrence. The certificate is conditional on occurrence; a
 * window no completely tokenizable input contains satisfies it vacuously, and this decision does not establish that an
 * occurrence exists. A caller that has just found W in its input at hand holds that occurrence, and on completely
 * tokenizable input the promise applies to it directly; on malformed input the promise carries nothing at all.
 *
 * The decision runs the conservative cloud model over the compiled tables, a set of hypotheses about where the scan
 * could be that only ever over-approximates the true state: every live state starts as a hypothesis whose token began
 * before the window, each byte advances hypotheses deterministically, a fresh token may begin exactly where some
 * represented history just ended one, and reading from a non-re-entrant initial state begins a token at that offset.
 * The window is certified when every surviving hypothesis agrees on one in-window origin. A refusal is model-relative:
 * the model deliberately refuses some windows a greedy scanner would allow, and refusal never proves that no
 * certificate exists semantically. On non-empty token sets this coincides at length one with is_split_point(), a
 * nullable set being decided through the positive-width equivalent the simulator compiled, and an empty token set
 * refuses everything on both sides.
 * @param simulator The compiled token set.
 * @param window The byte string to decide.
 * @return The in-window origin every covering token begins at, or std::nullopt when the window is refused.
 */
[[nodiscard]] std::optional<std::size_t> is_split_window(const Simulator& simulator, std::string_view window);

/**
 * @brief Finds, by an exact search rather than by trying candidates, a shortest window is_split_window() certifies.
 *
 * The search follows one origin from the moment a token may begin, the support of every other hypothesis beside it, and
 * before any origin is chosen the support of all of them: the cloud of is_split_window() with the origins forgotten
 * except the one that is to survive. A window is certified exactly when that origin outlives every other hypothesis,
 * and two hypotheses that share a state never separate again, so a collision ends the path. The nodes are at most
 * (n + 2) 2^(n - 1) for n live states, and a shortest window is shorter than that; a family of token sets needs windows
 * longer than any polynomial in the states, and whether a certified window exists is PSPACE-complete, so the budget
 * bounds the nodes visited, and running out is reported as such, never as an answer. A node costs about a state count
 * over eight bytes, so the default budget holds a few hundred megabytes at a few thousand states; a caller with less to
 * spare passes less. A window found is as is_split_window() would certify it, conditional on occurrence like every
 * window certificate.
 * @param simulator The compiled token set.
 * @param budget The most search nodes visited before the search gives up; zero visits none.
 * @return A shortest certified window with its origin, Outcome::none when no window of any length is certified, or
 *         Outcome::budget when the search stopped first.
 */
[[nodiscard]] Shortest_window shortest_split_window(
        const Simulator& simulator, std::size_t budget = shortest_window_budget);

} // namespace munch::dfa

#endif // MUNCH_LIBS_DFA_INCLUDE_MUNCH_DFA_SPLIT_WINDOW_HPP
