#ifndef MUNCH_LIBS_CORE_INCLUDE_MUNCH_CORE_WINDOW_PLANNER_HPP
#define MUNCH_LIBS_CORE_INCLUDE_MUNCH_CORE_WINDOW_PLANNER_HPP

#include <algorithm>
#include <compare>
#include <cstddef>
#include <functional>
#include <iterator>
#include <limits>
#include <map>
#include <optional>
#include <ranges>
#include <string>
#include <string_view>
#include <utility>

#include "munch/common/concepts.hpp"
#include "munch/dfa/simulator.hpp"
#include "munch/dfa/split_window.hpp"

namespace munch::core
{
/**
 * @brief The window search behind Lexer::chunk_boundaries_with_windows() and next_certified_evidence(): where in an
 *        input a certified split window first licenses a cut.
 *
 * One planner lives for one plan, over one input and one token set, and holds that plan's state alone, the window
 * budget, the memo and the barren offset; the token set, the input and any walk a caller lends are handed in with each
 * question, so the planner owns nothing it could outlive. From each start it tries, it reads one dfa::Window_walk byte
 * by byte, which decides the window lengths at that start in one pass, ascending until the first certifies, and it
 * remembers what each walk found by the bytes the walk read, every walk that had the whole budget before it and, while
 * those come to at most the input's bytes, a walk nearer the input's end that certified or whose cloud emptied, so a
 * start whose bytes begin with a remembered spelling costs a lookup and leaves the walk unread, and a walk the input's
 * end cut short alive is not remembered, so its spelling is walked again unless a remembered spelling begins it; and
 * when the token set proved a mandatory core it searches only where the core occurs, tightening the barren offset
 * across calls so that targets falling in a tail already proved occurrence-free refuse without rescanning it. Since the
 * memo is a fact about the token set and the barren offset one about the input scanned for its core, a planner asked
 * about another token set, or about another input once a scan has tightened the barren offset, can answer wrongly. Byte
 * certificates are not its business: the callers decide when windows are consulted at all.
 */
class Window_planner
{
public:
    /**
     * @brief Constructs a planner whose searches try windows of two to four bytes, longest_window.
     */
    Window_planner() = default;

    /**
     * @brief Constructs a planner whose searches try windows of two to the given number of bytes, the window budget.
     *
     * A budget above four lets the searches find windows the default misses, each walk reading up to the budget's bytes
     * from its start; under two no window is tried and every search finds nothing. The budget
     * std::numeric_limits<std::size_t>::max() is the unrestricted one, under which every walk may read to the input's
     * end.
     * @param longest The longest window the searches try, in bytes.
     */
    explicit Window_planner(std::size_t longest) noexcept;

    /**
     * @brief Returns the first window beginning at a position that certifies: lengths ascending from two to the budget,
     *        first certificate wins.
     *
     * The walk from the position is read after every byte, so each length's decision is is_split_window()'s on the
     * bytes read, and a walk whose cloud empties ends there, since every longer window is then refused.
     * @tparam Iterator Random access iterator type.
     * @param simulator The token set the plan is for.
     * @param begin Iterator to the beginning of the input.
     * @param size The input's size.
     * @param at The position the window begins at; at or past the input's size finds nothing, as the searches beginning
     *        at an offset have it.
     * @return The certified origin and the window's length, or std::nullopt when no window there certifies.
     */
    template <common::concepts::Random_access_byte_iterator Iterator>
    [[nodiscard]] std::optional<std::pair<std::size_t, std::size_t>> window_at(
            const dfa::Simulator& simulator, Iterator begin, const std::size_t size, const std::size_t at)
    {
        std::optional<dfa::Window_walk> cloud{};

        return window_at(simulator, cloud, begin, size, at);
    }

    /**
     * @brief Returns window_at(simulator, begin, size, at) read off a walk the caller keeps, so that one walk and its
     *        storage serve every position a caller tries.
     *
     * A spelling that begins with one the planner remembers is answered from its memo and leaves the walk as it was;
     * any other is walked, the walk built when the caller holds none and reset otherwise.
     * @tparam Iterator Random access iterator type.
     * @param simulator The token set the plan is for.
     * @param cloud The walk over that token set, or none until a spelling is first walked.
     * @param begin Iterator to the beginning of the input.
     * @param size The input's size.
     * @param at The position the window begins at, as for window_at(simulator, begin, size, at).
     * @return As for window_at(simulator, begin, size, at).
     */
    template <common::concepts::Random_access_byte_iterator Iterator>
    [[nodiscard]] std::optional<std::pair<std::size_t, std::size_t>> window_at(
            const dfa::Simulator& simulator, std::optional<dfa::Window_walk>& cloud, Iterator begin,
            const std::size_t size, const std::size_t at)
    {
        const auto [window, alive_at_end]{walk(simulator, cloud, begin, size, at)};

        return window;
    }

    /**
     * @brief Returns the first cut a certified window licenses at or after a floor: the occurrence plus the certified
     *        origin, in the exhaustive walk's position-then-length order whether or not a core filters the walk.
     *
     * A walk that reads to the input's end with its cloud alive and nothing certified ends the search: by the cloud's
     * left closure every window beginning after its start and certified would have certified the walk's own bytes up to
     * that window's end, so no later start certifies. The search goes on to the next start only when a walk's cloud
     * empties, which proves the input malformed, or when the budget ends the walk before the input's end. So at a
     * budget of at least the bytes from the floor to the input's end, on an input whose cloud from the floor stays
     * nonempty, as every completely tokenizable input's does, the search walks at most once: from the floor until the
     * least end of a certified window of two bytes or more beginning at or after it, its cut then the least such
     * window's anchor, or, where none exists, at most once to the input's end, from the floor itself unless a core
     * filters the walk. The first byte of a walk costs time linear in the states and each later one time linear in one
     * more than the live states, and each start a lookup in the memo.
     * @tparam Iterator Random access iterator type.
     * @param simulator The token set the plan is for.
     * @param begin Iterator to the beginning of the input.
     * @param size The input's size.
     * @param floor The position the search starts at; at or past the input's size no window begins at or after it, so
     *        the search finds nothing, as the search at one position has it.
     * @return The cut, or std::nullopt when no window at or after the floor certifies.
     */
    template <common::concepts::Random_access_byte_iterator Iterator>
    [[nodiscard]] std::optional<std::size_t> cut(
            const dfa::Simulator& simulator, Iterator begin, const std::size_t size, const std::size_t floor)
    {
        std::optional<dfa::Window_walk> cloud{};

        return cut(simulator, cloud, begin, size, floor);
    }

    /**
     * @brief Returns cut(simulator, begin, size, floor) read off a walk the caller keeps, so that one walk and its
     *        storage serve every target of a plan.
     *
     * Each start the search tries is answered as window_at(simulator, cloud, begin, size, at) answers it.
     * @tparam Iterator Random access iterator type.
     * @param simulator The token set the plan is for.
     * @param cloud The walk over that token set, or none until a spelling is first walked.
     * @param begin Iterator to the beginning of the input.
     * @param size The input's size.
     * @param floor The position the search starts at, as for cut(simulator, begin, size, floor).
     * @return As for cut(simulator, begin, size, floor).
     */
    template <common::concepts::Random_access_byte_iterator Iterator>
    [[nodiscard]] std::optional<std::size_t> cut(
            const dfa::Simulator& simulator, std::optional<dfa::Window_walk>& cloud, Iterator begin,
            const std::size_t size, const std::size_t floor)
    {
        if (floor >= size || longest_ < shortest_window)
        {
            return std::nullopt;
        }

        return simulator.mandatory_core().empty() ? exhaustive(simulator, cloud, begin, size, floor) :
                                                    at_core(simulator, cloud, begin, size, floor);
    }

    /**
     * @brief The shortest window the searches try, two bytes. The bound is not a guard: a window of one byte certifies
     *        exactly when its byte is a split point, on every token set, nullable ones included, and windows are tried
     *        only where no byte certifies, by the plans when no byte is a split point and by the recovery search at a
     *        position whose byte is not one, so skipping length one is provably inert rather than something a test
     *        could pin.
     */
    static constexpr std::size_t shortest_window{2};

    /**
     * @brief The longest window the searches try unless the planner is constructed with another budget, four bytes. A
     *        grammar needing longer windows than the budget degrades to fewer chunks, never to a cut that is unsafe on
     *        a completely tokenizable input.
     */
    static constexpr std::size_t longest_window{4};

private:
    /**
     * @brief What the walk from one start found.
     */
    struct Walked
    {
        /**
         * @brief The first certified window's origin and length, or std::nullopt when none at the start certifies.
         */
        std::optional<std::pair<std::size_t, std::size_t>> window{};

        /**
         * @brief Whether the walk read its bytes with its cloud alive and certified nothing, as found had the input
         *        ended after them; walk() reports it only where those bytes reach the input's end.
         */
        bool alive_at_end{false};
    };

    /**
     * @brief The bytes a walk reads from one start, read where they lie in the input.
     * @tparam Iterator Random access iterator type.
     */
    template <common::concepts::Random_access_byte_iterator Iterator>
    struct Spelling
    {
        /**
         * @brief Iterator to the beginning of the input.
         */
        Iterator begin{};

        /**
         * @brief The position the spelling begins at.
         */
        std::size_t at{0};

        /**
         * @brief The number of bytes it holds.
         */
        std::size_t length{0};

        /**
         * @brief Orders the spelling against a remembered one byte by byte as unsigned char, the order of std::string,
         *        a spelling that begins with the remembered one being equivalent to it, so that a lookup reads the
         *        input only as far as it compares and copies none of it.
         *
         * Each remembered spelling stands for the interval of the spellings that begin with it, and since the
         * remembered spellings are prefix-free those intervals are disjoint, so the memo's order admits the lookup.
         * @param known A remembered spelling.
         * @return Equivalent when this spelling begins with the remembered one, and otherwise their lexicographic order
         *         as unsigned bytes.
         */
        [[nodiscard]] std::strong_ordering operator<=>(const std::string& known) const
        {
            const auto compared{std::min(length, known.size())};

            for (std::size_t offset{0}; offset < compared; ++offset)
            {
                const auto symbol{static_cast<unsigned char>(byte(begin, at + offset))};

                const auto stored{static_cast<unsigned char>(known[offset])};

                if (symbol != stored)
                {
                    return symbol <=> stored;
                }
            }

            return length < known.size() ? std::strong_ordering::less : std::strong_ordering::equal;
        }
    };

    /**
     * @brief What the walks remembered so far found, by the bytes they read, each as found had the input ended after
     *        those bytes.
     */
    using Memo_t = std::map<std::string, Walked, std::less<>>;

    /**
     * @brief Reads one input element as the scanners read it, through unsigned char, so every byte-domain element type
     *        reads as the same byte.
     *
     * Every byte a walk reads, and every byte a lookup compares with a remembered spelling, is read here, so the
     * iterator is taken by reference, since a libstdc++ debug-mode iterator registers each copy of itself with its
     * container, and indexed by its own difference type, the index a random access iterator takes when it is const.
     * @tparam Iterator Random access iterator type.
     * @param begin Iterator to the beginning of the input.
     * @param at The element's position.
     * @return The element as a char.
     */
    template <common::concepts::Random_access_byte_iterator Iterator>
    [[nodiscard]] static char byte(const Iterator& begin, const std::size_t at)
    {
        const auto offset{static_cast<std::iter_difference_t<Iterator>>(at)};

        const auto element{begin[offset]};

        const auto value{static_cast<unsigned char>(element)};

        return static_cast<char>(value);
    }

    /**
     * @brief Walks the cloud from one start for up to the budget's bytes, stopping at the first length of two or more
     *        after which the bytes read are certified, or where the cloud empties, unless the memo holds the answer.
     *
     * Whether a walk certifies, at which length and origin, and where its cloud empties, depends on the bytes it read
     * alone, so a walk that certified or emptied answers every later start whose bytes begin with the bytes it read,
     * however few bytes the input had left, and a walk that read the budget's bytes alive answers a start whose next
     * budget's bytes are those, while a walk the input's end cut short alive answers nothing, since past the input's
     * end it could still certify or empty. A walk with the whole budget before it is remembered by its bytes whatever
     * it found, as one with fewer before it is when it certified or emptied, while the spellings remembered from such
     * walks come to at most the input's size in all, which keeps them linear in the input where the emptied walks from
     * every start of a malformed input could hold quadratic bytes; a spelling left out is walked again and found the
     * same, so the bound changes no answer. The remembered spellings stay prefix-free: had a remembered spelling begun
     * a longer one, the walk over the longer would have ended at the shorter's end, where the shorter's walk certified
     * or emptied, or the shorter would hold the budget's bytes, which no walk passes, so at most one begins a start's
     * bytes and one lookup in the memo finds it. Before it is read the walk is built when the caller holds none and
     * reset otherwise, so one walk, and its storage, serves every start a caller tries.
     * @tparam Iterator Random access iterator type.
     * @param simulator The token set the plan is for.
     * @param cloud The walk over that token set, or none until a spelling is first walked.
     * @param begin Iterator to the beginning of the input.
     * @param size The input's size.
     * @param at The position the walk begins at; at or past the input's size it reads nothing.
     * @return The first certified window's origin and length, if any, and whether the walk ended alive at the input's
     *         end.
     */
    template <common::concepts::Random_access_byte_iterator Iterator>
    [[nodiscard]] Walked walk(
            const dfa::Simulator& simulator, std::optional<dfa::Window_walk>& cloud, Iterator begin,
            const std::size_t size, const std::size_t at)
    {
        const auto limit{at < size ? std::min(longest_, size - at) : 0UZ};

        const auto at_end{at + limit == size};

        const auto known{memo_.find(Spelling{.begin = begin, .at = at, .length = limit})};

        if (known != memo_.end())
        {
            const auto& [window, alive]{known->second};

            return {.window = window, .alive_at_end = alive && at_end};
        }

        if (cloud)
        {
            cloud->reset();
        }
        else
        {
            cloud.emplace(simulator);
        }

        std::size_t read{0};

        auto emptied{false};

        std::optional<std::pair<std::size_t, std::size_t>> window{};

        while (read < limit && !emptied && !window)
        {
            const auto symbol{byte(begin, at + read)};

            cloud->step(static_cast<unsigned char>(symbol));

            ++read;

            emptied = !cloud->alive();

            if (emptied || read < shortest_window)
            {
                continue;
            }

            if (const auto origin{cloud->certified()})
            {
                window = std::pair{*origin, read};
            }
        }

        const Walked found{.window = window, .alive_at_end = !emptied && !window};

        // A walk with the whole budget before it ended on its bytes alone, as did one that certified or emptied.
        const auto whole{limit == longest_};

        const auto decided{window || emptied};

        if (whole)
        {
            remember(Spelling{.begin = begin, .at = at, .length = read}, found);
        }
        else if (decided && near_end_bytes_ + read <= size)
        {
            remember(Spelling{.begin = begin, .at = at, .length = read}, found);

            near_end_bytes_ += read;
        }

        return {.window = window, .alive_at_end = found.alive_at_end && at_end};
    }

    /**
     * @brief Remembers what a walk found by the bytes it read.
     * @tparam Iterator Random access iterator type.
     * @param spelling The bytes the walk read.
     * @param found What it found, as found had the input ended after them.
     */
    template <common::concepts::Random_access_byte_iterator Iterator>
    void remember(const Spelling<Iterator>& spelling, const Walked& found)
    {
        const auto [begin, at, length]{spelling};

        std::string known{};

        known.reserve(length);

        for (std::size_t offset{0}; offset < length; ++offset)
        {
            const auto symbol{byte(begin, at + offset)};

            known.push_back(symbol);
        }

        memo_.emplace(std::move(known), found);
    }

    /**
     * @brief Runs the exhaustive search: every position from the floor, lengths ascending, first certificate wins, and
     *        no later position once a walk ends alive at the input's end.
     * @tparam Iterator Random access iterator type.
     * @param simulator The token set the plan is for.
     * @param cloud The walk over that token set, or none until a spelling is first walked.
     * @param begin Iterator to the beginning of the input.
     * @param size The input's size.
     * @param floor The position the search starts at.
     * @return The cut, or std::nullopt when no window at or after the floor certifies.
     */
    template <common::concepts::Random_access_byte_iterator Iterator>
    [[nodiscard]] std::optional<std::size_t> exhaustive(
            const dfa::Simulator& simulator, std::optional<dfa::Window_walk>& cloud, Iterator begin,
            const std::size_t size, const std::size_t floor)
    {
        for (auto occurrence{floor}; occurrence + shortest_window <= size; ++occurrence)
        {
            const auto [window, alive_at_end]{walk(simulator, cloud, begin, size, occurrence)};

            if (window)
            {
                const auto [origin, length]{*window};

                return occurrence + origin;
            }

            if (alive_at_end)
            {
                return std::nullopt;
            }
        }

        return std::nullopt;
    }

    /**
     * @brief Runs the core-filtered search: every certifying window provably contains the core with a byte after it, so
     *        candidates exist only where the core occurs, and visiting them in the exhaustive walk's own
     *        position-then-length order gives that walk's plan, refusals included.
     *
     * Positions are still scanned one by one, each compared with the core, a comparison that may examine the whole
     * core; windows are walked only near occurrences. A start's candidates are the windows holding the first core
     * occurrence at or after it plus a byte, the lengths from c + m + 1 - t to the budget for the m-byte core at c and
     * the start t, and the shorter windows at the start refuse, so visiting the starts ascending and reading each
     * start's walk after every byte is the exhaustive walk's own order, and a start more than budget - (m + 1) bytes
     * before every occurrence has no candidate. A proved core longer than the budget minus its trailing byte admits no
     * candidate at all, so every target refuses at once, exactly as the exhaustive walk would conclude after scanning
     * to the end of the input.
     * @tparam Iterator Random access iterator type.
     * @param simulator The token set the plan is for.
     * @param cloud The walk over that token set, or none until a spelling is first walked.
     * @param begin Iterator to the beginning of the input.
     * @param size The input's size.
     * @param floor The position the search starts at.
     * @return The cut, or std::nullopt when no window at or after the floor certifies.
     */
    template <common::concepts::Random_access_byte_iterator Iterator>
    [[nodiscard]] std::optional<std::size_t> at_core(
            const dfa::Simulator& simulator, std::optional<dfa::Window_walk>& cloud, Iterator begin,
            const std::size_t size, const std::size_t floor)
    {
        const auto core{simulator.mandatory_core()};

        if (core.size() + 1 > longest_ || floor >= barren_)
        {
            return std::nullopt;
        }

        const auto matches{[&](const std::size_t at) {
            const auto agrees{[&](const std::size_t offset) { return byte(begin, at + offset) == core[offset]; }};

            return std::ranges::all_of(std::views::iota(std::size_t{0}, core.size()), agrees);
        }};

        std::size_t cursor{floor};

        std::size_t latest{floor};

        // Advances the cursor past the occurrence it returns, and tightens the barren offset once none is left.
        const auto next_occurrence{[&]() -> std::optional<std::size_t> {
            for (; cursor + core.size() <= size; ++cursor)
            {
                if (matches(cursor))
                {
                    latest = cursor + 1;

                    return cursor++;
                }
            }

            barren_ = std::min(barren_, latest);

            return std::nullopt;
        }};

        std::size_t settled{floor};

        // Each start's candidate lengths run from the shortest window holding its first occurrence plus a byte to the
        // budget and the shorter ones refuse, so visiting starts ascending and walking each is the exhaustive order.
        while (const auto at{next_occurrence()})
        {
            const auto reach{*at + core.size() + 1};

            const auto lowest{reach > longest_ ? reach - longest_ : std::size_t{0}};

            for (auto start{std::max(settled, lowest)}; start <= *at; ++start)
            {
                const auto [window, alive_at_end]{walk(simulator, cloud, begin, size, start)};

                if (window)
                {
                    const auto [origin, length]{*window};

                    return start + origin;
                }

                if (alive_at_end)
                {
                    return std::nullopt;
                }
            }

            settled = *at + 1;
        }

        return std::nullopt;
    }

    /**
     * @brief What the walks remembered so far found, by the bytes they read.
     */
    Memo_t memo_{};

    /**
     * @brief The bytes of the spellings remembered from walks with less than the budget before them, all together.
     */
    std::size_t near_end_bytes_{0};

    /**
     * @brief The longest window the searches try, the window budget.
     */
    std::size_t longest_{longest_window};

    /**
     * @brief The offset at or after which no core occurrence begins, tightened by a scan that drains the input.
     */
    std::size_t barren_{std::numeric_limits<std::size_t>::max()};
};

} // namespace munch::core

#endif // MUNCH_LIBS_CORE_INCLUDE_MUNCH_CORE_WINDOW_PLANNER_HPP
