#include "munch/core/determinize.hpp"

#include <algorithm>
#include <array>
#include <boost/container_hash/hash.hpp>
#include <concepts>
#include <cstdint>
#include <deque>
#include <limits>
#include <optional>
#include <ranges>
#include <stdexcept>
#include <tuple>
#include <unordered_set>
#include <utility>
#include <vector>

#include "munch/core/exceptions/state_limit_error.hpp"
#include "munch/dfa/builder.hpp"

namespace munch::core
{
namespace
{
/**
 * @brief A set of dense state indices built by insertion, its members listed in the order they were inserted.
 *
 * Membership is a stamp per index: an index belongs when its stamp is the set's current one, and clearing the set takes
 * a new stamp, so a clear costs nothing per index and one set serves every union of a construction. The stamps are 64
 * bits wide, more than any construction takes. The set keeps the hash of its members as it takes them, the sum of each
 * member's hash, which does not depend on their order.
 */
class Stamped_set
{
public:
    /**
     * @brief Creates an empty set over the indices below a count.
     * @param count The number of dense indices.
     */
    explicit Stamped_set(const std::size_t count) : stamps_(count, 0) {}

    /**
     * @brief Empties the set.
     */
    void clear() noexcept
    {
        members_.clear();

        hash_ = 0;

        ++stamp_;
    }

    /**
     * @brief Returns whether the set holds the index.
     * @param index The index to look for.
     * @return Whether its stamp is the set's current one.
     */
    [[nodiscard]] bool contains(const std::uint32_t index) const noexcept { return stamps_[index] == stamp_; }

    /**
     * @brief Adds the index to the set, after the members it holds, unless the set already holds it.
     * @param index The index to add.
     */
    void insert(const std::uint32_t index)
    {
        if (contains(index))
        {
            return;
        }

        stamps_[index] = stamp_;

        members_.push_back(index);

        std::size_t member_hash{0};

        boost::hash_combine(member_hash, index);

        hash_ += member_hash;
    }

    /**
     * @brief Returns the members, in the order they were inserted.
     * @return The members.
     */
    [[nodiscard]] const std::vector<std::uint32_t>& members() const noexcept { return members_; }

    /**
     * @brief Returns the members in ascending order.
     * @return A sorted copy of the members.
     */
    [[nodiscard]] std::vector<std::uint32_t> sorted() const
    {
        auto members{members_};

        std::ranges::sort(members);

        return members;
    }

    /**
     * @brief Returns the hash of the members, the same in whatever order they were inserted.
     * @return The sum of the members' hashes.
     */
    [[nodiscard]] std::size_t hash() const noexcept { return hash_; }

private:
    /**
     * @brief The stamp of the set that last took each index; zero for none.
     */
    std::vector<std::uint64_t> stamps_;

    /**
     * @brief The stamp of the set held now.
     */
    std::uint64_t stamp_{1};

    /**
     * @brief The members.
     */
    std::vector<std::uint32_t> members_{};

    /**
     * @brief The sum of the members' hashes.
     */
    std::size_t hash_{0};
};

/**
 * @brief An NFA's tables as the construction reads them, held by an NFA or by the builder that makes one.
 */
template <typename Automaton>
concept Nfa_tables = requires(const Automaton& automaton) {
    { automaton.init_state() } -> std::same_as<nfa::Nfa::State_t>;
    { automaton.transitions() } -> std::same_as<const nfa::Nfa::Transitions_t&>;
    { automaton.accept_states() } -> std::same_as<const nfa::Nfa::Accept_states_t&>;
};

/**
 * @brief Determinizes an NFA by subset construction over sorted member lists.
 *
 * A reachable state set of a byte-expanded Unicode class holds thousands of members, and the construction visits every
 * set once per distinct symbol, so set membership, union, and identity must not cost a tree node each. The states are
 * projected onto dense indices once; a closure is then a precomputed member list, a union stamps the members it takes,
 * so that the stamp array needs no clearing between unions, and a set is held once, as its members in ascending order.
 * A union is looked up by a hash of its members that does not depend on their order, kept as it takes them, and
 * compared by its stamps, so only a set seen for the first time is sorted. A set costs memory for its members alone: a
 * key with a bit for every NFA state would cost the NFA's size for every DFA state, quadratic memory for a large union
 * of literals, whose two counts both grow with its entries. Closure is transitive, so a target already present
 * contributes nothing and its closure is skipped whole.
 */
class Determinizer
{
public:
    /**
     * @brief Projects the NFA onto dense state indices: its symbol moves, epsilon targets and accepting tokens.
     *
     * The tables are read once and not kept, so a builder's are read where it holds them, with no NFA built from them.
     * @tparam Automaton The NFA or its builder.
     * @param nfa The NFA to determinize.
     * @param state_limit The largest number of DFA states to discover before throwing; zero means unlimited.
     * @throws std::runtime_error If the NFA numbers a state beyond the 32-bit dense index.
     */
    template <Nfa_tables Automaton>
    explicit Determinizer(const Automaton& nfa, const std::size_t state_limit)
        : Determinizer{nfa, state_limit, state_count(nfa)}
    {}

    /**
     * @brief Runs the construction and returns the built DFA.
     * @return The DFA, its states numbered in discovery order.
     * @throws State_limit_error If a non-zero state limit is exceeded.
     */
    [[nodiscard]] dfa::Dfa run()
    {
        return walk([](const Members_t&) {});
    }

    /**
     * @brief Runs the construction and returns the accepting candidates of every reachable subset instead.
     *
     * The single traversal serves both construction and diagnostics, so diagnostics see exactly the subsets the build
     * discovers by definition rather than by a mirrored reimplementation; the DFA built along the way is simply not
     * kept.
     * @return The accepting candidate tokens, one list per accepting subset, in discovery order.
     * @throws State_limit_error If a non-zero state limit is exceeded.
     */
    [[nodiscard]] std::vector<std::vector<nfa::Token>> candidates()
    {
        std::vector<std::vector<nfa::Token>> found{};

        const auto keep_accepting{[this, &found](const Members_t& members) {
            auto candidates{candidates_of(members)};

            if (!candidates.empty())
            {
                found.push_back(std::move(candidates));
            }
        }};

        std::ignore = walk(keep_accepting);

        return found;
    }

private:
    /**
     * @brief A list of NFA states as dense indices.
     */
    using Members_t = std::vector<std::uint32_t>;

    /**
     * @brief The symbol transition of one state: the consumed symbol and the target states.
     */
    struct Move
    {
        /**
         * @brief The consumed symbol, as a table row index.
         */
        unsigned char symbol{};

        /**
         * @brief The states the symbol leads to.
         */
        Members_t targets{};
    };

    /**
     * @brief A move of a member state, named by the member and the move's place in its list.
     */
    struct Edge
    {
        /**
         * @brief The member state whose move this is, as a dense index.
         */
        std::uint32_t member{};

        /**
         * @brief The move's index in the member's list of moves.
         */
        std::uint32_t move{};
    };

    /**
     * @brief The number of byte values, one edge list each.
     */
    static constexpr std::size_t symbol_count{256};

    /**
     * @brief The edges of one state set grouped by symbol, one list per byte value.
     */
    using Buckets_t = std::array<std::vector<Edge>, symbol_count>;

    /**
     * @brief A discovered state set and the DFA state it becomes.
     */
    struct Subset
    {
        /**
         * @brief The set's members, in ascending order.
         */
        Members_t members{};

        /**
         * @brief The DFA state of the set.
         */
        dfa::Dfa::State_t state{};

        /**
         * @brief The hash of the members, as the union that found the set kept it.
         */
        std::size_t hash{};
    };

    /**
     * @brief The discovered state sets in discovery order, each numbered by its position and kept in place once added.
     */
    using Subsets_t = std::deque<Subset>;

    /**
     * @brief Hashes a discovered set by its number, or a union by its members, alike, so the index of discovered sets
     *        holds numbers and is searched by a union before it has a number.
     */
    struct Number_hash
    {
        /**
         * @brief Admits lookups by a union beside lookups by number.
         */
        using is_transparent = void;

        /**
         * @brief Returns the hash of the set with this number.
         * @param number The set's number.
         * @return The hash of its members.
         */
        std::size_t operator()(const std::size_t number) const noexcept { return subsets[number].hash; }

        /**
         * @brief Returns the hash of a union by its members.
         * @param united The union.
         * @return The hash of its members.
         */
        std::size_t operator()(const Stamped_set& united) const noexcept { return united.hash(); }

        /**
         * @brief The discovered sets, numbered by position.
         */
        const Subsets_t& subsets;
    };

    /**
     * @brief Compares discovered sets by number with each other and with a union.
     */
    struct Number_equal
    {
        /**
         * @brief Admits comparisons with a union beside comparisons of numbers.
         */
        using is_transparent = void;

        /**
         * @brief Returns whether the sets with these numbers are equal.
         * @param left The first set's number.
         * @param right The second set's number.
         * @return True when their members are equal.
         */
        bool operator()(const std::size_t left, const std::size_t right) const
        {
            return subsets[left].members == subsets[right].members;
        }

        /**
         * @brief Returns whether the set with this number has the members of a union.
         *
         * Neither holds a member twice, so the two are equal when they have as many members and the union holds every
         * member of the set; sets whose hashes differ are told apart first.
         * @param number The discovered set's number.
         * @param united The union.
         * @return True when they are equal.
         */
        bool operator()(const std::size_t number, const Stamped_set& united) const
        {
            const auto& [members, state, hash]{subsets[number]};

            if (hash != united.hash() || members.size() != united.members().size())
            {
                return false;
            }

            const auto held{[&united](const std::uint32_t member) { return united.contains(member); }};

            return std::ranges::all_of(members, held);
        }

        /**
         * @brief Returns whether a union has the members of the set with this number.
         * @param united The union.
         * @param number The discovered set's number.
         * @return True when they are equal.
         */
        bool operator()(const Stamped_set& united, const std::size_t number) const { return (*this)(number, united); }

        /**
         * @brief The discovered sets, numbered by position.
         */
        const Subsets_t& subsets;
    };

    /**
     * @brief Sizes every per-state table for the NFA's dense indices and files its transitions and accept states.
     * @tparam Automaton The NFA or its builder.
     * @param nfa The NFA to determinize.
     * @param state_limit The largest number of DFA states to discover before throwing; zero means unlimited.
     * @param count The number of dense indices the NFA's states need, as state_count() returns it.
     */
    template <Nfa_tables Automaton>
    Determinizer(const Automaton& nfa, const std::size_t state_limit, const std::size_t count)
        : state_limit_{state_limit}
        , init_{static_cast<std::uint32_t>(nfa.init_state())}
        , moves_(count)
        , epsilon_(count)
        , closures_(count)
        , accepts_(count)
        , united_{count}
        , seen_{count}
    {
        index_transitions(nfa);

        index_accepts(nfa);
    }

    /**
     * @brief Returns the number of dense indices the NFA's states need: one past its highest state identifier.
     *
     * The highest identifier rather than the count, so an oversized NFA is rejected before the increment, which would
     * wrap for a hand-built NFA whose highest state is the largest std::size_t. Dense indices are 32 bits, and
     * identifiers are used as given rather than remapped, so a sparse NFA numbering states beyond that range is
     * rejected rather than silently truncated onto them.
     * @tparam Automaton The NFA or its builder.
     * @param nfa The NFA to measure.
     * @return One past the highest state identifier the NFA names.
     * @throws std::runtime_error If that identifier does not fit the 32-bit dense index.
     */
    template <Nfa_tables Automaton>
    [[nodiscard]] static std::size_t state_count(const Automaton& nfa)
    {
        auto highest{nfa.init_state()};

        for (const auto& [key, targets] : nfa.transitions())
        {
            const auto& [state, label]{key};

            highest = std::ranges::fold_left(targets, std::max(highest, state), std::ranges::max);
        }

        highest = std::ranges::fold_left(std::views::keys(nfa.accept_states()), highest, std::ranges::max);

        if (highest >= std::numeric_limits<std::uint32_t>::max())
        {
            throw std::runtime_error{"NFA has too many states for the determinizer's dense index"};
        }

        return highest + 1;
    }

    /**
     * @brief Files every NFA transition under its source state: a symbol one as a move, an epsilon one as the state's
     *        epsilon targets.
     * @tparam Automaton The NFA or its builder.
     * @param nfa The NFA whose transitions are filed.
     */
    template <Nfa_tables Automaton>
    void index_transitions(const Automaton& nfa)
    {
        for (const auto& [key, targets] : nfa.transitions())
        {
            const auto& [state, label]{key};

            Members_t list{targets.cbegin(), targets.cend()};

            if (!label.is_symbol())
            {
                epsilon_[state] = std::move(list);

                continue;
            }

            const auto symbol{static_cast<unsigned char>(label.symbol())};

            moves_[state].push_back({.symbol = symbol, .targets = std::move(list)});
        }
    }

    /**
     * @brief Files the accepting token of every NFA accept state.
     * @tparam Automaton The NFA or its builder.
     * @param nfa The NFA whose accept states are filed.
     */
    template <Nfa_tables Automaton>
    void index_accepts(const Automaton& nfa)
    {
        for (const auto& [state, token] : nfa.accept_states())
        {
            accepts_[state] = token;
        }
    }

    /**
     * @brief Runs the subset walk, building the DFA and showing each expanded state set's members to a visitor.
     *
     * Each set is expanded once, in discovery order, and its successors are taken in ascending symbol order, which
     * keeps state discovery, and with it the DFA's numbering, deterministic.
     * @tparam Visit A callable taking the members of a state set.
     * @param visit Called once per expanded state set, in discovery order, with its members.
     * @return The DFA, its states numbered in discovery order.
     * @throws State_limit_error If a non-zero state limit is exceeded.
     */
    template <std::invocable<const Members_t&> Visit>
    [[nodiscard]] dfa::Dfa walk(Visit visit)
    {
        dfa::Builder builder{};

        united_.clear();

        add_closure(init_);

        // Each set is held once, in the list of subsets in the order they were discovered, which is also the queue; the
        // index holds their numbers in that list, and a number always names the same set.
        Subsets_t subsets{{.members = united_.sorted(), .state = builder.init_state(), .hash = united_.hash()}};

        std::unordered_set<std::size_t, Number_hash, Number_equal> index{
                {0},
                1,
                Number_hash{.subsets = subsets},
                Number_equal{.subsets = subsets}};

        std::vector<unsigned char> symbols{};

        Buckets_t buckets{};

        const auto state_of{[&](const Stamped_set& united) {
            if (const auto found{index.find(united)}; found != index.cend())
            {
                return subsets[*found].state;
            }

            if (state_limit_ != 0 && subsets.size() >= state_limit_)
            {
                throw State_limit_error{state_limit_};
            }

            const auto state{builder.next_state()};

            subsets.push_back({.members = united.sorted(), .state = state, .hash = united.hash()});

            index.insert(subsets.size() - 1);

            return state;
        }};

        for (std::size_t next{0}; next < subsets.size(); ++next)
        {
            const auto& [members, dfa_state, hash]{subsets[next]};

            if (const auto token{accept_of(members)})
            {
                builder.add_accept_state(dfa_state, dfa::Token{token->id()});
            }

            visit(members);

            bucket_moves(members, buckets, symbols);

            std::ranges::sort(symbols);

            for (const auto symbol : symbols)
            {
                unite_targets(buckets[symbol]);

                buckets[symbol].clear();

                const auto target{state_of(united_)};

                const dfa::Label label{static_cast<char>(symbol)};

                builder.add_transition(dfa_state, label, target);
            }
        }

        return std::move(builder).build();
    }

    /**
     * @brief Adds a state's epsilon closure to the set being united, unless the set already holds the state.
     *
     * Closure is transitive, so a state already present has its whole closure present too.
     * @param state The state whose closure is added.
     */
    void add_closure(const std::uint32_t state)
    {
        if (united_.contains(state))
        {
            return;
        }

        for (const auto member : closure_of(state))
        {
            united_.insert(member);
        }
    }

    /**
     * @brief Returns the memoized epsilon closure of one state, itself included, as a dense member list.
     *
     * A closure always contains its own state, so an empty slot marks one not yet computed.
     * @param state The state whose closure is wanted.
     * @return The closure, in the breadth-first order it was discovered in.
     */
    const Members_t& closure_of(const std::uint32_t state)
    {
        if (!closures_[state].empty())
        {
            return closures_[state];
        }

        seen_.clear();

        seen_.insert(state);

        for (std::size_t index{0}; index < seen_.members().size(); ++index)
        {
            const auto reached{seen_.members()[index]};

            for (const auto next : epsilon_[reached])
            {
                seen_.insert(next);
            }
        }

        closures_[state] = seen_.members();

        return closures_[state];
    }

    /**
     * @brief Returns the winning token among the accepting members, if any; the minimum resolves priority then
     *        identifier.
     * @param members The members of a state set.
     * @return The winning token, or nothing when no member accepts.
     */
    [[nodiscard]] std::optional<nfa::Token> accept_of(const Members_t& members) const
    {
        std::optional<nfa::Token> best{};

        for (const auto member : members)
        {
            const auto& candidate{accepts_[member]};

            if (candidate && (!best || *candidate < *best))
            {
                best = candidate;
            }
        }

        return best;
    }

    /**
     * @brief Returns the accepting tokens of a state set's members.
     * @param members The members of a state set.
     * @return The tokens, in member order; empty when no member accepts.
     */
    [[nodiscard]] std::vector<nfa::Token> candidates_of(const Members_t& members) const
    {
        std::vector<nfa::Token> candidates{};

        for (const auto member : members)
        {
            if (accepts_[member])
            {
                candidates.push_back(*accepts_[member]);
            }
        }

        return candidates;
    }

    /**
     * @brief Files every move of a state set's members under its symbol, noting each symbol when first filed.
     * @param members The members of a state set.
     * @param buckets The per-symbol edge lists, empty on entry; receives the edges.
     * @param symbols Receives the distinct symbols in the order they were first filed, replacing what it held.
     */
    void bucket_moves(const Members_t& members, Buckets_t& buckets, std::vector<unsigned char>& symbols) const
    {
        symbols.clear();

        for (const auto member : members)
        {
            for (const auto& [index, move] : std::views::enumerate(moves_[member]))
            {
                if (buckets[move.symbol].empty())
                {
                    symbols.push_back(move.symbol);
                }

                const auto place{static_cast<std::uint32_t>(index)};

                buckets[move.symbol].push_back({.member = member, .move = place});
            }
        }
    }

    /**
     * @brief Makes the set being united the union of the closures of the targets of one symbol's edges.
     * @param edges The edges of one symbol.
     */
    void unite_targets(const std::vector<Edge>& edges)
    {
        united_.clear();

        for (const auto [member, index] : edges)
        {
            for (const auto target : moves_[member][index].targets)
            {
                add_closure(target);
            }
        }
    }

    /**
     * @brief The determinization cap; zero means unlimited.
     */
    std::size_t state_limit_;

    /**
     * @brief The NFA's initial state as a dense index.
     */
    std::uint32_t init_;

    /**
     * @brief The symbol transitions of each state.
     */
    std::vector<std::vector<Move>> moves_;

    /**
     * @brief The epsilon targets of each state.
     */
    std::vector<Members_t> epsilon_;

    /**
     * @brief The memoized epsilon closures; see closure_of().
     */
    std::vector<Members_t> closures_;

    /**
     * @brief The accepting token of each state, if any.
     */
    std::vector<std::optional<nfa::Token>> accepts_;

    /**
     * @brief The set each union of closures is built in, the initial set's and every successor's.
     */
    Stamped_set united_;

    /**
     * @brief The states a closure's breadth-first search has seen, in the order it saw them.
     */
    Stamped_set seen_;
};

} // namespace

dfa::Dfa determinize(const nfa::Nfa& nfa, const std::size_t state_limit)
{
    return Determinizer{nfa, state_limit}.run();
}

dfa::Dfa determinize(const nfa::Builder& builder, const std::size_t state_limit)
{
    return Determinizer{builder, state_limit}.run();
}

std::vector<std::vector<nfa::Token>> reachable_candidates(const nfa::Nfa& nfa, const std::size_t state_limit)
{
    return Determinizer{nfa, state_limit}.candidates();
}

} // namespace munch::core
