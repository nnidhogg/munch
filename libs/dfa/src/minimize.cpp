#include "munch/dfa/minimize.hpp"

#include <algorithm>
#include <boost/container_hash/hash.hpp>
#include <cstddef>
#include <ranges>
#include <tuple>
#include <unordered_map>
#include <utility>
#include <vector>

#include "munch/dfa/builder.hpp"

namespace munch::dfa
{
namespace
{
/**
 * @brief A state's group, i.e. its position in the current partition.
 */
using Group_t = std::size_t;

/**
 * @brief A state's place in the dense numbering the refinement works over.
 */
using Place_t = std::size_t;

/**
 * @brief The states a DFA names, numbered densely, each with its moves, so that refinement indexes vectors by place.
 */
struct Dense_states
{
    /**
     * @brief The place of every state the DFA names.
     */
    std::unordered_map<Dfa::State_t, Place_t> place{};

    /**
     * @brief The moves of the state at each place, each a symbol and the place it leads to, in ascending symbol order.
     */
    std::vector<std::vector<std::pair<Label::Symbol_t, Place_t>>> moves{};
};

/**
 * @brief What a state looks like under the current partition: its own group and the group each symbol moves it to.
 *
 * Two states are distinguishable exactly when their signatures differ. A missing transition is part of the signature,
 * as a state that rejects a symbol must not merge with one that consumes it.
 */
struct Signature
{
    /**
     * @brief Equal when the group and the edges match.
     */
    bool operator==(const Signature&) const = default;

    /**
     * @brief The state's own group.
     */
    Group_t group{};

    /**
     * @brief The group each symbol moves the state to, in ascending symbol order.
     */
    std::vector<std::pair<Label::Symbol_t, Group_t>> edges{};
};

/**
 * @brief Hashes a signature for the map that numbers the groups of a round.
 */
struct Signature_hash
{
    /**
     * @brief Combines the hashes of the edges and of the group.
     * @param signature The signature hashed.
     * @return Its hash.
     */
    std::size_t operator()(const Signature& signature) const noexcept
    {
        auto seed{boost::hash_range(signature.edges.cbegin(), signature.edges.cend())};

        boost::hash_combine(seed, signature.group);

        return seed;
    }
};

/**
 * @brief Numbers the states a DFA names densely and files each transition under its source's place.
 * @param dfa The DFA whose states are numbered.
 * @return Every state's place and the moves at each place.
 */
[[nodiscard]] Dense_states dense_states(const Dfa& dfa)
{
    Dense_states dense{};

    auto& [place, moves]{dense};

    const auto place_of{[&place, &moves](const Dfa::State_t state) {
        const auto fresh{place.size()};

        const auto [entry, inserted]{place.try_emplace(state, fresh)};

        if (inserted)
        {
            moves.emplace_back();
        }

        const auto& [named, at]{*entry};

        return at;
    }};

    std::ignore = place_of(dfa.init_state());

    for (const auto& [key, to] : dfa.transitions())
    {
        const auto& [from, label]{key};

        const auto from_place{place_of(from)};

        const auto to_place{place_of(to)};

        moves[from_place].emplace_back(label.symbol(), to_place);
    }

    for (const auto state : dfa.accept_states() | std::views::keys)
    {
        std::ignore = place_of(state);
    }

    for (auto& state_moves : moves)
    {
        std::ranges::sort(state_moves);
    }

    return dense;
}

/**
 * @brief Groups the states of the initial partition by their accept token.
 * @param dfa The DFA whose states are partitioned.
 * @param dense The DFA's states numbered densely.
 * @return The group of the state at each place.
 */
[[nodiscard]] std::vector<Group_t> partition_by_token(const Dfa& dfa, const Dense_states& dense)
{
    // Group 0 holds the non-accepting states; each distinct token claims a group of its own.
    std::vector<Group_t> group(dense.moves.size(), 0);

    std::unordered_map<std::size_t, Group_t> token_group{};

    for (const auto& [state, token] : dfa.accept_states())
    {
        const auto fresh{token_group.size() + 1};

        const auto [entry, inserted]{token_group.try_emplace(token.id(), fresh)};

        const auto& [id, token_group_number]{*entry};

        group[dense.place.at(state)] = token_group_number;
    }

    return group;
}

/**
 * @brief Splits the groups of a partition until no group holds distinguishable states.
 * @param dense The DFA's states numbered densely.
 * @param group The initial partition, the group of the state at each place.
 * @return The refined partition.
 */
[[nodiscard]] std::vector<Group_t> refine(const Dense_states& dense, std::vector<Group_t> group)
{
    const auto& [place, moves]{dense};

    for (std::size_t groups{0};;)
    {
        // A map keyed by signature both groups equal states and numbers the groups in the order of their places.
        std::unordered_map<Signature, Group_t, Signature_hash> refined{};

        std::vector<Group_t> next(group.size());

        for (std::size_t at{0}; at < group.size(); ++at)
        {
            Signature signature{.group = group[at], .edges = {}};

            for (const auto& [symbol, to] : moves[at])
            {
                signature.edges.emplace_back(symbol, group[to]);
            }

            const auto fresh{refined.size()};

            const auto [entry, inserted]{refined.try_emplace(std::move(signature), fresh)};

            const auto& [key, refined_group]{*entry};

            next[at] = refined_group;
        }

        group = std::move(next);

        if (refined.size() == groups)
        {
            return group;
        }

        groups = refined.size();
    }
}

} // namespace

Dfa minimize(const Dfa& dfa)
{
    const auto dense{dense_states(dfa)};

    auto by_token{partition_by_token(dfa, dense)};

    const auto group{refine(dense, std::move(by_token))};

    // Each group collapses into one state of the refined DFA; the group of the initial state becomes its initial state.
    // Merged states agree on their transitions and token by construction, so duplicates are identical.
    Builder builder{};

    std::unordered_map<Group_t, Dfa::State_t> state_of{};

    const auto init_group{group[dense.place.at(dfa.init_state())]};

    state_of.emplace(init_group, builder.init_state());

    const auto state{[&builder, &dense, &group, &state_of](const Dfa::State_t old_state) {
        const auto old_group{group[dense.place.at(old_state)]};

        if (const auto found{state_of.find(old_group)}; found != state_of.cend())
        {
            const auto& [found_group, found_state]{*found};

            return found_state;
        }

        const auto fresh{builder.next_state()};

        const auto [entry, inserted]{state_of.emplace(old_group, fresh)};

        const auto& [new_group, new_state]{*entry};

        return new_state;
    }};

    for (const auto& [key, to] : dfa.transitions())
    {
        const auto& [from, label]{key};

        // The target is numbered before the source, which fixes the refined DFA's state numbering.
        const auto new_to{state(to)};

        const auto new_from{state(from)};

        builder.add_transition(new_from, label, new_to);
    }

    for (const auto& [accept_state, token] : dfa.accept_states())
    {
        const auto new_state{state(accept_state)};

        builder.add_accept_state(new_state, token);
    }

    return std::move(builder).build();
}

} // namespace munch::dfa
