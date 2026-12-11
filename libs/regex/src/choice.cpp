#include <algorithm>
#include <iterator>
#include <stdexcept>
#include <variant>
#include <vector>

#include "munch/regex/regex.hpp"

namespace munch::regex
{
namespace
{
/**
 * @brief Builds the trie of a choice of texts: one state per distinct prefix, the initial state the empty one, and
 *        each text's whole spelling accepting.
 *
 * The trie has no epsilon transition, and subset construction finds the same prefixes in it as in the union of the
 * texts' chains, in the same order, so it determinizes to the same DFA; it holds one state per prefix where the union
 * holds one per byte of every text, a start for each text and a start of its own. A prefix's child on a byte is looked
 * up in the trie's own transitions, whose entry for the prefix's state and the byte holds that child alone.
 * @param texts The alternatives, each a Text node.
 * @return NFA builder representing the choice.
 */
[[nodiscard]] nfa::Builder trie_of(const std::vector<Regex>& texts)
{
    nfa::Builder trie{};

    const auto child{[&trie](const nfa::Nfa::State_t parent, const char byte) {
        const nfa::Label label{byte};

        const auto& transitions{trie.transitions()};

        const auto found{transitions.find({parent, label})};

        if (found != transitions.end())
        {
            const auto& [edge, targets]{*found};

            return *targets.begin();
        }

        const auto state{trie.next_state()};

        trie.add_transition(parent, label, state);

        return state;
    }};

    for (const auto& regex : texts)
    {
        const auto& [text]{std::get<Text>(regex.node)};

        const auto spelled{std::ranges::fold_left(text, trie.init_state(), child)};

        trie.add_accept_state(spelled);
    }

    return trie;
}

} // namespace

nfa::Builder to_nfa(const Choice& choice)
{
    if (choice.regexes.empty())
    {
        throw std::invalid_argument{"Choice must hold at least one regex"};
    }

    // A single alternative is no union at all; lowering it directly keeps the extra start state out.
    if (choice.regexes.size() == 1)
    {
        return to_nfa(choice.regexes.front());
    }

    const auto is_text{[](const Regex& regex) { return std::holds_alternative<Text>(regex.node); }};

    if (std::ranges::all_of(choice.regexes, is_text))
    {
        return trie_of(choice.regexes);
    }

    // Union the alternatives under one fresh start state:
    //
    //      / --ε--> (q1)
    // (q0) - --ε--> (q2)
    //      \ --ε--> (q3)
    //
    // merge_all() renumbers each alternative once, so the union costs work linear in the alternatives, which the
    // generated Unicode classes hold hundreds of.
    std::vector<nfa::Builder> alternatives{};

    alternatives.reserve(choice.regexes.size());

    const auto lower{[](const Regex& regex) { return to_nfa(regex); }};

    std::ranges::transform(choice.regexes, std::back_inserter(alternatives), lower);

    return nfa::Builder::merge_all(alternatives);
}

} // namespace munch::regex
