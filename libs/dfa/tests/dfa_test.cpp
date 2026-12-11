#include "munch/dfa/dfa.hpp"

#include <gtest/gtest.h>

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <format>
#include <initializer_list>
#include <iterator>
#include <limits>
#include <map>
#include <optional>
#include <random>
#include <ranges>
#include <set>
#include <stdexcept>
#include <string>
#include <string_view>
#include <tuple>
#include <utility>
#include <vector>

#include "munch/dfa/boundary_search.hpp"
#include "munch/dfa/builder.hpp"
#include "munch/dfa/recovery.hpp"
#include "munch/dfa/separator.hpp"
#include "munch/dfa/simulator.hpp"
#include "munch/dfa/split_window.hpp"
#include "munch/dfa/unroll_start.hpp"

using namespace munch;
using namespace munch::dfa;

/**
 * @brief A match the DFA simulator reports.
 */
using Match_t = Simulator::Match;

namespace
{
/**
 * @brief The shortest input length per window, gap and whether the gap was cut, over every input inside the bound.
 */
using Shortest_t = std::map<std::tuple<std::string_view, std::size_t, bool>, std::size_t>;

/**
 * @brief A complete automaton over {0, 1}, one of the automata whose intersection the certified-splitting paper's
 *        reductions ask about.
 */
struct Binary_automaton
{
    /**
     * @brief Each state's successors on 0 and on 1; state zero is the initial one.
     */
    std::vector<std::array<std::size_t, 2>> next{};

    /**
     * @brief Whether each state accepts.
     */
    std::vector<bool> accepting{};
};

/**
 * @brief The kept tokens of a scan, each one's ID and length, or nothing when the scan does not consume the input.
 */
using Kept_t = std::optional<std::vector<std::pair<std::size_t, std::size_t>>>;

/**
 * @brief What enumerating inputs finds of the cuts before a byte: the shortest input with such a cut whose chunk before
 *        it does not scan, the shortest with one whose chunk from it does not, and the shortest with one that is not
 *        safe in any way, zero where no input enumerated has one.
 */
struct Cut_census
{
    /**
     * @brief The shortest with a cut whose chunk before it does not scan.
     */
    std::size_t left{};

    /**
     * @brief The shortest with a cut whose chunk from it does not scan.
     */
    std::size_t right{};

    /**
     * @brief The shortest with a cut that is not safe.
     */
    std::size_t unsafe{};
};

/**
 * @brief What enumerating the words to a bound shows of the separator condition: the shortest token spelling each
 *        clause forbids among them, and the kept spellings among them.
 */
struct Separator_census
{
    /**
     * @brief Whether the byte alone is a token of a discarded kind.
     */
    bool discarded_alone{};

    /**
     * @brief The length of a shortest enumerated token spelling beginning with an enumerated kept spelling and the
     *        byte, nothing when none does.
     */
    std::optional<std::size_t> after_kept{};

    /**
     * @brief The length of a shortest enumerated token spelling beginning with the byte and the first byte of an
     *        enumerated kept spelling, nothing when none does.
     */
    std::optional<std::size_t> before_kept{};

    /**
     * @brief The enumerated kept spellings, shortest first.
     */
    std::vector<std::string> kept{};
};

/**
 * @brief The longest input the brute-force oracle of the random-table profile test reads.
 */
constexpr std::size_t oracle_bound{8};

/**
 * @brief The ID of the discarded kind in the token sets the modulo tests build, beside the kept kinds 1 and 3.
 */
constexpr std::size_t discarded_kind{2};

/**
 * @brief The match of a scan that matched nothing.
 */
const Match_t no_match{.token = std::nullopt, .length = 0};

/**
 * @brief Builds the long-window family: one token kind, symbols a, b, r, t and #, and m sources, the j-th a cycle of
 *        j + 1 states accepting at its last, so a window must carry a common accepted length of every cycle.
 * @param m The number of sources.
 * @return The token set.
 */
Simulator lcm_family(const std::size_t m)
{
    Builder builder{};

    const auto root{builder.init_state()};
    const auto error{builder.next_state()};
    const auto guard{builder.next_state()};
    const auto result{builder.next_state()};

    std::vector<Dfa::State_t> timer(m + 1);
    std::vector<Dfa::State_t> header(m + 1);
    std::vector<std::vector<Dfa::State_t>> source(m);

    for (auto& state : timer)
    {
        state = builder.next_state();
    }

    for (auto& state : header)
    {
        state = builder.next_state();
    }

    for (std::size_t j{0}; j < m; ++j)
    {
        source[j].resize(j + 1);

        for (auto& state : source[j])
        {
            state = builder.next_state();
        }
    }

    const auto edge{[&builder](const Dfa::State_t from, const char symbol, const Dfa::State_t to) {
        builder.add_transition(from, Label{symbol}, to);
    }};

    const auto accept_resetting{
            [&](const Dfa::State_t state, const Dfa::State_t on_r, const Dfa::State_t on_t, const bool letters_reset) {
                builder.add_accept_state(state, Token{1});
                edge(state, 'r', on_r);
                edge(state, 't', on_t);

                if (letters_reset)
                {
                    edge(state, 'a', error);
                    edge(state, 'b', error);
                }
            }};

    edge(root, 'r', header[0]);
    edge(root, '#', result);

    for (const auto state : {error, result})
    {
        accept_resetting(state, timer[m], error, true);
        edge(state, '#', error);
    }

    accept_resetting(guard, timer[m], error, false);
    edge(guard, 'a', guard);
    edge(guard, 'b', guard);

    for (std::size_t j{1}; j <= m; ++j)
    {
        accept_resetting(timer[j], timer[j - 1], error, true);
        edge(timer[j], '#', error);
    }

    accept_resetting(timer[0], timer[0], guard, true);
    edge(timer[0], '#', error);

    for (std::size_t j{0}; j < m; ++j)
    {
        accept_resetting(header[j], header[j + 1], source[j][0], true);
        edge(header[j], '#', error);
    }

    accept_resetting(header[m], header[m], guard, true);
    edge(header[m], '#', error);

    for (std::size_t j{0}; j < m; ++j)
    {
        for (std::size_t k{0}; k <= j; ++k)
        {
            const auto next{source[j][(k + 1) % (j + 1)]};

            accept_resetting(source[j][k], timer[m], error, false);
            edge(source[j][k], 'a', next);
            edge(source[j][k], 'b', next);

            // The accepting state alone dies on #.
            if (k != j)
            {
                edge(source[j][k], '#', error);
            }
        }
    }

    return Simulator{builder.build()};
}

/**
 * @brief Returns the token starts of an input under maximal munch, nothing when the scan does not consume every byte.
 * @param simulator The table.
 * @param input The input.
 * @return The starts, ascending, or std::nullopt.
 */
std::optional<std::vector<std::size_t>> token_starts(const Simulator& simulator, const std::string_view input)
{
    std::vector<std::size_t> starts{};

    for (std::size_t at{0}; at < input.size();)
    {
        const auto [token, length]{simulator.run(input.substr(at))};

        if (!token || length == 0)
        {
            return std::nullopt;
        }

        starts.push_back(at);

        at += length;
    }

    return starts;
}

/**
 * @brief Draws a number below a bound from a sequence.
 * @param sequence The sequence, advanced by the draw.
 * @param below The bound.
 * @return The number.
 */
std::size_t draw(std::mt19937& sequence, const std::size_t below)
{
    std::uniform_int_distribution<std::size_t> distribution{0, below - 1};

    return distribution(sequence);
}

/**
 * @brief Lists every word over an alphabet of length one to a bound, shortest first and in the alphabet's order among
 *        equally long ones.
 * @param alphabet The letters, in the order the words take them.
 * @param longest The bound.
 * @return The words.
 */
std::vector<std::string> words(const std::string_view alphabet, const std::size_t longest)
{
    std::vector<std::string> out{};

    std::vector<std::string> layer{""};

    for (std::size_t length{1}; length <= longest; ++length)
    {
        std::vector<std::string> next{};

        for (const auto& prefix : layer)
        {
            for (const auto byte : alphabet)
            {
                next.push_back(prefix + byte);
            }
        }

        out.insert(out.end(), next.begin(), next.end());

        layer = std::move(next);
    }

    return out;
}

/**
 * @brief Draws a random table: three to five states, the initial one among them, each byte of {a, b} leading from each
 *        to a random one of them, to a dead sink or nowhere, one or more of them but the initial accepting, and an
 *        island no transition reaches beside them.
 * @param sequence The sequence the table is drawn from.
 * @return The compiled table.
 */
Simulator random_table(std::mt19937& sequence)
{
    Builder builder{};

    std::vector<Dfa::State_t> states{builder.init_state()};

    for (std::size_t added{draw(sequence, 3) + 2}; added > 0; --added)
    {
        states.push_back(builder.next_state());
    }

    const auto sink{builder.next_state()};

    const auto island{builder.next_state()};

    for (const auto from : states)
    {
        for (const auto byte : std::string_view{"ab"})
        {
            // One target beyond the states is the sink, and one more is no transition at all.
            const auto target{draw(sequence, states.size() + 2)};

            if (target < states.size())
            {
                builder.add_transition(from, Label{byte}, states[target]);
            }
            else if (target == states.size())
            {
                builder.add_transition(from, Label{byte}, sink);
            }
        }
    }

    builder.add_transition(sink, Label{'a'}, sink);
    builder.add_transition(sink, Label{'b'}, sink);
    builder.add_transition(island, Label{'a'}, states.front());
    builder.add_transition(island, Label{'b'}, island);
    builder.add_accept_state(island, Token{7});

    const auto accepting{states[draw(sequence, states.size() - 1) + 1]};

    builder.add_accept_state(accepting, Token{1});

    for (std::size_t index{2}; index < states.size(); ++index)
    {
        if (draw(sequence, 3) == 0)
        {
            builder.add_accept_state(states[index], Token{1});
        }
    }

    return Simulator{builder.build()};
}

/**
 * @brief Returns whether a witness is what a refutation claims: a completely tokenizable input holding an occurrence of
 *        the window at which the gap is cut, a token beginning there or the input ending there, or crossed.
 * @param simulator The machine.
 * @param witness The witness.
 * @param window The window.
 * @param gap The gap.
 * @param cut Whether the gap is claimed cut rather than crossed.
 * @return True when it is.
 */
bool shows(
        const Simulator& simulator, const std::string_view witness, const std::string_view window,
        const std::size_t gap, const bool cut)
{
    const auto starts{token_starts(simulator, witness)};

    if (!starts)
    {
        return false;
    }

    for (auto at{witness.find(window)}; at != std::string_view::npos; at = witness.find(window, at + 1))
    {
        const auto is_cut{at + gap == witness.size() || std::ranges::binary_search(*starts, at + gap)};

        if (is_cut == cut)
        {
            return true;
        }
    }

    return false;
}

/**
 * @brief Notes the input's length at every gap of every occurrence of the window in it, unless a shorter one was seen.
 * @param shortest The records, extended in place.
 * @param window The window.
 * @param input The input.
 * @param starts The token starts of the input's maximal-munch scan.
 */
void note(
        Shortest_t& shortest, const std::string_view window, const std::string_view input,
        const std::vector<std::size_t>& starts)
{
    for (auto at{input.find(window)}; at != std::string_view::npos; at = input.find(window, at + 1))
    {
        for (std::size_t gap{0}; gap <= window.size(); ++gap)
        {
            const auto cut{at + gap == input.size() || std::ranges::binary_search(starts, at + gap)};

            shortest.try_emplace({window, gap, cut}, input.size());
        }
    }
}

/**
 * @brief Records a table by brute force: the shortest input per window, gap and cut, over every given input.
 * @param simulator The table.
 * @param inputs The inputs read.
 * @param windows The windows looked for.
 * @return The records.
 */
Shortest_t oracle(
        const Simulator& simulator, const std::vector<std::string>& inputs, const std::vector<std::string>& windows)
{
    Shortest_t shortest{};

    for (const auto& input : inputs)
    {
        const auto starts{token_starts(simulator, input)};

        if (!starts)
        {
            continue;
        }

        for (const auto& window : windows)
        {
            note(shortest, window, input, *starts);
        }
    }

    return shortest;
}

/**
 * @brief Adds a transition on every byte but the given ones, in byte order.
 * @param builder The DFA being built.
 * @param from The state the transitions leave.
 * @param to The state they enter.
 * @param taken The bytes left out.
 */
void add_every_byte_but(
        Builder& builder, const Dfa::State_t from, const Dfa::State_t to, const std::initializer_list<char> taken)
{
    for (std::size_t symbol{0}; symbol < Simulator::symbol_count; ++symbol)
    {
        const auto byte{static_cast<char>(symbol)};

        if (std::ranges::contains(taken, byte))
        {
            continue;
        }

        builder.add_transition(from, Label{byte}, to);
    }
}

/**
 * @brief Builds the six-state shape the flag and liveness tests read: q0 -a-> q1 accepting, q1 -b-> q2 accepting, q0
 *        -c-> q3 which accepts nothing and leads nowhere, and an island q4 -a-> q5 accepting that no input reaches.
 * @return The compiled table, its states q0 to q5 numbered 0 to 5.
 */
Simulator six_state_shape()
{
    Builder builder{};

    const auto q0{builder.init_state()};
    const auto q1{builder.next_state()};
    const auto q2{builder.next_state()};
    const auto q3{builder.next_state()};
    const auto q4{builder.next_state()};
    const auto q5{builder.next_state()};

    builder.add_accept_state(q1, Token{1});
    builder.add_accept_state(q2, Token{2});
    builder.add_accept_state(q5, Token{3});
    builder.add_transition(q0, Label{'a'}, q1);
    builder.add_transition(q1, Label{'b'}, q2);
    builder.add_transition(q0, Label{'c'}, q3);
    builder.add_transition(q4, Label{'a'}, q5);

    return Simulator{builder.build()};
}

/**
 * @brief Draws a complete automaton over {0, 1}: one to four states, each byte leading from each to a random one of
 *        them, and each state accepting with probability one half.
 * @param sequence The sequence the automaton is drawn from.
 * @return The automaton.
 */
Binary_automaton random_binary_automaton(std::mt19937& sequence)
{
    const auto states{draw(sequence, 4) + 1};

    Binary_automaton automaton{};

    for (std::size_t state{0}; state < states; ++state)
    {
        const auto on_zero{draw(sequence, states)};

        const auto on_one{draw(sequence, states)};

        automaton.next.push_back({on_zero, on_one});

        automaton.accepting.push_back(draw(sequence, 2) == 0);
    }

    return automaton;
}

/**
 * @brief Returns a shortest word over {0, 1} every automaton accepts, by a breadth-first walk of their product.
 * @param automata The automata.
 * @return The word, or std::nullopt when their intersection is empty.
 */
std::optional<std::string> shortest_common_word(const std::vector<Binary_automaton>& automata)
{
    const std::vector<std::size_t> start(automata.size(), 0);

    std::map<std::vector<std::size_t>, std::string> seen{{start, ""}};

    std::vector<std::vector<std::size_t>> frontier{start};

    for (std::size_t at{0}; at < frontier.size(); ++at)
    {
        const auto states{frontier[at]};

        const auto word{seen.at(states)};

        const auto accepts{[&](const std::size_t index) { return automata[index].accepting[states[index]]; }};

        const auto accepted{std::ranges::all_of(std::views::iota(std::size_t{0}, automata.size()), accepts)};

        if (accepted)
        {
            return word;
        }

        for (std::size_t bit{0}; bit < 2; ++bit)
        {
            std::vector<std::size_t> moved{};

            for (std::size_t index{0}; index < automata.size(); ++index)
            {
                moved.push_back(automata[index].next[states[index]][bit]);
            }

            const auto longer{word + static_cast<char>('0' + bit)};

            const auto [entry, inserted]{seen.try_emplace(moved, longer)};

            if (inserted)
            {
                frontier.push_back(moved);
            }
        }
    }

    return std::nullopt;
}

/**
 * @brief Builds one side of the certified-splitting paper's reductions from intersection non-emptiness over automata
 *        A_1 to A_m.
 *
 * Both sides hold 0, 1, x and the testers x^i y $ for 1 <= i <= m and y a word over {0, 1} that A_i rejects. For the
 * domain question the extension adds x^m y $ for every y; for the boundary question both sides hold $! as well and the
 * extension adds the wrappers x^m y $! for every y. The table is a chain of m states for the x, the first accepting, a
 * copy of every A_i behind its link of the chain, and the states the $ and the ! lead to.
 * @param automata The automata A_1 to A_m, at least one.
 * @param boundary Whether the sides are the boundary question's rather than the domain question's.
 * @param extension Whether the side is the extension, the second token set, rather than the first.
 * @return The compiled token set.
 */
Simulator reduction_side(const std::vector<Binary_automaton>& automata, const bool boundary, const bool extension)
{
    Builder builder{};

    const auto root{builder.init_state()};

    const auto digit{builder.next_state()};

    builder.add_accept_state(digit, Token{1});
    builder.add_transition(root, Label{'0'}, digit);
    builder.add_transition(root, Label{'1'}, digit);

    std::vector<Dfa::State_t> chain{};

    for (std::size_t link{0}; link < automata.size(); ++link)
    {
        chain.push_back(builder.next_state());
    }

    builder.add_accept_state(chain.front(), Token{2});
    builder.add_transition(root, Label{'x'}, chain.front());

    for (std::size_t link{1}; link < chain.size(); ++link)
    {
        builder.add_transition(chain[link - 1], Label{'x'}, chain[link]);
    }

    const auto tester{builder.next_state()};

    builder.add_accept_state(tester, Token{3});

    // A wrapper's $ leads to a state accepting the tester and one not, both of which ! takes to the wrapper's end; no
    // byte reaches them but on the boundary question's extension.
    const auto wrapper_tester{builder.next_state()};

    const auto wrapper_prefix{builder.next_state()};

    const auto wrapper{builder.next_state()};

    builder.add_accept_state(wrapper_tester, Token{3});
    builder.add_accept_state(wrapper, Token{4});
    builder.add_transition(wrapper_tester, Label{'!'}, wrapper);
    builder.add_transition(wrapper_prefix, Label{'!'}, wrapper);

    if (boundary)
    {
        const auto dollar{builder.next_state()};

        const auto bang{builder.next_state()};

        builder.add_accept_state(bang, Token{5});
        builder.add_transition(root, Label{'$'}, dollar);
        builder.add_transition(dollar, Label{'!'}, bang);
    }

    for (std::size_t index{0}; index < automata.size(); ++index)
    {
        const auto& [next, accepting]{automata[index]};

        const auto top{extension && index + 1 == automata.size()};

        std::vector<Dfa::State_t> copy{};

        for (std::size_t state{0}; state < next.size(); ++state)
        {
            copy.push_back(builder.next_state());
        }

        // The $ after y ends a tester when A_i rejects y or on the top link, where for boundaries it opens a wrapper.
        const auto dollar_from{[&](const Dfa::State_t from, const std::size_t state) {
            const auto rejects{!accepting[state]};

            if (top && boundary)
            {
                builder.add_transition(from, Label{'$'}, rejects ? wrapper_tester : wrapper_prefix);
            }
            else if (top || rejects)
            {
                builder.add_transition(from, Label{'$'}, tester);
            }
        }};

        dollar_from(chain[index], 0);

        for (std::size_t bit{0}; bit < 2; ++bit)
        {
            const auto symbol{static_cast<char>('0' + bit)};

            builder.add_transition(chain[index], Label{symbol}, copy[next[0][bit]]);

            for (std::size_t state{0}; state < next.size(); ++state)
            {
                builder.add_transition(copy[state], Label{symbol}, copy[next[state][bit]]);
            }
        }

        for (std::size_t state{0}; state < next.size(); ++state)
        {
            dollar_from(copy[state], state);
        }
    }

    return Simulator{builder.build()};
}

/**
 * @brief Builds the finite token set of the chosen words among a, b, aa, ab, ba and bb, as a trie.
 * @param chosen One bit per word, in that order.
 * @return The compiled token set, accepting nothing when no word is chosen.
 */
Simulator short_words(const std::size_t chosen)
{
    Builder builder{};

    std::map<std::string, Dfa::State_t, std::less<>> nodes{{"", builder.init_state()}};

    constexpr std::array<std::string_view, 6> candidates{"a", "b", "aa", "ab", "ba", "bb"};

    for (std::size_t index{0}; index < candidates.size(); ++index)
    {
        if (((chosen >> index) & 1U) == 0)
        {
            continue;
        }

        const auto word{candidates[index]};

        for (std::size_t length{1}; length <= word.size(); ++length)
        {
            const auto prefix{std::string{word.substr(0, length)}};

            if (nodes.contains(prefix))
            {
                continue;
            }

            const auto node{builder.next_state()};

            const auto parent{nodes.find(word.substr(0, length - 1))};

            const auto& [parent_prefix, parent_state]{*parent};

            builder.add_transition(parent_state, Label{word[length - 1]}, node);

            nodes.emplace(prefix, node);
        }

        const auto& [word_prefix, word_state]{*nodes.find(word)};

        builder.add_accept_state(word_state, Token{1});
    }

    return Simulator{builder.build()};
}

/**
 * @brief Returns the length of the shortest input among those given that each token set alone tokenizes completely,
 *        read off the maximal-munch scans of it under both.
 * @param simulator The token set the comparison starts from.
 * @param other The token set compared against.
 * @param inputs The inputs, none of them empty.
 * @return The two lengths, the first set's first, zero for a side no input given falls on.
 */
std::array<std::size_t, 2> shortest_exclusions(
        const Simulator& simulator, const Simulator& other, const std::vector<std::string>& inputs)
{
    std::array<std::size_t, 2> shortest{};

    for (const auto& input : inputs)
    {
        const auto mine{token_starts(simulator, input).has_value()};

        const auto theirs{token_starts(other, input).has_value()};

        if (mine == theirs)
        {
            continue;
        }

        const auto side{mine ? Tokenizing_side::first : Tokenizing_side::second};

        auto& length{shortest[std::to_underlying(side)]};

        if (length == 0 || input.size() < length)
        {
            length = input.size();
        }
    }

    return shortest;
}

/**
 * @brief Builds a finite token set of literals, each of its own kind, as a trie.
 * @param tokens Each literal, nonempty and distinct, with the ID of its kind.
 * @return The token set, accepting nothing when there is no literal.
 */
Dfa literal_tokens(const std::vector<std::pair<std::string_view, std::size_t>>& tokens)
{
    Builder builder{};

    std::map<std::string, Dfa::State_t, std::less<>> nodes{{"", builder.init_state()}};

    for (const auto& [word, kind] : tokens)
    {
        for (std::size_t length{1}; length <= word.size(); ++length)
        {
            const auto prefix{std::string{word.substr(0, length)}};

            if (nodes.contains(prefix))
            {
                continue;
            }

            const auto node{builder.next_state()};

            const auto parent{nodes.find(word.substr(0, length - 1))};

            const auto& [parent_prefix, parent_state]{*parent};

            builder.add_transition(parent_state, Label{word[length - 1]}, node);

            nodes.emplace(prefix, node);
        }

        const auto& [word_prefix, word_state]{*nodes.find(word)};

        builder.add_accept_state(word_state, Token{kind});
    }

    return builder.build();
}

/**
 * @brief Builds a finite token set of words among a, b, aa, ab, ba and bb, each absent, kept or discarded.
 * @param choice One base-three digit per word, in that order: zero leaves it out, one makes it a token of the kept kind
 *        1 and two of the discarded kind.
 * @return The token set, accepting nothing when every word is left out.
 */
Dfa kinded_words(const std::size_t choice)
{
    std::vector<std::pair<std::string_view, std::size_t>> tokens{};

    constexpr std::array<std::string_view, 6> candidates{"a", "b", "aa", "ab", "ba", "bb"};

    for (std::size_t index{0}, digits{choice}; index < candidates.size(); ++index, digits /= 3)
    {
        const auto kind{digits % 3};

        if (kind != 0)
        {
            tokens.emplace_back(candidates[index], kind);
        }
    }

    return literal_tokens(tokens);
}

/**
 * @brief Draws a random table as random_table() does, each accepting state of a kind drawn among one, two and three.
 * @param sequence The sequence the table is drawn from.
 * @return The table.
 */
Dfa random_kinded_table(std::mt19937& sequence)
{
    Builder builder{};

    std::vector<Dfa::State_t> states{builder.init_state()};

    for (std::size_t added{draw(sequence, 3) + 2}; added > 0; --added)
    {
        states.push_back(builder.next_state());
    }

    const auto sink{builder.next_state()};

    const auto island{builder.next_state()};

    for (const auto from : states)
    {
        for (const auto byte : std::string_view{"ab"})
        {
            // One target beyond the states is the sink, and one more is no transition at all.
            const auto target{draw(sequence, states.size() + 2)};

            if (target < states.size())
            {
                builder.add_transition(from, Label{byte}, states[target]);
            }
            else if (target == states.size())
            {
                builder.add_transition(from, Label{byte}, sink);
            }
        }
    }

    builder.add_transition(sink, Label{'a'}, sink);
    builder.add_transition(sink, Label{'b'}, sink);
    builder.add_transition(island, Label{'a'}, states.front());
    builder.add_transition(island, Label{'b'}, island);
    builder.add_accept_state(island, Token{7});

    const auto accepting{states[draw(sequence, states.size() - 1) + 1]};

    builder.add_accept_state(accepting, Token{draw(sequence, 3) + 1});

    for (std::size_t index{2}; index < states.size(); ++index)
    {
        if (draw(sequence, 3) == 0)
        {
            builder.add_accept_state(states[index], Token{draw(sequence, 3) + 1});
        }
    }

    return builder.build();
}

/**
 * @brief Scans an input by maximal munch from every token boundary and returns its kept tokens.
 * @param simulator The table.
 * @param ignored The IDs of the discarded tokens.
 * @param input The input.
 * @return The kept tokens, or std::nullopt when the scan does not consume every byte.
 */
Kept_t kept_scan(const Simulator& simulator, const std::vector<std::size_t>& ignored, const std::string_view input)
{
    std::vector<std::pair<std::size_t, std::size_t>> kept{};

    for (std::size_t at{0}; at < input.size();)
    {
        const auto [token, length]{simulator.run(input.substr(at))};

        if (!token || length == 0)
        {
            return std::nullopt;
        }

        if (!std::ranges::contains(ignored, token->id()))
        {
            kept.emplace_back(token->id(), length);
        }

        at += length;
    }

    return kept;
}

/**
 * @brief Returns the first cut before a byte holding the symbol, past the first, at which a completely tokenizable
 *        input is not safe modulo the discarded kinds, as the split-points paper's definition reads, and how it fails:
 *        the chunk before the cut not scanning, else the chunk from it not scanning, else their kept tokens differing.
 * @param simulator The table.
 * @param ignored The IDs of the discarded tokens.
 * @param symbol The byte the cuts stand before.
 * @param input The input.
 * @return The cut and its failure, or std::nullopt when the input does not scan or every cut is safe.
 */
std::optional<std::pair<std::size_t, Cut_failure>> first_unsafe_cut(
        const Simulator& simulator, const std::vector<std::size_t>& ignored, const char symbol,
        const std::string_view input)
{
    const auto whole{kept_scan(simulator, ignored, input)};

    if (!whole)
    {
        return std::nullopt;
    }

    for (std::size_t cut{1}; cut < input.size(); ++cut)
    {
        if (input[cut] != symbol)
        {
            continue;
        }

        const auto left{kept_scan(simulator, ignored, input.substr(0, cut))};

        if (!left)
        {
            return std::pair{cut, Cut_failure::left_incomplete};
        }

        const auto right{kept_scan(simulator, ignored, input.substr(cut))};

        if (!right)
        {
            return std::pair{cut, Cut_failure::right_incomplete};
        }

        auto spliced{*left};

        spliced.insert(spliced.end(), right->begin(), right->end());

        if (spliced != *whole)
        {
            return std::pair{cut, Cut_failure::streams_differ};
        }
    }

    return std::nullopt;
}

/**
 * @brief Enumerates every cut before a byte holding the symbol, past the first, of every completely tokenizable input
 *        given, each chunk scanned by maximal munch.
 * @param simulator The table.
 * @param ignored The IDs of the discarded tokens.
 * @param symbol The byte the cuts stand before.
 * @param inputs The inputs, shortest first.
 * @return The census.
 */
Cut_census cut_census(
        const Simulator& simulator, const std::vector<std::size_t>& ignored, const char symbol,
        const std::vector<std::string>& inputs)
{
    // Every chunk is scanned once: the views name bytes of the inputs, which outlive the map.
    std::map<std::string_view, Kept_t> scans{};

    const auto scanned{[&](const std::string_view input) -> const Kept_t& {
        const auto found{scans.find(input)};

        if (found != scans.end())
        {
            const auto& [known_chunk, known_kept]{*found};

            return known_kept;
        }

        const auto [entry, inserted]{scans.emplace(input, kept_scan(simulator, ignored, input))};

        const auto& [chunk, kept]{*entry};

        return kept;
    }};

    Cut_census census{};

    const auto note_length{[](std::size_t& shortest, const std::size_t length) {
        if (shortest == 0)
        {
            shortest = length;
        }
    }};

    for (const auto& input : inputs)
    {
        const auto& whole{scanned(input)};

        if (!whole)
        {
            continue;
        }

        const std::string_view view{input};

        for (std::size_t cut{1}; cut < view.size(); ++cut)
        {
            if (view[cut] != symbol)
            {
                continue;
            }

            const auto& left{scanned(view.substr(0, cut))};

            const auto& right{scanned(view.substr(cut))};

            if (!left)
            {
                note_length(census.left, view.size());
            }

            if (!right)
            {
                note_length(census.right, view.size());
            }

            if (!left || !right)
            {
                note_length(census.unsafe, view.size());

                continue;
            }

            auto spliced{*left};

            spliced.insert(spliced.end(), right->begin(), right->end());

            if (spliced != *whole)
            {
                note_length(census.unsafe, view.size());
            }
        }
    }

    return census;
}

/**
 * @brief Builds the token set of the reduction from intersection non-emptiness over the complete automata A_1 to A_k on
 *        {0, 1}, over the six symbols 0, 1, x, $, [ and #.
 *
 * The discarded kind holds the single symbols 0, 1, x, # and [, the testers x^i y $ for y a word A_i rejects, and the
 * wrapper [ # x^k {0, 1}* $ with exactly k x's; the kept kind, the single $. The table is the chain of the x's, its
 * first link the single x and its i-th link the start of a copy of A_i, beside the wrapper's states and the state every
 * token ending in $ but the kept one shares. Every input is completely tokenizable, and # is safe modulo the discarded
 * kind exactly when no word lies in every A_i: a common word y makes the chunk from the cut of [ # x^k y $ expose the
 * kept $, which the whole input's one wrapper hides. Without the kept $ there is one kind, discarded, and the chunk
 * from that cut does not scan at all.
 * @param automata The automata A_1 to A_k, at least one.
 * @param kept Whether the single $ is a token of the kept kind.
 * @return The table.
 */
Simulator hardness_tokens(const std::vector<Binary_automaton>& automata, const bool kept)
{
    Builder builder{};

    const auto root{builder.init_state()};

    const auto single{builder.next_state()};

    const auto bracket{builder.next_state()};

    const auto end{builder.next_state()};

    for (const auto state : {single, bracket, end})
    {
        builder.add_accept_state(state, Token{discarded_kind});
    }

    for (const auto symbol : std::string_view{"01#"})
    {
        builder.add_transition(root, Label{symbol}, single);
    }

    builder.add_transition(root, Label{'['}, bracket);

    if (kept)
    {
        const auto dollar{builder.next_state()};

        builder.add_accept_state(dollar, Token{1});
        builder.add_transition(root, Label{'$'}, dollar);
    }

    // The wrapper: [ then # then exactly k x's, then any bits, closed by $.
    std::vector<Dfa::State_t> wrapper{builder.next_state()};

    builder.add_transition(bracket, Label{'#'}, wrapper.front());

    for (std::size_t link{0}; link < automata.size(); ++link)
    {
        wrapper.push_back(builder.next_state());

        builder.add_transition(wrapper[link], Label{'x'}, wrapper.back());
    }

    builder.add_transition(wrapper.back(), Label{'0'}, wrapper.back());
    builder.add_transition(wrapper.back(), Label{'1'}, wrapper.back());
    builder.add_transition(wrapper.back(), Label{'$'}, end);

    std::vector<Dfa::State_t> chain{};

    for (std::size_t link{0}; link < automata.size(); ++link)
    {
        chain.push_back(builder.next_state());

        builder.add_transition(link == 0 ? root : chain[link - 1], Label{'x'}, chain.back());
    }

    builder.add_accept_state(chain.front(), Token{discarded_kind});

    for (std::size_t index{0}; index < automata.size(); ++index)
    {
        const auto& [next, accepting]{automata[index]};

        std::vector<Dfa::State_t> copy{};

        for (std::size_t state{0}; state < next.size(); ++state)
        {
            copy.push_back(builder.next_state());
        }

        for (std::size_t bit{0}; bit < 2; ++bit)
        {
            const auto symbol{static_cast<char>('0' + bit)};

            builder.add_transition(chain[index], Label{symbol}, copy[next[0][bit]]);

            for (std::size_t state{0}; state < next.size(); ++state)
            {
                builder.add_transition(copy[state], Label{symbol}, copy[next[state][bit]]);
            }
        }

        // The $ after y ends a tester when A_i rejects y, the empty y read at the chain's link itself.
        if (!accepting[0])
        {
            builder.add_transition(chain[index], Label{'$'}, end);
        }

        for (std::size_t state{0}; state < next.size(); ++state)
        {
            if (!accepting[state])
            {
                builder.add_transition(copy[state], Label{'$'}, end);
            }
        }
    }

    return Simulator{builder.build()};
}

/**
 * @brief Builds the same reduction over the three symbols 0, 1 and #, each of the six coded by a word no other's is a
 *        prefix of: # as #, $ as 1, and 0, 1, x and [ as 000, 001, 010 and 011, with the single 0 a further discarded
 *        token.
 *
 * Each transition of the six-symbol table becomes a path spelling its symbol's code, the paths out of one state sharing
 * their common prefixes, so the coded scan of a coded input reads the coded tokens of the scan of the input.
 * @param automata The automata A_1 to A_k, at least one.
 * @param kept Whether the coded $ is a token of the kept kind.
 * @return The table.
 */
Simulator coded_hardness_tokens(const std::vector<Binary_automaton>& automata, const bool kept)
{
    Builder builder{};

    // The intermediate states of the paths out of each state, by that state and the prefix spelled so far.
    std::map<std::pair<Dfa::State_t, std::string>, Dfa::State_t> along{};

    const auto path{[&](const Dfa::State_t from, const std::string_view code, const Dfa::State_t to) {
        auto at{from};

        for (std::size_t length{1}; length < code.size(); ++length)
        {
            const auto prefix{std::string{code.substr(0, length)}};

            const auto [entry, inserted]{along.try_emplace(std::pair{from, prefix}, Dfa::State_t{})};

            auto& [key, state]{*entry};

            if (inserted)
            {
                state = builder.next_state();

                builder.add_transition(at, Label{code[length - 1]}, state);
            }

            at = state;
        }

        builder.add_transition(at, Label{code.back()}, to);
    }};

    const auto code_of_bit{[](const std::size_t bit) { return bit == 0 ? std::string_view{"000"} : "001"; }};

    const auto root{builder.init_state()};

    const auto single{builder.next_state()};

    const auto bracket{builder.next_state()};

    const auto end{builder.next_state()};

    for (const auto state : {single, bracket, end})
    {
        builder.add_accept_state(state, Token{discarded_kind});
    }

    if (kept)
    {
        const auto dollar{builder.next_state()};

        builder.add_accept_state(dollar, Token{1});

        path(root, "1", dollar);
    }

    path(root, "#", single);
    path(root, "000", single);
    path(root, "001", single);

    // The state the coded 0, 1 and x pass through after their first 0 is the single symbol 0, discarded.
    const auto after_zero{along.at(std::pair{root, std::string{"0"}})};

    builder.add_accept_state(after_zero, Token{discarded_kind});

    path(root, "011", bracket);

    std::vector<Dfa::State_t> wrapper{builder.next_state()};

    path(bracket, "#", wrapper.front());

    for (std::size_t link{0}; link < automata.size(); ++link)
    {
        wrapper.push_back(builder.next_state());

        path(wrapper[link], "010", wrapper.back());
    }

    path(wrapper.back(), "000", wrapper.back());
    path(wrapper.back(), "001", wrapper.back());
    path(wrapper.back(), "1", end);

    std::vector<Dfa::State_t> chain{};

    for (std::size_t link{0}; link < automata.size(); ++link)
    {
        chain.push_back(builder.next_state());

        path(link == 0 ? root : chain[link - 1], "010", chain.back());
    }

    builder.add_accept_state(chain.front(), Token{discarded_kind});

    for (std::size_t index{0}; index < automata.size(); ++index)
    {
        const auto& [next, accepting]{automata[index]};

        std::vector<Dfa::State_t> copy{};

        for (std::size_t state{0}; state < next.size(); ++state)
        {
            copy.push_back(builder.next_state());
        }

        for (std::size_t bit{0}; bit < 2; ++bit)
        {
            path(chain[index], code_of_bit(bit), copy[next[0][bit]]);

            for (std::size_t state{0}; state < next.size(); ++state)
            {
                path(copy[state], code_of_bit(bit), copy[next[state][bit]]);
            }
        }

        if (!accepting[0])
        {
            path(chain[index], "1", end);
        }

        for (std::size_t state{0}; state < next.size(); ++state)
        {
            if (!accepting[state])
            {
                path(copy[state], "1", end);
            }
        }
    }

    return Simulator{builder.build()};
}

/**
 * @brief Builds the split-points paper's family whose complete scans need exponentially many states: over a, b and !,
 *        the tokens a, b, !! and a {a, b}^(k-1) b {a, b}^* !, every one of one kind.
 *
 * u v !! for u and v of length k tokenizes completely exactly when no position j has u_j = a and v_j = b, which no
 * automaton of fewer than 2^k states tells apart, so the products of the decision grow with k.
 * @param k The offset of the b the long tokens require, at least one.
 * @return The table, k + 4 live states.
 */
Dfa exponential_family(const std::size_t k)
{
    Builder builder{};

    const auto root{builder.init_state()};

    const auto bang{builder.next_state()};

    const auto closed{builder.next_state()};

    const auto body{builder.next_state()};

    std::vector<Dfa::State_t> stems{builder.next_state()};

    builder.add_accept_state(closed, Token{discarded_kind});
    builder.add_accept_state(stems.front(), Token{discarded_kind});
    builder.add_transition(root, Label{'a'}, stems.front());
    builder.add_transition(root, Label{'b'}, closed);
    builder.add_transition(root, Label{'!'}, bang);
    builder.add_transition(bang, Label{'!'}, closed);

    for (std::size_t length{1}; length < k; ++length)
    {
        stems.push_back(builder.next_state());

        builder.add_transition(stems[length - 1], Label{'a'}, stems.back());
        builder.add_transition(stems[length - 1], Label{'b'}, stems.back());
    }

    builder.add_transition(stems.back(), Label{'b'}, body);
    builder.add_transition(body, Label{'a'}, body);
    builder.add_transition(body, Label{'b'}, body);
    builder.add_transition(body, Label{'!'}, closed);

    return builder.build();
}

/**
 * @brief Draws a random table over a, b and #: the shape random_kinded_table() draws over a and b, a state the byte #
 *        leads to from the initial one accepting the discarded kind, and every other # transition drawn rarely, so that
 *        the byte # passes the separator condition on some tables and fails each of its clauses on others.
 *
 * Beside them an island no transition reaches accepts a kept kind and steps on # into the separator's state, so a walk
 * that admitted unreachable states would fail the second clause there. The initial state accepts on one draw in four,
 * so that some tables are nullable and decided through the positive-width equivalent the simulator unrolls.
 * @param sequence The sequence the table is drawn from.
 * @return The table.
 */
Dfa random_separated_table(std::mt19937& sequence)
{
    Builder builder{};

    std::vector<Dfa::State_t> states{builder.init_state()};

    for (std::size_t added{draw(sequence, 3) + 2}; added > 0; --added)
    {
        states.push_back(builder.next_state());
    }

    const auto separator{builder.next_state()};

    const auto sink{builder.next_state()};

    const auto island{builder.next_state()};

    // One target beyond the states is the sink, and one more is no transition at all.
    const auto connect{[&](const Dfa::State_t from, const char byte) {
        const auto target{draw(sequence, states.size() + 2)};

        if (target < states.size())
        {
            builder.add_transition(from, Label{byte}, states[target]);
        }
        else if (target == states.size())
        {
            builder.add_transition(from, Label{byte}, sink);
        }
    }};

    for (const auto from : states)
    {
        connect(from, 'a');
        connect(from, 'b');

        if (from != states.front() && draw(sequence, 6) == 0)
        {
            connect(from, '#');
        }
    }

    builder.add_transition(states.front(), Label{'#'}, separator);
    builder.add_accept_state(separator, Token{discarded_kind});

    for (const auto byte : std::string_view{"ab#"})
    {
        if (draw(sequence, 6) == 0)
        {
            connect(separator, byte);
        }
    }

    for (const auto byte : std::string_view{"ab#"})
    {
        builder.add_transition(sink, Label{byte}, sink);
    }

    builder.add_transition(island, Label{'#'}, separator);
    builder.add_accept_state(island, Token{7});

    const auto accepting{states[draw(sequence, states.size() - 1) + 1]};

    builder.add_accept_state(accepting, Token{draw(sequence, 3) + 1});

    for (std::size_t index{2}; index < states.size(); ++index)
    {
        if (draw(sequence, 3) == 0)
        {
            builder.add_accept_state(states[index], Token{draw(sequence, 3) + 1});
        }
    }

    if (draw(sequence, 4) == 0)
    {
        builder.add_accept_state(states.front(), Token{draw(sequence, 3) + 1});
    }

    return builder.build();
}

/**
 * @brief Draws a random literal token set over a, b and #: two to five distinct words of one to three bytes, each of a
 *        kind drawn among one, two and three, and the word # of the discarded kind on three draws in four.
 * @param sequence The sequence the set is drawn from.
 * @return The token set.
 */
Dfa random_separated_literals(std::mt19937& sequence)
{
    std::vector<std::pair<std::string, std::size_t>> drawn{};

    const auto add{[&](std::string word, const std::size_t kind) {
        if (!std::ranges::contains(drawn | std::views::keys, word))
        {
            drawn.emplace_back(std::move(word), kind);
        }
    }};

    if (draw(sequence, 4) != 0)
    {
        add("#", discarded_kind);
    }

    constexpr std::string_view alphabet{"ab#"};

    for (std::size_t count{draw(sequence, 4) + 2}; count > 0; --count)
    {
        std::string word{};

        for (std::size_t length{draw(sequence, 3) + 1}; length > 0; --length)
        {
            word.push_back(alphabet[draw(sequence, alphabet.size())]);
        }

        add(std::move(word), draw(sequence, 3) + 1);
    }

    std::vector<std::pair<std::string_view, std::size_t>> tokens{};

    for (const auto& [word, kind] : drawn)
    {
        tokens.emplace_back(word, kind);
    }

    return literal_tokens(tokens);
}

/**
 * @brief Returns whether a word is a token spelling: the scan reads it whole as one token.
 * @param simulator The table.
 * @param word The word.
 * @return True when the longest match of the word is all of it.
 */
bool spells_token(const Simulator& simulator, const std::string_view word)
{
    const auto [token, length]{simulator.run(word)};

    return token.has_value() && length == word.size();
}

/**
 * @brief Returns whether a word is a kept spelling: the scan reads it whole as one token of a kind not discarded.
 * @param simulator The table.
 * @param ignored The IDs of the discarded tokens.
 * @param word The word.
 * @return True when the word is a token spelling whose kind is kept.
 */
bool spells_kept(const Simulator& simulator, const std::vector<std::size_t>& ignored, const std::string_view word)
{
    const auto [token, length]{simulator.run(word)};

    return token.has_value() && length == word.size() && !std::ranges::contains(ignored, token->id());
}

/**
 * @brief Reads the separator condition's three clauses off the token spellings among the given words, by enumeration.
 * @param simulator The table.
 * @param ignored The IDs of the discarded tokens.
 * @param symbol The byte the kept tokens are joined by.
 * @param inputs The words, shortest first.
 * @return What the words show.
 */
Separator_census separator_census(
        const Simulator& simulator, const std::vector<std::size_t>& ignored, const char symbol,
        const std::vector<std::string>& inputs)
{
    Separator_census census{};

    const auto [alone, alone_length]{simulator.run(std::string{symbol})};

    census.discarded_alone = alone.has_value() && alone_length == 1 && std::ranges::contains(ignored, alone->id());

    std::set<char> first_bytes{};

    for (const auto& word : inputs)
    {
        if (spells_kept(simulator, ignored, word))
        {
            census.kept.push_back(word);

            first_bytes.insert(word.front());
        }
    }

    const auto shorter{[](std::optional<std::size_t>& shortest, const std::size_t length) {
        if (!shortest || length < *shortest)
        {
            shortest = length;
        }
    }};

    for (const auto& word : inputs)
    {
        if (!spells_token(simulator, word))
        {
            continue;
        }

        const auto extends{[&](const std::string& kept) {
            return kept.size() < word.size() && word.starts_with(kept) && word[kept.size()] == symbol;
        }};

        if (std::ranges::any_of(census.kept, extends))
        {
            shorter(census.after_kept, word.size());
        }

        if (word.size() >= 2 && word.front() == symbol && first_bytes.contains(word[1]))
        {
            shorter(census.before_kept, word.size());
        }
    }

    return census;
}

/**
 * @brief Walks the cloud of hypotheses written out as pairs of state and origin, the model is_split_window() decides
 *        by: every live state with an origin before the window, each byte moving every pair through a live transition,
 *        the origin set to the byte's offset where a non-re-entrant initial state reads it, and a fresh pair at the
 *        offset wherever some pair accepted before the byte.
 * @param simulator The table.
 * @param window The bytes read.
 * @return The pairs left, the origin std::numeric_limits<std::size_t>::max() marking a token begun before the window.
 */
std::set<std::pair<std::size_t, std::size_t>> reference_cloud(const Simulator& simulator, const std::string_view window)
{
    std::set<std::pair<std::size_t, std::size_t>> cloud{};

    const auto states{std::views::iota(std::size_t{0}, simulator.state_count())};

    for (const auto state : states)
    {
        if (simulator.is_live(state))
        {
            cloud.emplace(state, std::numeric_limits<std::size_t>::max());
        }
    }

    const auto init{simulator.init_state()};

    for (std::size_t at{0}; at < window.size(); ++at)
    {
        const auto byte{static_cast<unsigned char>(window[at])};

        const auto is_accepting{[&simulator](const std::size_t state) { return simulator.is_accepting(state); }};

        const auto accepting{std::ranges::any_of(cloud | std::views::keys, is_accepting)};

        std::set<std::pair<std::size_t, std::size_t>> next{};

        for (const auto& [state, origin] : cloud)
        {
            const auto to{simulator.step(state, byte)};

            if (!to || !simulator.is_live(*to))
            {
                continue;
            }

            const auto begins{state == init && !simulator.init_reentrant()};

            next.emplace(*to, begins ? at : origin);
        }

        const auto fresh{simulator.step(init, byte)};

        if (accepting && fresh && simulator.is_live(*fresh))
        {
            next.emplace(*fresh, at);
        }

        cloud = std::move(next);
    }

    return cloud;
}

} // namespace

TEST(Dfa_test, Empty_dfa_matches_nothing)
{
    Builder builder{};

    const Simulator simulator{builder.build()};

    const std::vector<char> input{};

    EXPECT_EQ(simulator.run(input), no_match);
}

TEST(Dfa_test, A_string_container_runs_empty_and_non_empty)
{
    Builder builder{};

    const auto q0{builder.init_state()};
    const auto q1{builder.next_state()};

    const Token token{1};

    builder.add_accept_state(q1, token);
    builder.add_transition(q0, Label{'a'}, q1);

    const Simulator simulator{builder.build()};

    EXPECT_EQ(simulator.run(std::string{}), no_match);
    EXPECT_EQ(simulator.run(std::string{"a"}), (Match_t{.token = token, .length = 1}));
}

TEST(Dfa_test, A_vector_container_runs_like_a_string)
{
    Builder builder{};

    const auto q0{builder.init_state()};
    const auto q1{builder.next_state()};

    const Token token{1};

    builder.add_accept_state(q1, token);
    builder.add_transition(q0, Label{'a'}, q1);

    const Simulator simulator{builder.build()};

    const std::vector<char> input{'a'};

    EXPECT_EQ(simulator.run(input), (Match_t{.token = token, .length = 1}));
}

TEST(Dfa_test, A_self_loop_matches_a_long_run_to_its_end)
{
    Builder builder{};

    const auto q0{builder.init_state()};

    const Token token{1};

    builder.add_accept_state(q0, token);
    builder.add_transition(q0, Label{'a'}, q0);

    const Simulator simulator{builder.build()};

    const std::string run(5000, 'a');

    EXPECT_EQ(simulator.run(run), (Match_t{.token = token, .length = run.size()}));
    EXPECT_EQ(simulator.run(run + "b"), (Match_t{.token = token, .length = run.size()}));
    EXPECT_EQ(simulator.run("b" + run), (Match_t{.token = token, .length = 0}));
}

TEST(Dfa_test, A_self_loop_matches_symbols_across_the_whole_byte_range)
{
    Builder builder{};

    const auto q0{builder.init_state()};

    const Token token{1};

    builder.add_accept_state(q0, token);

    // Symbols across the full byte range, including values that are negative as plain char.
    for (const char symbol : {'\x3F', '\x40', '\x7F', '\x80', '\xBF', '\xC0', '\xFF'})
    {
        builder.add_transition(q0, Label{symbol}, q0);
    }

    const Simulator simulator{builder.build()};

    const std::string input{"\x3F\x40\x7F\x80\xBF\xC0\xFF"};

    EXPECT_EQ(simulator.run(input), (Match_t{.token = token, .length = 7}));
}

TEST(Dfa_test, An_accepting_start_matches_the_empty_input)
{
    Builder builder{};

    const auto q0{builder.init_state()};

    const Token token{1};

    builder.add_accept_state(q0, token);

    const Simulator simulator{builder.build()};

    const std::vector<char> input{};

    EXPECT_EQ(simulator.run(input), (Match_t{.token = token, .length = 0}));
}

TEST(Dfa_test, Unrolling_an_accepting_start_keeps_every_scan_and_the_empty_match)
{
    // a* as one token: the start accepts and loops on a. Unrolled, a fresh start carries the loop's entry and does not
    // accept, the old start stays behind it as the loop, and nothing enters the fresh one; the simulator compiles the
    // set that way, so the empty match must still come back where the scan reports one.
    Builder builder{};

    const auto q0{builder.init_state()};

    const Token token{1};

    builder.add_accept_state(q0, token);
    builder.add_transition(q0, Label{'a'}, q0);

    const auto built{builder.build()};

    const auto unrolled{unroll_start(built)};

    EXPECT_NE(unrolled.init_state(), built.init_state());
    EXPECT_FALSE(unrolled.has_accept_token(unrolled.init_state()).has_value());
    EXPECT_EQ(unrolled.advance(unrolled.init_state(), 'a'), std::optional{built.init_state()});
    EXPECT_EQ(unrolled.advance(built.init_state(), 'a'), std::optional{built.init_state()});
    EXPECT_EQ(unrolled.transitions().size(), built.transitions().size() + 1);

    for (const auto& to : unrolled.transitions() | std::views::values)
    {
        EXPECT_NE(to, unrolled.init_state());
    }

    const Simulator simulator{built};

    EXPECT_TRUE(simulator.nullable());
    EXPECT_EQ(simulator.run(std::string{}), (Match_t{.token = token, .length = 0}));
    EXPECT_EQ(simulator.run(std::string{"aaa"}), (Match_t{.token = token, .length = 3}));
    EXPECT_EQ(simulator.run(std::string{"b"}), (Match_t{.token = token, .length = 0}));
    EXPECT_FALSE(simulator.is_split_point('a'));

    // A start that does not accept is returned as it is.
    Builder plain{};

    const auto p0{plain.init_state()};
    const auto p1{plain.next_state()};

    plain.add_accept_state(p1, token);
    plain.add_transition(p0, Label{'a'}, p1);

    const auto same{unroll_start(plain.build())};

    EXPECT_EQ(same.init_state(), p0);
    EXPECT_EQ(same.transitions().size(), 1U);

    // So is a start that does not accept but is returned to, [a]*b looping on a: what is never re-entered is the fresh
    // start alone, and the compiled start's re-entrancy is the Simulator's to report and every decision's to allow for.
    Builder looping{};

    const auto r0{looping.init_state()};
    const auto r1{looping.next_state()};

    looping.add_accept_state(r1, token);
    looping.add_transition(r0, Label{'a'}, r0);
    looping.add_transition(r0, Label{'b'}, r1);

    const auto looped{looping.build()};

    const auto kept{unroll_start(looped)};

    EXPECT_EQ(kept.init_state(), r0);
    EXPECT_EQ(kept.advance(kept.init_state(), 'a'), std::optional{r0});
    EXPECT_EQ(kept.transitions().size(), 2U);

    const Simulator compiled{looped};

    EXPECT_FALSE(compiled.nullable());
    EXPECT_TRUE(compiled.init_reentrant());
    EXPECT_FALSE(compiled.is_split_point('a'));
    EXPECT_FALSE(compiled.is_split_point('b'));
}

TEST(Dfa_test, Dense_numbering_makes_the_state_count_the_identifier_unrolling_enters_through)
{
    // A builder numbers states densely from zero, so a DFA's state count is both how many states it has and the first
    // identifier none of them uses. Unrolling an accepting start is entitled to that identifier for its fresh start,
    // and the unrolled automaton spans one state more.
    Builder builder{};

    const auto q0{builder.init_state()};
    const auto q1{builder.next_state()};
    const auto q2{builder.next_state()};

    const Token token{1};

    builder.add_accept_state(q0, token);
    builder.add_accept_state(q2, token);
    builder.add_transition(q0, Label{'a'}, q1);
    builder.add_transition(q1, Label{'b'}, q2);

    const auto built{builder.build()};

    const auto named{[](const Dfa& automaton) {
        std::set<Dfa::State_t> states{automaton.init_state()};

        for (const auto& [key, to] : automaton.transitions())
        {
            const auto& [from, label]{key};

            states.insert(from);

            states.insert(to);
        }

        for (const auto& state : automaton.accept_states() | std::views::keys)
        {
            states.insert(state);
        }

        return states;
    }};

    const auto states{named(built)};

    ASSERT_FALSE(states.empty());

    EXPECT_EQ(built.state_count(), states.size());
    EXPECT_EQ(built.state_count(), *states.rbegin() + 1);

    const auto unrolled{unroll_start(built)};

    EXPECT_EQ(unrolled.init_state(), built.state_count());
    EXPECT_FALSE(states.contains(unrolled.init_state()));
    EXPECT_EQ(unrolled.state_count(), built.state_count() + 1);
    EXPECT_EQ(named(unrolled).size(), states.size() + 1);
}

TEST(Dfa_test, A_loop_then_a_final_byte_matches_any_run_ending_in_it)
{
    Builder builder{};

    const auto q0{builder.init_state()};
    const auto q1{builder.next_state()};

    const Token token{1};

    builder.add_accept_state(q1, token);

    builder.add_transition(q0, Label{'a'}, q0);
    builder.add_transition(q0, Label{'b'}, q1);

    const Simulator simulator{builder.build()};

    EXPECT_EQ(simulator.run("b"), (Match_t{.token = token, .length = 1}));
    EXPECT_EQ(simulator.run("ab"), (Match_t{.token = token, .length = 2}));
    EXPECT_EQ(simulator.run("ba"), (Match_t{.token = token, .length = 1}));
    EXPECT_EQ(simulator.run("aab"), (Match_t{.token = token, .length = 3}));
    EXPECT_EQ(simulator.run("baa"), (Match_t{.token = token, .length = 1}));
    EXPECT_EQ(simulator.run("aaab"), (Match_t{.token = token, .length = 4}));
    EXPECT_EQ(simulator.run("baaa"), (Match_t{.token = token, .length = 1}));

    EXPECT_EQ(simulator.run("a"), no_match);
    EXPECT_EQ(simulator.run("aa"), no_match);
    EXPECT_EQ(simulator.run("aaa"), no_match);
    EXPECT_EQ(simulator.run("aaaa"), no_match);
}

TEST(Dfa_test, A_single_character_matches_one_byte)
{
    Builder builder{};

    const auto q0{builder.init_state()};
    const auto q1{builder.next_state()};

    const Token token{1};

    builder.add_accept_state(q1, token);

    builder.add_transition(q0, Label{'a'}, q1);

    const Simulator simulator{builder.build()};

    EXPECT_EQ(simulator.run("a"), (Match_t{.token = token, .length = 1}));
    EXPECT_EQ(simulator.run("aa"), (Match_t{.token = token, .length = 1}));

    EXPECT_EQ(simulator.run(""), no_match);
    EXPECT_EQ(simulator.run("b"), no_match);
}

TEST(Dfa_test, An_optional_character_matches_empty_or_one_byte)
{
    Builder builder{};

    const auto q0{builder.init_state()};
    const auto q1{builder.next_state()};

    const Token token_empty{1};
    const Token token_a{2};

    builder.add_accept_state(q0, token_empty);
    builder.add_accept_state(q1, token_a);

    builder.add_transition(q0, Label{'a'}, q1);

    const Simulator simulator{builder.build()};

    EXPECT_EQ(simulator.run(""), (Match_t{.token = token_empty, .length = 0}));
    EXPECT_EQ(simulator.run("a"), (Match_t{.token = token_a, .length = 1}));
    EXPECT_EQ(simulator.run("aa"), (Match_t{.token = token_a, .length = 1}));

    EXPECT_EQ(simulator.run("b"), (Match_t{.token = token_empty, .length = 0}));
    EXPECT_EQ(simulator.run("ba"), (Match_t{.token = token_empty, .length = 0}));
}

TEST(Dfa_test, A_sequence_matches_only_its_bytes_in_order)
{
    Builder builder{};

    const auto q0{builder.init_state()};
    const auto q1{builder.next_state()};
    const auto q2{builder.next_state()};

    const Token token{1};

    builder.add_accept_state(q2, token);

    builder.add_transition(q0, Label{'a'}, q1);
    builder.add_transition(q1, Label{'b'}, q2);

    const Simulator simulator{builder.build()};

    EXPECT_EQ(simulator.run("ab"), (Match_t{.token = token, .length = 2}));
    EXPECT_EQ(simulator.run("abc"), (Match_t{.token = token, .length = 2}));

    EXPECT_EQ(simulator.run("a"), no_match);
    EXPECT_EQ(simulator.run("b"), no_match);
}

TEST(Dfa_test, A_kleene_star_matches_every_run_including_the_empty_one)
{
    Builder builder{};

    const auto q0{builder.init_state()};

    const Token token{1};

    builder.add_accept_state(q0, token);

    builder.add_transition(q0, Label{'a'}, q0);

    const Simulator simulator{builder.build()};

    EXPECT_EQ(simulator.run(""), (Match_t{.token = token, .length = 0}));
    EXPECT_EQ(simulator.run("a"), (Match_t{.token = token, .length = 1}));
    EXPECT_EQ(simulator.run("aa"), (Match_t{.token = token, .length = 2}));
    EXPECT_EQ(simulator.run("aaa"), (Match_t{.token = token, .length = 3}));
    EXPECT_EQ(simulator.run("aaab"), (Match_t{.token = token, .length = 3}));

    EXPECT_EQ(simulator.run("b"), (Match_t{.token = token, .length = 0}));
    EXPECT_EQ(simulator.run("ba"), (Match_t{.token = token, .length = 0}));
    EXPECT_EQ(simulator.run("baa"), (Match_t{.token = token, .length = 0}));
    EXPECT_EQ(simulator.run("baaa"), (Match_t{.token = token, .length = 0}));
}

TEST(Dfa_test, A_branch_matches_either_alternative_with_its_token)
{
    Builder builder{};

    const auto q0{builder.init_state()};
    const auto q1{builder.next_state()};
    const auto q2{builder.next_state()};

    const Token token_a{1};
    const Token token_b{2};

    builder.add_accept_state(q1, token_a);
    builder.add_accept_state(q2, token_b);

    builder.add_transition(q0, Label{'a'}, q1);
    builder.add_transition(q0, Label{'b'}, q2);

    const Simulator simulator{builder.build()};

    EXPECT_EQ(simulator.run("a"), (Match_t{.token = token_a, .length = 1}));
    EXPECT_EQ(simulator.run("b"), (Match_t{.token = token_b, .length = 1}));
    EXPECT_EQ(simulator.run("ab"), (Match_t{.token = token_a, .length = 1}));
    EXPECT_EQ(simulator.run("aa"), (Match_t{.token = token_a, .length = 1}));

    EXPECT_EQ(simulator.run(""), no_match);
    EXPECT_EQ(simulator.run("c"), no_match);
    EXPECT_EQ(simulator.run("ca"), no_match);
    EXPECT_EQ(simulator.run("cb"), no_match);
}

TEST(Dfa_test, A_repeated_sequence_matches_every_whole_repetition)
{
    Builder builder{};

    const auto q0{builder.init_state()};
    const auto q1{builder.next_state()};
    const auto q2{builder.next_state()};
    const auto q3{builder.next_state()};

    const Token token{1};

    builder.add_accept_state(q3, token);

    builder.add_transition(q0, Label{'a'}, q1);
    builder.add_transition(q1, Label{'b'}, q2);
    builder.add_transition(q2, Label{'c'}, q3);
    builder.add_transition(q3, Label{'a'}, q1);

    const Simulator simulator{builder.build()};

    EXPECT_EQ(simulator.run("abc"), (Match_t{.token = token, .length = 3}));
    EXPECT_EQ(simulator.run("abca"), (Match_t{.token = token, .length = 3}));
    EXPECT_EQ(simulator.run("abcabc"), (Match_t{.token = token, .length = 6}));
    EXPECT_EQ(simulator.run("abcabcabc"), (Match_t{.token = token, .length = 9}));

    EXPECT_EQ(simulator.run(""), no_match);
    EXPECT_EQ(simulator.run("a"), no_match);
    EXPECT_EQ(simulator.run("ab"), no_match);
}

TEST(Dfa_test, A_prefix_loop_matches_up_to_the_sequence_after_it)
{
    Builder builder{};

    const auto q0{builder.init_state()};
    const auto q1{builder.next_state()};
    const auto q2{builder.next_state()};

    const Token token{1};

    builder.add_accept_state(q2, token);

    builder.add_transition(q0, Label{'a'}, q1);
    builder.add_transition(q1, Label{'b'}, q2);
    builder.add_transition(q0, Label{'x'}, q0);

    const Simulator simulator{builder.build()};

    EXPECT_EQ(simulator.run("ab"), (Match_t{.token = token, .length = 2}));
    EXPECT_EQ(simulator.run("xxab"), (Match_t{.token = token, .length = 4}));

    EXPECT_EQ(simulator.run("ax"), no_match);
}

TEST(Dfa_test, Two_numeric_branches_match_only_their_complete_sequences)
{
    Builder builder{};

    const auto q0{builder.init_state()};
    const auto q1{builder.next_state()};
    const auto q2{builder.next_state()};
    const auto q3{builder.next_state()};
    const auto q4{builder.next_state()};
    const auto q5{builder.next_state()};

    const Token token_123{1};
    const Token token_45{2};

    builder.add_accept_state(q3, token_123);
    builder.add_accept_state(q5, token_45);

    builder.add_transition(q0, Label{'1'}, q1);
    builder.add_transition(q1, Label{'2'}, q2);
    builder.add_transition(q2, Label{'3'}, q3);
    builder.add_transition(q0, Label{'4'}, q4);
    builder.add_transition(q4, Label{'5'}, q5);

    const Simulator simulator{builder.build()};

    EXPECT_EQ(simulator.run("45"), (Match_t{.token = token_45, .length = 2}));
    EXPECT_EQ(simulator.run("123"), (Match_t{.token = token_123, .length = 3}));
    EXPECT_EQ(simulator.run("1234"), (Match_t{.token = token_123, .length = 3}));

    EXPECT_EQ(simulator.run("12"), no_match);
    EXPECT_EQ(simulator.run("124"), no_match);
    EXPECT_EQ(simulator.run("467"), no_match);
}

TEST(Dfa_test, A_plus_loop_matches_one_or_more_bytes)
{
    Builder builder{};

    const auto q0{builder.init_state()};
    const auto q1{builder.next_state()};

    const Token token{1};

    builder.add_accept_state(q1, token);

    builder.add_transition(q0, Label{'a'}, q1);
    builder.add_transition(q1, Label{'a'}, q1);

    const Simulator simulator{builder.build()};

    EXPECT_EQ(simulator.run("a"), (Match_t{.token = token, .length = 1}));
    EXPECT_EQ(simulator.run("aa"), (Match_t{.token = token, .length = 2}));
    EXPECT_EQ(simulator.run("aaa"), (Match_t{.token = token, .length = 3}));
    EXPECT_EQ(simulator.run("aaaa"), (Match_t{.token = token, .length = 4}));

    EXPECT_EQ(simulator.run(""), no_match);
    EXPECT_EQ(simulator.run("b"), no_match);
}

TEST(Dfa_test, Split_points_are_the_bytes_only_the_initial_state_consumes)
{
    Builder builder{};

    const auto q0{builder.init_state()};
    const auto q1{builder.next_state()};
    const auto q2{builder.next_state()};

    const Token token_a{1};
    const Token token_b{2};

    // 'a' continues its own run (q1 loops), so it is not a split point; 'b' is consumed only from the initial state, so
    // it can only begin a token; 'c' is consumed nowhere, so it is safe only vacuously and is not reported, since no
    // input this automaton accepts can contain it.
    builder.add_accept_state(q1, token_a);
    builder.add_accept_state(q2, token_b);

    builder.add_transition(q0, Label{'a'}, q1);
    builder.add_transition(q1, Label{'a'}, q1);
    builder.add_transition(q0, Label{'b'}, q2);

    const Simulator simulator{builder.build()};

    EXPECT_FALSE(simulator.is_split_point('a'));
    EXPECT_TRUE(simulator.is_split_point('b'));
    EXPECT_FALSE(simulator.is_split_point('c'));
    EXPECT_TRUE(simulator.has_split_points());
}

TEST(Dfa_test, Unreachable_states_do_not_decertify)
{
    Builder builder{};

    const auto q0{builder.init_state()};
    const auto q1{builder.next_state()};
    const auto q2{builder.next_state()};
    const auto q3{builder.next_state()};

    const Token token_a{1};
    const Token token_b{2};

    builder.add_accept_state(q1, token_a);
    builder.add_accept_state(q3, token_b);

    builder.add_transition(q0, Label{'a'}, q1);

    // A live island no input reaches: q2 accepts by way of q3, so it survives the co-accessibility sweep, and it
    // consumes 'a' mid-token. No scan can ever be in it, so it must not cost 'a' its certificate.
    builder.add_transition(q2, Label{'a'}, q3);

    const Simulator simulator{builder.build()};

    EXPECT_TRUE(simulator.is_split_point('a'));
}

TEST(Dfa_test, Unreachable_transitions_do_not_make_the_initial_state_reentrant)
{
    Builder builder{};

    const auto q0{builder.init_state()};
    const auto q1{builder.next_state()};
    const auto q2{builder.next_state()};

    const Token token_a{1};

    builder.add_accept_state(q1, token_a);

    builder.add_transition(q0, Label{'a'}, q1);

    // q2 is unreachable, so its transition back into the initial state is not a way for a scan to return there and must
    // not defeat the "can only begin a token" reasoning that certifies 'a'.
    builder.add_transition(q2, Label{'b'}, q0);

    const Simulator simulator{builder.build()};

    EXPECT_TRUE(simulator.is_split_point('a'));
}

TEST(Dfa_test, Mandatory_core_is_proved_when_every_death_word_carries_it)
{
    Builder builder{};

    const auto q0{builder.init_state()};
    const auto q1{builder.next_state()};
    const auto q2{builder.next_state()};

    const Token token{1};

    // The confirming shape: q1 consumes every byte, and the only route out of its loop is 'a' into q2, whose sole live
    // byte returns. Every word that kills a scan sitting in q1 must therefore spell 'a' strictly before its killing
    // byte, which is exactly the license the accessor reports.
    builder.add_accept_state(q1, token);

    builder.add_transition(q0, Label{'s'}, q1);

    add_every_byte_but(builder, q1, q1, {'a'});

    builder.add_transition(q1, Label{'a'}, q2);
    builder.add_transition(q2, Label{'c'}, q1);

    const Simulator simulator{builder.build()};

    EXPECT_EQ(simulator.mandatory_core(), "a");
}

TEST(Dfa_test, Mandatory_core_stays_empty_when_a_second_route_dies_without_it)
{
    Builder builder{};

    const auto q0{builder.init_state()};
    const auto q1{builder.next_state()};
    const auto q2{builder.next_state()};
    const auto q3{builder.next_state()};

    const Token token{1};

    // The refuting shape: the same loop now has a second escape, 'z' into q3, so a scan can die by spelling "z" and
    // then a byte q3 refuses, a death word that never contains the 'a' the first route proposes. The proof fails and
    // the accessor stays empty, so no planner filter skips a cut the exhaustive walk finds.
    builder.add_accept_state(q1, token);

    builder.add_transition(q0, Label{'s'}, q1);

    add_every_byte_but(builder, q1, q1, {'a', 'z'});

    builder.add_transition(q1, Label{'a'}, q2);
    builder.add_transition(q2, Label{'c'}, q1);
    builder.add_transition(q1, Label{'z'}, q3);
    builder.add_transition(q3, Label{'c'}, q1);

    const Simulator simulator{builder.build()};

    EXPECT_EQ(simulator.mandatory_core(), "");
}

TEST(Dfa_test, Mandatory_core_keeps_the_longest_proved_candidate)
{
    // A chain of forced escapes: the only route from the hub loop to death spells 'x' then 'y' then 'z', and every
    // deviation returns to the loop. The three loop states are all input-total and propose the nested cores "xyz", "yz"
    // and "z", every one of which is proved, so the accessor keeps the longest. The same table is wired twice with the
    // proposing states allocated in opposite orders, and both answer the longest proposal, whatever the state order or
    // the proposal order.

    const auto build{[](const bool reversed) {
        Builder builder{};

        const auto q0{builder.init_state()};

        const auto first{builder.next_state()};
        const auto second{builder.next_state()};
        const auto third{builder.next_state()};

        const auto hub{reversed ? third : first};
        const auto middle{second};
        const auto low{reversed ? first : third};

        const auto killer{builder.next_state()};

        const Token token{1};

        builder.add_accept_state(hub, token);

        builder.add_transition(q0, Label{'s'}, hub);

        for (std::size_t symbol{0}; symbol < Simulator::symbol_count; ++symbol)
        {
            const auto byte{static_cast<char>(symbol)};

            if (byte != 'x')
            {
                builder.add_transition(hub, Label{byte}, hub);
            }

            if (byte != 'y')
            {
                builder.add_transition(middle, Label{byte}, hub);
            }

            if (byte != 'z')
            {
                builder.add_transition(low, Label{byte}, hub);
            }
        }

        builder.add_transition(hub, Label{'x'}, middle);
        builder.add_transition(middle, Label{'y'}, low);
        builder.add_transition(low, Label{'z'}, killer);
        builder.add_transition(killer, Label{'c'}, hub);

        return Simulator{builder.build()};
    }};

    EXPECT_EQ(build(false).mandatory_core(), "xyz");

    EXPECT_EQ(build(true).mandatory_core(), "xyz");
}

TEST(Dfa_test, Mandatory_core_breaks_equal_length_ties_in_state_order)
{
    Builder builder{};

    const auto q0{builder.init_state()};

    const Token token{1};

    // Twenty disconnected loops, each proving its own one-byte core within its own reach: every proposal is sound, so
    // the answer is a many-way tie the accessor breaks toward the earliest state. The published value is part of the
    // behavior the planner tests pin against, and the test pins it: the earliest state's core among twenty equal
    // candidates.
    constexpr std::size_t regions{20};

    for (std::size_t region{0}; region < regions; ++region)
    {
        const auto hub{builder.next_state()};
        const auto killer{builder.next_state()};

        const auto escape{static_cast<char>('a' + region)};

        builder.add_accept_state(hub, token);

        builder.add_transition(q0, Label{static_cast<char>('A' + region)}, hub);

        add_every_byte_but(builder, hub, hub, {escape});

        builder.add_transition(hub, Label{escape}, killer);
        builder.add_transition(killer, Label{'c'}, hub);
    }

    const Simulator simulator{builder.build()};

    EXPECT_EQ(simulator.mandatory_core(), "a");
}

TEST(Dfa_test, Mandatory_core_origin_stamps_do_not_leak_across_proofs)
{
    Builder builder{};

    const auto q0{builder.init_state()};
    const auto shorter{builder.next_state()};
    const auto longer{builder.next_state()};
    const auto immortal{builder.next_state()};
    const auto killer{builder.next_state()};

    const Token token{1};

    // The state indices are chosen so the first proof's origin cell and the second proof's refuting pair land on the
    // same physical slot: the two-byte proposal's origin occupies index four, and the one-byte proposal visits the
    // killer at prefix zero, which is index four again under its stride. The second proof visits that slot, finds the
    // refutation, and the answer is empty.
    builder.add_accept_state(immortal, token);

    builder.add_transition(q0, Label{'x'}, longer);
    builder.add_transition(q0, Label{'y'}, shorter);
    builder.add_transition(q0, Label{'v'}, immortal);

    for (std::size_t symbol{0}; symbol < Simulator::symbol_count; ++symbol)
    {
        const auto byte{static_cast<char>(symbol)};

        builder.add_transition(immortal, Label{byte}, immortal);

        if (byte != 'a' && byte != 'b')
        {
            builder.add_transition(shorter, Label{byte}, immortal);
        }

        if (byte != 'a')
        {
            builder.add_transition(longer, Label{byte}, immortal);
        }
    }

    builder.add_transition(shorter, Label{'a'}, killer);
    builder.add_transition(shorter, Label{'b'}, killer);
    builder.add_transition(longer, Label{'a'}, shorter);
    builder.add_transition(killer, Label{'c'}, immortal);

    const Simulator simulator{builder.build()};

    EXPECT_EQ(simulator.mandatory_core(), "");
}

TEST(Dfa_test, Mandatory_core_ignores_escapes_into_states_that_never_accept_again)
{
    Builder builder{};

    const auto q0{builder.init_state()};
    const auto hub{builder.next_state()};
    const auto killer{builder.next_state()};
    const auto dead{builder.next_state()};

    const Token token{1};

    // The hub's 'z' escape leads to a loop from which acceptance is unreachable, and only live targets count toward
    // input-totality. The hub is therefore not input-total, the 'a' whose only counterweight is that escape is not
    // proposed, and the accessor stays empty.
    builder.add_accept_state(hub, token);

    builder.add_transition(q0, Label{'s'}, hub);

    for (std::size_t symbol{0}; symbol < Simulator::symbol_count; ++symbol)
    {
        const auto byte{static_cast<char>(symbol)};

        if (byte != 'a' && byte != 'z')
        {
            builder.add_transition(hub, Label{byte}, hub);
        }

        builder.add_transition(dead, Label{byte}, dead);
    }

    builder.add_transition(hub, Label{'a'}, killer);
    builder.add_transition(hub, Label{'z'}, dead);
    builder.add_transition(killer, Label{'c'}, hub);

    const Simulator simulator{builder.build()};

    EXPECT_EQ(simulator.mandatory_core(), "");
}

TEST(Dfa_test, Mandatory_core_reaches_a_proposer_allocated_last)
{
    Builder builder{};

    const auto q0{builder.init_state()};
    const auto killer{builder.next_state()};
    const auto hub{builder.next_state()};

    const Token token{1};

    // The only proposing state carries the highest index on purpose: every derivation pass (predecessor construction,
    // canonical links, candidate collection) includes the final state, so this proposer's core is proved.
    builder.add_accept_state(hub, token);

    builder.add_transition(q0, Label{'s'}, hub);

    add_every_byte_but(builder, hub, hub, {'a'});

    builder.add_transition(hub, Label{'a'}, killer);
    builder.add_transition(killer, Label{'c'}, hub);

    const Simulator simulator{builder.build()};

    EXPECT_EQ(simulator.mandatory_core(), "a");
}

TEST(Dfa_test, Mandatory_core_origin_stamp_uses_the_current_proofs_stride)
{
    Builder builder{};

    const auto q0{builder.init_state()};
    const auto shorter{builder.next_state()};
    const auto killer{builder.next_state()};
    const auto longer{builder.next_state()};
    const auto immortal{builder.next_state()};

    const Token token{1};

    // The allocation puts the one-byte proposer at index one and its killer at index two, so the origin seed's stride,
    // the current proof's length rather than the longest, decides which cell the second proof visits to refute. The
    // two-byte proposal refutes first, the one-byte one refutes through the killer, and the answer is empty.
    builder.add_accept_state(shorter, token);
    builder.add_accept_state(longer, token);
    builder.add_accept_state(immortal, token);

    builder.add_transition(q0, Label{'x'}, shorter);
    builder.add_transition(q0, Label{'y'}, longer);
    builder.add_transition(q0, Label{'v'}, immortal);

    for (std::size_t symbol{0}; symbol < Simulator::symbol_count; ++symbol)
    {
        const auto byte{static_cast<char>(symbol)};

        builder.add_transition(immortal, Label{byte}, immortal);

        if (byte != 'a' && byte != 'b')
        {
            builder.add_transition(shorter, Label{byte}, immortal);
        }

        if (byte != 'd')
        {
            builder.add_transition(longer, Label{byte}, immortal);
        }
    }

    builder.add_transition(shorter, Label{'a'}, killer);
    builder.add_transition(shorter, Label{'b'}, killer);
    builder.add_transition(longer, Label{'d'}, shorter);
    builder.add_transition(killer, Label{'c'}, immortal);

    const Simulator simulator{builder.build()};

    EXPECT_EQ(simulator.mandatory_core(), "");
}

TEST(Dfa_test, Mandatory_core_generations_survive_more_proofs_than_a_byte_can_count)
{
    Builder builder{};

    const auto q0{builder.init_state()};

    const Token token{1};

    // Two hundred and fifty-six regions, each proposing a core its own second escape refutes, so two hundred and
    // fifty-six proofs run and every one carries a distinct stamp. The last proof reads every untouched cell as unseen,
    // finds its refutation, and the answer is empty.
    for (std::size_t region{0}; region < Simulator::symbol_count; ++region)
    {
        const auto hub{builder.next_state()};
        const auto killer{builder.next_state()};

        builder.add_accept_state(hub, token);

        builder.add_transition(q0, Label{static_cast<char>(region)}, hub);

        add_every_byte_but(builder, hub, hub, {'a', 'b'});

        builder.add_transition(hub, Label{'a'}, killer);
        builder.add_transition(hub, Label{'b'}, killer);
        builder.add_transition(killer, Label{'c'}, hub);
    }

    const Simulator simulator{builder.build()};

    EXPECT_EQ(simulator.mandatory_core(), "");
}

TEST(Dfa_test, Mandatory_core_matcher_rows_start_fresh_for_every_candidate)
{
    Builder builder{};

    const auto q0{builder.init_state()};

    const Token token{1};

    // Three loops proposing equal-length one-byte cores in allocation order: the first is refuted along its 0x81 route,
    // the second along its 0x80 route, and the third proves. The matcher table is rebuilt from zero for every
    // candidate, so the first proof's row-zero entry for byte 0x80 is gone when the second is refuted, and the third
    // core is the answer.

    const auto region{[&builder, &token](const char escape, const std::optional<char> refuter) {
        const auto hub{builder.next_state()};
        const auto killer{builder.next_state()};

        builder.add_accept_state(hub, token);

        for (std::size_t symbol{0}; symbol < Simulator::symbol_count; ++symbol)
        {
            const auto byte{static_cast<char>(symbol)};

            if (byte != escape && (!refuter || byte != *refuter))
            {
                builder.add_transition(hub, Label{byte}, hub);
            }
        }

        builder.add_transition(hub, Label{escape}, killer);

        if (refuter)
        {
            builder.add_transition(hub, Label{*refuter}, killer);
        }

        builder.add_transition(killer, Label{'c'}, hub);

        return hub;
    }};

    const auto first_hub{region(static_cast<char>(0x80), static_cast<char>(0x81))};

    builder.add_transition(q0, Label{'x'}, first_hub);

    const auto second_hub{region(static_cast<char>(0x01), static_cast<char>(0x80))};

    builder.add_transition(q0, Label{'y'}, second_hub);

    const auto third_hub{region(static_cast<char>(0x02), std::nullopt)};

    builder.add_transition(q0, Label{'z'}, third_hub);

    const Simulator simulator{builder.build()};

    EXPECT_EQ(simulator.mandatory_core(), std::string{static_cast<char>(0x02)});
}

TEST(Dfa_test, Mandatory_core_survives_a_core_longer_than_the_byte_range)
{
    Builder builder{};

    const auto q0{builder.init_state()};

    const Token token{1};

    constexpr std::size_t core_length{256};

    std::vector<Dfa::State_t> chain{};

    for (std::size_t at{0}; at <= core_length; ++at)
    {
        chain.push_back(builder.next_state());
    }

    // A 256-byte core: every matcher-table entry up to 256 holds its prefix count intact. The chain forces the full run
    // before the only death, and the accessor reports all 256 bytes.
    builder.add_accept_state(chain[0], token);

    builder.add_transition(q0, Label{'s'}, chain[0]);

    for (std::size_t at{0}; at < core_length; ++at)
    {
        add_every_byte_but(builder, chain[at], chain[0], {'a'});

        builder.add_transition(chain[at], Label{'a'}, chain[at + 1]);
    }

    builder.add_transition(chain[core_length], Label{'c'}, chain[0]);

    const Simulator simulator{builder.build()};

    EXPECT_EQ(simulator.mandatory_core(), std::string(core_length, 'a'));
}

TEST(Dfa_test, Mandatory_core_failure_table_chains_two_borders_in_construction)
{
    Builder builder{};

    const auto q0{builder.init_state()};
    const auto hub{builder.next_state()};
    const auto q1{builder.next_state()};
    const auto q2{builder.next_state()};
    const auto q3{builder.next_state()};
    const auto q4{builder.next_state()};
    const auto r5{builder.next_state()};
    const auto r6{builder.next_state()};
    const auto r7{builder.next_state()};
    const auto killer{builder.next_state()};

    const Token token{1};

    // The hub's proposal "aaabb" is refuted only by the alternate route spelling "aaabaabb", and telling those apart
    // hinges on the failure table built for the proposal itself: at its fourth position the construction chains through
    // two borders to land on zero, so the alternate route does not carry the proposal. The answer is the next proposal
    // down, "aabb", which both routes genuinely contain.
    builder.add_accept_state(hub, token);

    builder.add_transition(q0, Label{'s'}, hub);

    add_every_byte_but(builder, hub, hub, {'a'});
    add_every_byte_but(builder, q1, hub, {'a'});
    add_every_byte_but(builder, q2, hub, {'a'});
    add_every_byte_but(builder, q3, hub, {'b'});
    add_every_byte_but(builder, q4, hub, {'b', 'a'});
    add_every_byte_but(builder, r5, hub, {'a'});
    add_every_byte_but(builder, r6, hub, {'b'});
    add_every_byte_but(builder, r7, hub, {'b'});

    builder.add_transition(hub, Label{'a'}, q1);
    builder.add_transition(q1, Label{'a'}, q2);
    builder.add_transition(q2, Label{'a'}, q3);
    builder.add_transition(q3, Label{'b'}, q4);
    builder.add_transition(q4, Label{'b'}, killer);
    builder.add_transition(q4, Label{'a'}, r5);
    builder.add_transition(r5, Label{'a'}, r6);
    builder.add_transition(r6, Label{'b'}, r7);
    builder.add_transition(r7, Label{'b'}, killer);
    builder.add_transition(killer, Label{'c'}, hub);

    const Simulator simulator{builder.build()};

    EXPECT_EQ(simulator.mandatory_core(), "aabb");
}

TEST(Dfa_test, Mandatory_core_seeding_reads_both_ends_of_the_alphabet)
{
    // The killer consumes every byte except one, placed at either end of the alphabet, so its death is visible only to
    // a seeding pass covering the full symbol range from zero to the last byte; both placements prove the core the
    // hub's escape carries.

    const auto build{[](const std::size_t missing) {
        Builder builder{};

        const auto q0{builder.init_state()};
        const auto hub{builder.next_state()};
        const auto killer{builder.next_state()};

        const Token token{1};

        builder.add_accept_state(hub, token);

        builder.add_transition(q0, Label{'s'}, hub);

        for (std::size_t symbol{0}; symbol < Simulator::symbol_count; ++symbol)
        {
            const auto byte{static_cast<char>(symbol)};

            if (byte != 'a')
            {
                builder.add_transition(hub, Label{byte}, hub);
            }

            if (symbol != missing)
            {
                builder.add_transition(killer, Label{byte}, hub);
            }
        }

        builder.add_transition(hub, Label{'a'}, killer);

        return Simulator{builder.build()};
    }};

    EXPECT_EQ(build(0x00).mandatory_core(), "a");

    EXPECT_EQ(build(0xFF).mandatory_core(), "a");
}

TEST(Dfa_test, Mandatory_core_reverse_search_reads_the_last_byte)
{
    Builder builder{};

    const auto q0{builder.init_state()};
    const auto hub{builder.next_state()};
    const auto tail{builder.next_state()};

    const Token token{1};

    // The only route from the hub to death rides the alphabet's final byte, so the backward search's predecessor edges
    // are built through the very last symbol; the hub has a depth and the escape proves a core.
    builder.add_accept_state(hub, token);

    builder.add_transition(q0, Label{'s'}, hub);

    add_every_byte_but(builder, hub, hub, {static_cast<char>(0xFF)});

    builder.add_transition(hub, Label{static_cast<char>(0xFF)}, tail);
    builder.add_transition(tail, Label{'c'}, hub);

    const Simulator simulator{builder.build()};

    EXPECT_EQ(simulator.mandatory_core(), std::string{static_cast<char>(0xFF)});
}

TEST(Dfa_test, Mandatory_core_canonical_word_starts_at_the_zeroth_byte)
{
    Builder builder{};

    const auto q0{builder.init_state()};
    const auto hub{builder.next_state()};
    const auto middle{builder.next_state()};
    const auto killer{builder.next_state()};

    const Token token{1};

    // The shortest death word leaves the hub on byte zero, so the canonical-word pass choosing the smallest byte one
    // layer shallower scans from the alphabet's start, and spells the two-byte core the route proves.
    builder.add_accept_state(hub, token);

    builder.add_transition(q0, Label{'s'}, hub);

    for (std::size_t symbol{1}; symbol < Simulator::symbol_count; ++symbol)
    {
        const auto byte{static_cast<char>(symbol)};

        builder.add_transition(hub, Label{byte}, hub);

        if (byte != 'a')
        {
            builder.add_transition(middle, Label{byte}, hub);
        }
    }

    builder.add_transition(hub, Label{static_cast<char>(0)}, middle);
    builder.add_transition(middle, Label{static_cast<char>(0)}, hub);
    builder.add_transition(middle, Label{'a'}, killer);
    builder.add_transition(killer, Label{'c'}, hub);

    const Simulator simulator{builder.build()};

    EXPECT_EQ(simulator.mandatory_core(), (std::string{"\0a", 2}));
}

TEST(Dfa_test, Mandatory_core_proofs_do_not_inherit_the_previous_searchs_footprint)
{
    Builder builder{};

    const auto q0{builder.init_state()};
    const auto slow{builder.next_state()};
    const auto fast{builder.next_state()};
    const auto immortal{builder.next_state()};

    const Token token{1};

    // Two candidates of different lengths both refute through the initial state's dead bytes, and because the initial
    // state's index is zero, the pair it contributes lands in the same buffer cell under both proofs' strides. Each
    // search starts from a clean footprint, so the second revisits the cell, finds the refutation, and the answer is
    // empty.
    builder.add_accept_state(immortal, token);

    builder.add_transition(q0, Label{'s'}, fast);
    builder.add_transition(q0, Label{'t'}, slow);
    builder.add_transition(q0, Label{'v'}, immortal);

    for (std::size_t symbol{0}; symbol < Simulator::symbol_count; ++symbol)
    {
        const auto byte{static_cast<char>(symbol)};

        builder.add_transition(immortal, Label{byte}, immortal);

        if (symbol < 'a')
        {
            builder.add_transition(fast, Label{byte}, immortal);
            builder.add_transition(slow, Label{byte}, immortal);
        }
        else
        {
            builder.add_transition(fast, Label{byte}, q0);
            builder.add_transition(slow, Label{byte}, fast);
        }
    }

    const Simulator simulator{builder.build()};

    EXPECT_EQ(simulator.mandatory_core(), "");
}

TEST(Dfa_test, Mandatory_core_exemption_follows_the_initial_states_reentrancy)
{
    // The same table twice, differing in one edge: where the killer state's surviving byte returns. Both tables funnel
    // every death through 'p' then 'q' from the initial state and through 'q' alone from qb, so q0 proposes "pq" and qb
    // proposes "q", and both proposals are proved from their own states. When the surviving byte returns to the initial
    // state, a scan can sit there mid-input, q0 is a required state, and its longer core is the answer. When it returns
    // to the absorbing loop instead, nothing re-enters q0, the window hypothesis at q0 renames rather than survives,
    // and the exemption must drop its proposal.

    const auto build{[](const bool reentrant) {
        Builder builder{};

        const auto q0{builder.init_state()};
        const auto qb{builder.next_state()};
        const auto qa{builder.next_state()};
        const auto ql{builder.next_state()};

        const Token token{1};

        builder.add_accept_state(ql, token);

        for (std::size_t symbol{0}; symbol < Simulator::symbol_count; ++symbol)
        {
            const auto byte{static_cast<char>(symbol)};

            if (byte != 'p')
            {
                builder.add_transition(q0, Label{byte}, ql);
            }

            if (byte != 'q')
            {
                builder.add_transition(qb, Label{byte}, ql);
            }

            builder.add_transition(ql, Label{byte}, ql);
        }

        builder.add_transition(q0, Label{'p'}, qb);
        builder.add_transition(qb, Label{'q'}, qa);
        builder.add_transition(qa, Label{'c'}, reentrant ? q0 : ql);

        return Simulator{builder.build()};
    }};

    EXPECT_EQ(build(true).mandatory_core(), "pq");

    EXPECT_EQ(build(false).mandatory_core(), "q");
}

TEST(Dfa_test, Mandatory_core_stays_empty_when_the_killing_byte_itself_completes_the_core)
{
    Builder builder{};

    const auto q0{builder.init_state()};
    const auto q1{builder.next_state()};
    const auto q2{builder.next_state()};
    const auto q3{builder.next_state()};

    const Token token{1};

    // The refuting shape for the order of the two checks: the second escape 'z' leads to a state that dies exactly on
    // 'a', so the death word "za" carries the proposed core only as its own killing byte. Too late is not carried: a
    // certified window built on this table could end on the core with nothing after it, so the proof notices the death
    // before reading the killing byte, and refuses.
    builder.add_accept_state(q1, token);

    builder.add_transition(q0, Label{'s'}, q1);

    for (std::size_t symbol{0}; symbol < Simulator::symbol_count; ++symbol)
    {
        const auto byte{static_cast<char>(symbol)};

        if (byte != 'a' && byte != 'z')
        {
            builder.add_transition(q1, Label{byte}, q1);
        }

        if (byte != 'a')
        {
            builder.add_transition(q3, Label{byte}, q1);
        }
    }

    builder.add_transition(q1, Label{'a'}, q2);
    builder.add_transition(q2, Label{'c'}, q1);
    builder.add_transition(q1, Label{'z'}, q3);

    const Simulator simulator{builder.build()};

    EXPECT_EQ(simulator.mandatory_core(), "");
}

TEST(Dfa_test, Mandatory_core_survives_a_stretched_run_inside_its_own_prefix)
{
    Builder builder{};

    const auto q0{builder.init_state()};
    const auto q1{builder.next_state()};
    const auto q2{builder.next_state()};
    const auto q3{builder.next_state()};
    const auto q4{builder.next_state()};

    const Token token{1};

    // Death spells at least two 'a's and then 'b', but the run of 'a's can stretch, so on "aaab" the matcher falls back
    // across the border of "aab" keeping the two 'a's it has already seen. The failure links keep the full proposal,
    // and the stretched run carries the core "aab".
    builder.add_accept_state(q1, token);

    builder.add_transition(q0, Label{'s'}, q1);

    for (std::size_t symbol{0}; symbol < Simulator::symbol_count; ++symbol)
    {
        const auto byte{static_cast<char>(symbol)};

        if (byte != 'a')
        {
            builder.add_transition(q1, Label{byte}, q1);
            builder.add_transition(q2, Label{byte}, q1);
        }

        if (byte != 'a' && byte != 'b')
        {
            builder.add_transition(q3, Label{byte}, q1);
        }
    }

    builder.add_transition(q1, Label{'a'}, q2);
    builder.add_transition(q2, Label{'a'}, q3);
    builder.add_transition(q3, Label{'a'}, q3);
    builder.add_transition(q3, Label{'b'}, q4);
    builder.add_transition(q4, Label{'c'}, q1);

    const Simulator simulator{builder.build()};

    EXPECT_EQ(simulator.mandatory_core(), "aab");
}

TEST(Dfa_test, Mandatory_core_shrinks_when_an_overlapping_route_only_pretends_to_carry_it)
{
    Builder builder{};

    const auto q0{builder.init_state()};
    const auto q1{builder.next_state()};
    const auto q2{builder.next_state()};
    const auto q3{builder.next_state()};
    const auto q4{builder.next_state()};
    const auto q5{builder.next_state()};
    const auto q6{builder.next_state()};

    const Token token{1};

    // Two escapes share the prefix "ab": one dies after "aba" and proposes that word as the core, the other dies after
    // "abba" and refutes it, because "abba" holds no "aba". The failure links read the second 'b' of "abb" as nothing
    // matched, so the final 'a' completes no core. The answer is the shared suffix "ba", which both death words do
    // carry.
    builder.add_accept_state(q1, token);

    builder.add_transition(q0, Label{'s'}, q1);

    for (std::size_t symbol{0}; symbol < Simulator::symbol_count; ++symbol)
    {
        const auto byte{static_cast<char>(symbol)};

        if (byte != 'a')
        {
            builder.add_transition(q1, Label{byte}, q1);
        }

        if (byte != 'b')
        {
            builder.add_transition(q2, Label{byte}, q1);
        }

        if (byte != 'a' && byte != 'b')
        {
            builder.add_transition(q3, Label{byte}, q1);
        }

        if (byte != 'a')
        {
            builder.add_transition(q5, Label{byte}, q1);
        }
    }

    builder.add_transition(q1, Label{'a'}, q2);
    builder.add_transition(q2, Label{'b'}, q3);
    builder.add_transition(q3, Label{'a'}, q4);
    builder.add_transition(q4, Label{'c'}, q1);
    builder.add_transition(q3, Label{'b'}, q5);
    builder.add_transition(q5, Label{'a'}, q6);
    builder.add_transition(q6, Label{'c'}, q1);

    const Simulator simulator{builder.build()};

    EXPECT_EQ(simulator.mandatory_core(), "ba");
}

TEST(Dfa_test, Mandatory_core_refutation_reaches_both_ends_of_the_alphabet)
{
    // The refuting route dies on one byte and on nothing else, and that byte sits at either end of the alphabet: the
    // proof search reads every symbol from 0x00 to 0xFF, so both deaths refute the 'a' the other route proposes. The
    // shape is otherwise the familiar two-route refutation.

    const auto build{[](const std::size_t edge) {
        Builder builder{};

        const auto q0{builder.init_state()};
        const auto q1{builder.next_state()};
        const auto q2{builder.next_state()};
        const auto q3{builder.next_state()};

        const Token token{1};

        builder.add_accept_state(q1, token);

        builder.add_transition(q0, Label{'s'}, q1);

        for (std::size_t symbol{0}; symbol < Simulator::symbol_count; ++symbol)
        {
            const auto byte{static_cast<char>(symbol)};

            if (byte != 'a' && byte != 'z')
            {
                builder.add_transition(q1, Label{byte}, q1);
            }

            if (symbol != 0x01)
            {
                builder.add_transition(q2, Label{byte}, q1);
            }

            if (symbol != edge)
            {
                builder.add_transition(q3, Label{byte}, q1);
            }
        }

        builder.add_transition(q1, Label{'a'}, q2);
        builder.add_transition(q1, Label{'z'}, q3);

        return Simulator{builder.build()};
    }};

    EXPECT_EQ(build(0xFF).mandatory_core(), "");

    EXPECT_EQ(build(0x00).mandatory_core(), "");
}

TEST(Dfa_test, Mandatory_core_revisits_a_state_under_a_different_matcher_prefix)
{
    Builder builder{};

    const auto q0{builder.init_state()};
    const auto q1{builder.next_state()};
    const auto q2{builder.next_state()};

    const Token token{1};

    // The initial state's proposal "zz" is refuted only along "zy" followed by "zz": the search reaches q1 first with
    // one byte matched and later with none, and the refutation lives behind the second visit. The search keys its seen
    // set on the pair it reaches, so it walks the refuting route and the answer is the proved "z".
    builder.add_accept_state(q1, token);

    for (std::size_t symbol{0}; symbol < Simulator::symbol_count; ++symbol)
    {
        const auto byte{static_cast<char>(symbol)};

        if (byte != 'z')
        {
            builder.add_transition(q0, Label{byte}, q0);
        }

        if (byte != 'y' && byte != 'z')
        {
            builder.add_transition(q1, Label{byte}, q0);
        }

        if (byte != 'z')
        {
            builder.add_transition(q2, Label{byte}, q0);
        }
    }

    builder.add_transition(q0, Label{'z'}, q1);
    builder.add_transition(q1, Label{'y'}, q1);
    builder.add_transition(q1, Label{'z'}, q2);

    const Simulator simulator{builder.build()};

    EXPECT_EQ(simulator.mandatory_core(), "z");
}

TEST(Dfa_test, Mandatory_core_matcher_falls_back_across_several_borders_at_once)
{
    Builder builder{};

    const auto q0{builder.init_state()};
    const auto hub{builder.next_state()};
    const auto n1{builder.next_state()};
    const auto n2{builder.next_state()};
    const auto n3{builder.next_state()};
    const auto m4{builder.next_state()};
    const auto m5{builder.next_state()};
    const auto m6{builder.next_state()};
    const auto killer{builder.next_state()};

    const Token token{1};

    // Death spells "abab" or "abaabab" from the hub, so the proposal is "abab" and the longer route carries it only
    // because its tail overlaps its own middle: on "abaa" the matcher falls from three matched through one to zero and
    // back up, two borders in a single byte, and the answer is the full proposal.
    builder.add_accept_state(hub, token);

    builder.add_transition(q0, Label{'s'}, hub);

    add_every_byte_but(builder, hub, hub, {'a'});
    add_every_byte_but(builder, n1, hub, {'b'});
    add_every_byte_but(builder, n2, hub, {'a'});
    add_every_byte_but(builder, n3, hub, {'b', 'a'});
    add_every_byte_but(builder, m4, hub, {'b'});
    add_every_byte_but(builder, m5, hub, {'a'});
    add_every_byte_but(builder, m6, hub, {'b'});

    builder.add_transition(hub, Label{'a'}, n1);
    builder.add_transition(n1, Label{'b'}, n2);
    builder.add_transition(n2, Label{'a'}, n3);
    builder.add_transition(n3, Label{'b'}, killer);
    builder.add_transition(n3, Label{'a'}, m4);
    builder.add_transition(m4, Label{'b'}, m5);
    builder.add_transition(m5, Label{'a'}, m6);
    builder.add_transition(m6, Label{'b'}, killer);
    builder.add_transition(killer, Label{'c'}, hub);

    const Simulator simulator{builder.build()};

    EXPECT_EQ(simulator.mandatory_core(), "abab");
}

TEST(Dfa_test, Mandatory_core_failure_links_chain_while_the_table_is_built)
{
    Builder builder{};

    const auto q0{builder.init_state()};

    std::array<Dfa::State_t, 7> chain{};

    for (auto& state : chain)
    {
        state = builder.next_state();
    }

    const Token token{1};

    // The KMP prefix automaton of "aabaaaa", laid out as live states: every 'a'/'b' edge follows the matcher, every
    // other byte restarts. The proposal is the full word, and the death route that reads "aabaaab" mid-way still
    // carries it, which the failure table knows by inheriting progress through the word's border, so the answer is the
    // full word. The construction here never needs more than one fallback hop; the chained multi-hop case is the
    // "aaabb" test's job.
    builder.add_accept_state(chain[0], token);

    const auto pair_edges{[&builder](const Dfa::State_t from, const Dfa::State_t on_a, const Dfa::State_t on_b) {
        builder.add_transition(from, Label{'a'}, on_a);
        builder.add_transition(from, Label{'b'}, on_b);
    }};

    pair_edges(q0, chain[0], q0);
    pair_edges(chain[0], chain[1], q0);
    pair_edges(chain[1], chain[1], chain[2]);
    pair_edges(chain[2], chain[3], q0);
    pair_edges(chain[3], chain[4], q0);
    pair_edges(chain[4], chain[5], chain[2]);
    pair_edges(chain[5], chain[6], chain[2]);

    for (std::size_t symbol{0}; symbol < Simulator::symbol_count; ++symbol)
    {
        const auto byte{static_cast<char>(symbol)};

        if (byte != 'a' && byte != 'b')
        {
            builder.add_transition(q0, Label{byte}, q0);

            for (const auto state : chain)
            {
                builder.add_transition(state, Label{byte}, q0);
            }
        }
    }

    builder.add_transition(chain[6], Label{'x'}, q0);

    const Simulator simulator{builder.build()};

    EXPECT_EQ(simulator.mandatory_core(), "aabaaaa");
}

TEST(Dfa_test, Accelerated_runs_preserve_longest_match)
{
    Builder builder{};

    const auto q0{builder.init_state()};
    const auto q1{builder.next_state()};
    const auto q2{builder.next_state()};
    const auto q3{builder.next_state()};

    const Token token_a{1};
    const Token token_ab{2};

    // Tokens "a" and "a+b": q2 self-loops on 'a' without accepting, so a long all-'a' input walks deep into q2 and must
    // still resolve to the one-character token seen before the run.
    builder.add_accept_state(q1, token_a);
    builder.add_accept_state(q3, token_ab);

    builder.add_transition(q0, Label{'a'}, q1);
    builder.add_transition(q1, Label{'a'}, q2);
    builder.add_transition(q2, Label{'a'}, q2);
    builder.add_transition(q1, Label{'b'}, q3);
    builder.add_transition(q2, Label{'b'}, q3);

    const Simulator simulator{builder.build()};

    const std::string run_with_b{std::string(40, 'a') + 'b'};

    std::vector<std::pair<std::size_t, std::size_t>> tokens{};

    const auto collect{[&tokens](const Token& token, const std::size_t length, std::uint64_t) {
        tokens.emplace_back(token.id(), length);
    }};

    auto consumed{simulator.run_all(run_with_b.cbegin(), run_with_b.cend(), collect)};

    EXPECT_EQ(consumed, run_with_b.size());
    ASSERT_EQ(tokens.size(), 1U);
    EXPECT_EQ(tokens.front(), (std::pair<std::size_t, std::size_t>{token_ab.id(), run_with_b.size()}));

    // Without the 'b', the longest match fails and every rescan must fall back to the length-one token, so the accept
    // position recorded before the run must survive the walk through it.
    const std::string run_without_b(40, 'a');

    tokens.clear();

    consumed = simulator.run_all(run_without_b.cbegin(), run_without_b.cend(), collect);

    EXPECT_EQ(consumed, run_without_b.size());
    EXPECT_EQ(tokens.size(), run_without_b.size());

    for (const auto& token : tokens)
    {
        EXPECT_EQ(token, (std::pair<std::size_t, std::size_t>{token_a.id(), 1U}));
    }
}

TEST(Dfa_test, Accelerated_runs_extend_accepting_tokens)
{
    Builder builder{};

    const auto q0{builder.init_state()};
    const auto q1{builder.next_state()};

    const Token token_run{1};

    // A plus-style run token: q1 accepts and self-loops, so the accept position must advance to the run's end.
    builder.add_accept_state(q1, token_run);

    builder.add_transition(q0, Label{' '}, q1);
    builder.add_transition(q1, Label{' '}, q1);

    const Simulator simulator{builder.build()};

    for (const std::size_t length : {1U, 7U, 15U, 16U, 17U, 100U})
    {
        const std::string input(length, ' ');

        std::vector<std::size_t> lengths{};

        const auto collect{
                [&lengths](const Token&, const std::size_t matched, std::uint64_t) { lengths.push_back(matched); }};

        const auto consumed{simulator.run_all(input.cbegin(), input.cend(), collect)};

        EXPECT_EQ(consumed, length);
        ASSERT_EQ(lengths.size(), 1U);
        EXPECT_EQ(lengths.front(), length);
    }
}

TEST(Dfa_test, A_state_count_the_largest_identifier_wrapped_is_refused)
{
    // A hand-built DFA may number states sparsely; the largest possible identifier wraps the state count to zero in the
    // definition itself. What is observed here is the refusal: the count wrapped when the Dfa was built, and the
    // constructor throws rather than index anything by it.
    const Dfa dfa{std::numeric_limits<std::size_t>::max(), {}, {}};

    EXPECT_EQ(dfa.state_count(), 0U);
    EXPECT_THROW((Simulator{dfa}), std::runtime_error);
}

TEST(Dfa_test, A_span_no_count_holds_names_a_state_and_is_no_identifier_to_unroll_through)
{
    // The precondition both contracts state: unroll_start() enters the automaton through Dfa::state_count(), which is
    // an identifier no state uses only while the span of the identifiers is representable. A definition naming a state
    // at the largest std::size_t spans one past it, the count is then the wrap, and zero is a state that definition
    // names, here its accepting start, so the count is neither a count nor free. The Simulator refuses such a
    // definition as given, before unrolling it, which is why no compiled decision meets one; the test observes the
    // refusal, and that the count it refuses is the wrap.
    constexpr auto highest{std::numeric_limits<Dfa::State_t>::max()};

    const Token token{1};

    const Dfa sparse{0, {{Dfa::Key_t{0, Label{'a'}}, highest}}, {{0, token}}};

    EXPECT_EQ(sparse.state_count(), 0U);
    EXPECT_TRUE(sparse.has_accept_token(sparse.state_count()).has_value());
    EXPECT_THROW((Simulator{sparse}), std::runtime_error);

    // One below it, the span is representable and the fresh start free, but the unrolled automaton spans one past the
    // largest std::size_t and reports the wrap as its count: the precondition is the span plus one, and the Simulator
    // refuses this definition too, its count reaching the table entry's sentinel.
    const Dfa edge{0, {{Dfa::Key_t{0, Label{'a'}}, highest - 1}}, {{0, token}}};

    EXPECT_EQ(edge.state_count(), highest);

    const auto unrolled{unroll_start(edge)};

    EXPECT_EQ(unrolled.init_state(), highest);
    EXPECT_FALSE(unrolled.has_accept_token(unrolled.init_state()).has_value());
    EXPECT_EQ(unrolled.state_count(), 0U);
    EXPECT_THROW((Simulator{edge}), std::runtime_error);

    // Two below, the bound holds: the unrolled automaton spans exactly the largest std::size_t.
    const Dfa within{0, {{Dfa::Key_t{0, Label{'a'}}, highest - 2}}, {{0, token}}};

    EXPECT_EQ(unroll_start(within).state_count(), highest);
}

TEST(Dfa_test, Table_size_overflow_arithmetic_is_pinned_on_every_platform)
{
    // The constructor's product guard is unreachable on a 64-bit std::size_t, where 32-bit states times at most 256
    // classes cannot wrap; the arithmetic is pinned here against a 32-bit-sized limit instead, so the guard the 32-bit
    // platform relies on cannot rot unnoticed on the platforms that test it.
    constexpr std::size_t limit_32{std::numeric_limits<std::uint32_t>::max()};

    static_assert(table_size_overflows(16777216U, 256U, limit_32));
    static_assert(table_size_overflows(limit_32, 2U, limit_32));
    static_assert(!table_size_overflows(16777215U, 256U, limit_32));
    static_assert(!table_size_overflows(1024U, 256U, limit_32));

    // Zero classes means zero entries, never an overflow and never a division.
    static_assert(!table_size_overflows(limit_32, 0U, limit_32));

    // A product one past the platform limit overflows: the check is a division, exact at every width.
    static_assert(table_size_overflows(
            std::numeric_limits<std::size_t>::max() / 2 + 1, 2U, std::numeric_limits<std::size_t>::max()));

    // On a 64-bit limit the maximal state count with every class distinct stays far from the edge; on a 32-bit one it
    // does not, which is this guard's reason to exist, so the platform claim is width-guarded.
    static_assert(
            sizeof(std::size_t) < 8 || !table_size_overflows(limit_32, 256U, std::numeric_limits<std::size_t>::max()));
    static_assert(table_size_overflows(limit_32, 256U, limit_32));
}

TEST(Dfa_test, Lag_and_rescue_freeness_ignore_accepting_states_no_input_reaches)
{
    // {a, abc} built by hand: q0 -a-> q1 accepting, q1 -b-> q2, q2 -c-> q3 accepting; one stretch of one state after
    // the accepted a, opened by b, which starts no token: lag one, rescue-free. The islanded table adds an accepting
    // state no input reaches whose successor cycles on itself; no scan can ever stand in the island, so neither the lag
    // nor rescue-freeness may see its cycle.

    const auto build{[](const bool with_island) {
        Builder builder{};

        const auto q0{builder.init_state()};
        const auto q1{builder.next_state()};
        const auto q2{builder.next_state()};
        const auto q3{builder.next_state()};

        builder.add_transition(q0, Label{'a'}, q1);
        builder.add_transition(q1, Label{'b'}, q2);
        builder.add_transition(q2, Label{'c'}, q3);
        builder.add_accept_state(q1, Token{1});
        builder.add_accept_state(q3, Token{2});

        if (with_island)
        {
            const auto island{builder.next_state()};
            const auto loop{builder.next_state()};

            builder.add_accept_state(island, Token{3});
            builder.add_transition(island, Label{'a'}, loop);
            builder.add_transition(loop, Label{'a'}, loop);
        }

        return Simulator{builder.build()};
    }};

    const auto trimmed{build(false)};
    const auto islanded{build(true)};

    const auto [trimmed_witness, trimmed_exhaustive]{rescue(trimmed)};

    EXPECT_EQ(lag(trimmed), std::optional<std::size_t>{1});
    EXPECT_TRUE(trimmed_witness.empty());
    EXPECT_TRUE(trimmed_exhaustive);
    EXPECT_EQ(lag(islanded), lag(trimmed));

    // Both halves of the answer must survive the island: an empty witness says the set is rescue-free only from a
    // search that settled the question, so the islanded table has to report the exhaustion the trimmed one does.
    const auto [islanded_witness, islanded_exhaustive]{rescue(islanded)};

    EXPECT_EQ(islanded_witness, trimmed_witness);
    EXPECT_EQ(islanded_exhaustive, trimmed_exhaustive);
    EXPECT_TRUE(islanded_exhaustive);
}

TEST(Dfa_test, Lag_and_rescue_freeness_ignore_an_unreachable_accepting_island)
{
    // A table with an unreachable accepting island: initial state 0, accepting {1, 2}, 0 -a-> 1, 2 -a-> 3, 3 -a-> 3.
    // The token language is {a}. Accepting seeds are restricted to reachable states, so the island at 2 leaves lag() at
    // zero, and the search rescue() runs starts at the initial state and never sees the island.
    Builder builder{};

    const auto q0{builder.init_state()};
    const auto q1{builder.next_state()};
    const auto q2{builder.next_state()};
    const auto q3{builder.next_state()};

    builder.add_transition(q0, Label{'a'}, q1);
    builder.add_transition(q2, Label{'a'}, q3);
    builder.add_transition(q3, Label{'a'}, q3);
    builder.add_accept_state(q1, Token{1});
    builder.add_accept_state(q2, Token{1});

    const Simulator simulator{builder.build()};

    const auto [witness, exhaustive]{rescue(simulator)};

    EXPECT_EQ(lag(simulator), std::optional<std::size_t>{0});
    EXPECT_TRUE(witness.empty());
    EXPECT_TRUE(exhaustive);
}

TEST(Dfa_test, Window_occurrence_places_a_window_in_a_tokenizable_input_or_proves_it_in_none)
{
    // {aa} built by hand: q0 -a-> q1 -a-> q2 accepting. Its completely tokenizable inputs are the even runs of a, so
    // every window of a's occurs, the odd ones in a run one longer, and no window holding a b occurs anywhere: the
    // separating example of the certified-splitting paper, where the unrestricted certificate of b at width one is
    // vacuous and the occurring inventory is empty.
    Builder builder{};

    const auto q0{builder.init_state()};
    const auto q1{builder.next_state()};
    const auto q2{builder.next_state()};

    builder.add_transition(q0, Label{'a'}, q1);
    builder.add_transition(q1, Label{'a'}, q2);
    builder.add_accept_state(q2, Token{1});

    const Simulator simulator{builder.build()};

    const auto tokenizes{
            [&simulator](const std::string& witness) { return token_starts(simulator, witness).has_value(); }};

    const auto [odd, odd_settled]{window_occurrence(simulator, "aaa")};

    EXPECT_TRUE(odd_settled);
    EXPECT_EQ(odd, "aaaa");
    EXPECT_TRUE(tokenizes(odd));

    const auto [even, even_settled]{window_occurrence(simulator, "aa")};

    EXPECT_TRUE(even_settled);
    EXPECT_EQ(even, "aa");
    EXPECT_TRUE(tokenizes(even));

    const auto [none, none_settled]{window_occurrence(simulator, "b")};

    EXPECT_TRUE(none_settled);
    EXPECT_TRUE(none.empty());

    const auto [aab_witness, aab_exhaustive]{window_occurrence(simulator, "aab")};

    EXPECT_TRUE(aab_witness.empty());
    EXPECT_TRUE(aab_exhaustive);

    // The question is over nonempty inputs: the empty window has the shortest token, aa, as its witness here, and under
    // a token set accepting nothing, or the empty string alone, it occurs in no nonempty input, the empty input that
    // contains it being no input a cut could fall in.
    const auto [any, any_settled]{window_occurrence(simulator, "")};

    EXPECT_TRUE(any_settled);
    EXPECT_EQ(any, "aa");

    Builder nothing{};

    const auto lone{nothing.init_state()};

    nothing.add_transition(lone, Label{'a'}, lone);

    const Simulator accepts_nothing{nothing.build()};

    const auto [nothing_witness, nothing_exhaustive]{window_occurrence(accepts_nothing, "")};

    EXPECT_TRUE(nothing_witness.empty());
    EXPECT_TRUE(nothing_exhaustive);

    Builder epsilon{};

    epsilon.add_accept_state(epsilon.init_state(), Token{1});

    const Simulator accepts_epsilon{epsilon.build()};

    const auto [epsilon_witness, epsilon_exhaustive]{window_occurrence(accepts_epsilon, "")};

    EXPECT_TRUE(accepts_epsilon.nullable());
    EXPECT_TRUE(epsilon_witness.empty());
    EXPECT_TRUE(epsilon_exhaustive);
}

TEST(Dfa_test, Window_counterexample_finds_the_input_a_certificate_fails_on_or_proves_it_exact)
{
    // {aa} built by hand: q0 -a-> q1 -a-> q2 accepting. Its completely tokenizable inputs are the even runs of a, so an
    // occurrence of a window of a's is covered from its own start at an even position and from one byte before at an
    // odd one: no origin certifies a or aa, and the b no input holds is certified at every origin vacuously.
    Builder builder{};

    const auto q0{builder.init_state()};
    const auto q1{builder.next_state()};
    const auto q2{builder.next_state()};

    builder.add_transition(q0, Label{'a'}, q1);
    builder.add_transition(q1, Label{'a'}, q2);
    builder.add_accept_state(q2, Token{1});

    const Simulator simulator{builder.build()};

    // A completely tokenizable input holding an occurrence whose last byte's token begins elsewhere than the origin.
    const auto fails{[&simulator](const std::string& witness, const std::string_view window, const std::size_t origin) {
        const auto starts{token_starts(simulator, witness)};

        if (!starts)
        {
            return false;
        }

        for (auto at{witness.find(window)}; at != std::string::npos; at = witness.find(window, at + 1))
        {
            const auto covering{std::ranges::upper_bound(*starts, at + window.size() - 1)};

            if (*std::prev(covering) != at + origin)
            {
                return true;
            }
        }

        return false;
    }};

    const auto [odd, odd_settled]{window_counterexample(simulator, "a", 0)};

    EXPECT_TRUE(odd_settled);
    EXPECT_EQ(odd, "aa");
    EXPECT_TRUE(fails(odd, "a", 0));

    const auto [shifted, shifted_settled]{window_counterexample(simulator, "aa", 0)};

    EXPECT_TRUE(shifted_settled);
    EXPECT_EQ(shifted, "aaaa");
    EXPECT_TRUE(fails(shifted, "aa", 0));

    const auto [late_witness, late_exhaustive]{window_counterexample(simulator, "aa", 1)};

    EXPECT_EQ(late_witness, "aa");
    EXPECT_TRUE(late_exhaustive);
    EXPECT_TRUE(fails(late_witness, "aa", 1));

    const auto [none, none_settled]{window_counterexample(simulator, "b", 0)};

    EXPECT_TRUE(none_settled);
    EXPECT_TRUE(none.empty());

    // The empty window has no final byte to cover, and an origin outside the window names none of its bytes.
    EXPECT_THROW(std::ignore = window_counterexample(simulator, "", 0), std::invalid_argument);
    EXPECT_THROW(std::ignore = window_counterexample(simulator, "aa", 2), std::invalid_argument);
}

TEST(Dfa_test, Boundary_profile_finds_the_input_a_gap_is_crossed_or_cut_on_or_proves_it_must_or_never)
{
    // {aa} and {ab} built by hand, each a chain q0 -> q1 -> q2 with q2 accepting. Under {aa} the completely tokenizable
    // inputs are the even runs of a, so every gap of a window of a's falls at an odd position of some occurrence and
    // none is a boundary at every occurrence; under {ab} they are the runs of ab, where every a begins a token and no b
    // does.

    const auto build{[](const char second) {
        Builder builder{};

        const auto q0{builder.init_state()};
        const auto q1{builder.next_state()};
        const auto q2{builder.next_state()};

        builder.add_transition(q0, Label{'a'}, q1);
        builder.add_transition(q1, Label{second}, q2);
        builder.add_accept_state(q2, Token{1});

        return Simulator{builder.build()};
    }};

    const auto even{build('a')};

    const auto alternating{build('b')};

    // A completely tokenizable input holding an occurrence of the window with no token beginning at the offset.
    const auto misses{[](const Simulator& simulator, const std::string& witness, const std::string_view window,
                         const std::size_t offset) {
        const auto starts{token_starts(simulator, witness)};

        if (!starts)
        {
            return false;
        }

        for (auto at{witness.find(window)}; at != std::string::npos; at = witness.find(window, at + 1))
        {
            if (!std::ranges::binary_search(*starts, at + offset))
            {
                return true;
            }
        }

        return false;
    }};

    const auto [odd, odd_settled]{boundary_counterexample(even, "a", 0)};

    EXPECT_TRUE(odd_settled);
    EXPECT_EQ(odd, "aa");
    EXPECT_TRUE(misses(even, odd, "a", 0));

    const auto [shifted, shifted_settled]{boundary_counterexample(even, "aa", 0)};

    EXPECT_TRUE(shifted_settled);
    EXPECT_EQ(shifted, "aaaa");
    EXPECT_TRUE(misses(even, shifted, "aa", 0));

    const auto [even_witness, even_settled]{boundary_counterexample(even, "aa", 1)};

    EXPECT_TRUE(even_settled);
    EXPECT_EQ(even_witness, "aa");
    EXPECT_TRUE(misses(even, even_witness, "aa", 1));

    // Under {ab} the a of ba is a boundary at every occurrence and the b refuted by the shortest input holding ba.
    const auto [kept, kept_settled]{boundary_counterexample(alternating, "ba", 1)};

    EXPECT_TRUE(kept_settled);
    EXPECT_TRUE(kept.empty());

    const auto [refuted, refuted_settled]{boundary_counterexample(alternating, "ba", 0)};

    EXPECT_TRUE(refuted_settled);
    EXPECT_EQ(refuted, "abab");
    EXPECT_TRUE(misses(alternating, refuted, "ba", 0));

    // The witness is the refuting search's: a cut for must, a crossing for never.
    const auto expect_gap{[](const Gap_verdict& entry, const Gap verdict, const std::string_view witness) {
        const auto& [found, crossed, cut]{entry};

        const auto& [crossed_witness, crossed_exhaustive]{crossed};

        const auto& [cut_witness, cut_exhaustive]{cut};

        const auto must{verdict == Gap::must};

        EXPECT_EQ(found, verdict);
        EXPECT_EQ(cut_witness, must ? witness : "");
        EXPECT_EQ(crossed_witness, must ? "" : witness);
    }};

    // The profile decides every gap both ways, the gap after the window included. Under {ab} the window ab is must at 0
    // and 2 and never at 1, and ba, whose a is always followed by the b closing its token, is never at 0 and 2 and must
    // at 1.
    const auto ab_profile{boundary_profile(alternating, "ab")};

    ASSERT_EQ(ab_profile.size(), 3U);

    expect_gap(ab_profile[0], Gap::must, "ab");
    expect_gap(ab_profile[1], Gap::never, "ab");
    expect_gap(ab_profile[2], Gap::must, "ab");

    const auto reversed{boundary_profile(alternating, "ba")};

    ASSERT_EQ(reversed.size(), 3U);

    expect_gap(reversed[0], Gap::never, "abab");
    expect_gap(reversed[1], Gap::must, "abab");
    expect_gap(reversed[2], Gap::never, "abab");

    // The gap after the window adds what no offset inside it can: under {ab} the window b has no boundary before it at
    // any occurrence, and one right after it at every occurrence, the next token's start or the input's end, which ab
    // itself shows.
    const auto [after, after_settled]{boundary_counterexample(alternating, "b", 1)};

    EXPECT_TRUE(after_settled);
    EXPECT_TRUE(after.empty());

    const auto [closing, closing_settled]{crossing_counterexample(alternating, "b", 1)};

    EXPECT_TRUE(closing_settled);
    EXPECT_EQ(closing, "ab");

    const auto single{boundary_profile(alternating, "b")};

    ASSERT_EQ(single.size(), 2U);

    expect_gap(single[0], Gap::never, "ab");
    expect_gap(single[1], Gap::must, "ab");

    // A window no completely tokenizable input contains has no counterexample at any gap, either way, and the profile
    // tells it apart as absent at every gap.
    const auto [none, none_settled]{boundary_counterexample(even, "b", 0)};

    EXPECT_TRUE(none_settled);
    EXPECT_TRUE(none.empty());

    const auto missing{boundary_profile(even, "b")};

    const auto absent{std::ranges::count(missing, Gap::absent, &Gap_verdict::verdict)};

    ASSERT_EQ(missing.size(), 2U);
    EXPECT_EQ(absent, 2);

    // The empty window has no gap, and a gap past the window's end names none of its gaps; the gap right after the
    // window is one.
    EXPECT_THROW(std::ignore = boundary_counterexample(even, "", 0), std::invalid_argument);
    EXPECT_THROW(std::ignore = boundary_counterexample(even, "aa", 3), std::invalid_argument);
    EXPECT_THROW(std::ignore = crossing_counterexample(even, "", 0), std::invalid_argument);
    EXPECT_THROW(std::ignore = crossing_counterexample(even, "aa", 3), std::invalid_argument);
    EXPECT_THROW(std::ignore = boundary_profile(even, ""), std::invalid_argument);

    const auto [end_witness, end_exhaustive]{boundary_counterexample(even, "aa", 2)};

    EXPECT_TRUE(end_exhaustive);
    EXPECT_EQ(end_witness, "aaaa");
    EXPECT_TRUE(misses(even, end_witness, "aa", 2));
}

TEST(Dfa_test, Boundary_profile_gives_absence_from_the_first_cap_at_which_a_gap_or_the_occurrence_search_proves_it)
{
    // Two tables with a transition into a dead state, which step() enters as it enters any state: {a} with b leading
    // from q0 and q1 into the dead q2, where the window ab occurs nowhere, and a(aa)* with b leading from q0 into the
    // dead q2, where aab occurs nowhere. A branch that has read the window through into the dead state never closes;
    // the occurrence search holds every such branch while a gap search drops the ones keeping its claim, so a gap's
    // pair exhausts under a cap that stops the occurrence search and proves absence there. The profile is absent at
    // every gap from the first cap at which any proof exhausts and at no gap below it, and never must, never or may at
    // any cap, the window occurring nowhere; the caps are read off the searches, four around each table's threshold.

    const auto table{[](const bool looping) {
        Builder builder{};

        const auto q0{builder.init_state()};
        const auto q1{builder.next_state()};
        const auto q2{builder.next_state()};

        builder.add_transition(q0, Label{'a'}, q1);
        builder.add_transition(q0, Label{'b'}, q2);
        builder.add_transition(q1, Label{looping ? 'a' : 'b'}, looping ? q0 : q2);
        builder.add_accept_state(q1, Token{0});

        return Simulator{builder.build()};
    }};

    const auto first_cap{[]<typename Exhausts>(const Exhausts& exhausts) {
        std::size_t cap{1};

        while (!exhausts(cap))
        {
            ++cap;
        }

        return cap;
    }};

    for (const auto& [looping, window, low, high] :
         std::vector<std::tuple<bool, std::string_view, std::size_t, std::size_t>>{
                 {false, "ab", 7, 10},
                 {true, "aab", 17, 20}})
    {
        const auto simulator{table(looping)};

        EXPECT_FALSE(simulator.is_live(2)) << window;

        const auto occurrence_exhausts{[&](const std::size_t cap) {
            const auto [witness, exhaustive]{window_occurrence(simulator, window, cap)};

            return exhaustive;
        }};

        const auto occurrence{first_cap(occurrence_exhausts)};

        const auto [occurring, occurrence_settled]{window_occurrence(simulator, window, occurrence)};

        EXPECT_TRUE(occurrence_settled) << window;
        EXPECT_TRUE(occurring.empty()) << window;

        auto proof{occurrence};

        for (std::size_t gap{0}; gap <= window.size(); ++gap)
        {
            const auto gap_exhausts{[&](const std::size_t cap) {
                const auto [boundary_witness, boundary_exhaustive]{
                        boundary_counterexample(simulator, window, gap, cap)};

                if (!boundary_exhaustive)
                {
                    return false;
                }

                const auto [crossing_witness, crossing_exhaustive]{
                        crossing_counterexample(simulator, window, gap, cap)};

                return crossing_exhaustive;
            }};

            const auto gap_proof{first_cap(gap_exhausts)};

            proof = std::min(proof, gap_proof);
        }

        EXPECT_LT(proof, occurrence) << window;
        EXPECT_TRUE(low < proof && proof <= high) << window << ' ' << proof;

        for (auto cap{low}; cap <= high; ++cap)
        {
            const auto profile{boundary_profile(simulator, window, cap)};

            const auto absent{std::ranges::count(profile, Gap::absent, &Gap_verdict::verdict)};

            ASSERT_EQ(profile.size(), window.size() + 1) << window << ' ' << cap;
            EXPECT_TRUE(absent == 0 || std::cmp_equal(absent, profile.size())) << window << ' ' << cap;
            EXPECT_EQ(std::cmp_equal(absent, profile.size()), cap >= proof) << window << ' ' << cap;

            for (std::size_t gap{0}; gap < profile.size(); ++gap)
            {
                const auto& [verdict, crossed, cut]{profile[gap]};

                const auto& [crossed_witness, crossed_exhaustive]{crossed};

                const auto& [cut_witness, cut_exhaustive]{cut};

                EXPECT_TRUE(verdict == Gap::absent || verdict == Gap::undetermined)
                        << window << ' ' << cap << ' ' << gap;
                EXPECT_TRUE(crossed_witness.empty() && cut_witness.empty()) << window << ' ' << cap << ' ' << gap;
                EXPECT_EQ(crossed_exhaustive && cut_exhaustive, verdict == Gap::absent)
                        << window << ' ' << cap << ' ' << gap;
            }
        }
    }
}

TEST(Dfa_test, Boundary_profile_over_random_tables_is_absent_everywhere_or_nowhere_and_decides_only_occurring_windows)
{
    // Tables drawn at random: three to five states, the initial one among them, each byte of {a, b} leading from each
    // to a random one of them, to a dead sink or nowhere, so that some of them may be reached by no byte, one or more
    // of them but the initial accepting, and an island no transition reaches beside them. Over every window over {a, b}
    // of length one to three and four caps drawn from 1 to 32, the profile is absent at every gap or at none, and a gap
    // is must, never or may only where its witness shows the window occurring, which window_occurrence() confirms under
    // a cap no search here reaches. Under that cap every search exhausts and the profile agrees with a brute-force
    // maximal-munch oracle over every input to length eight, which sees every witness that short: a side the oracle saw
    // is refuted by a witness as short as the oracle's, a witness inside the bound is a side the oracle saw, and where
    // the window occurs in no input or in one inside the bound, absent is exactly where the oracle saw no occurrence.
    std::mt19937 sequence{0x5EEDU};

    const auto windows{words("ab", 3)};

    const auto inputs{words("ab", oracle_bound)};

    std::map<Gap, std::size_t> tally{};

    std::size_t stopped{0};

    const auto check_decided{[&](const Simulator& simulator, const std::string_view window, const std::size_t gap,
                                 const Gap_verdict& decided, const bool occurs_inside, const Shortest_t& shortest,
                                 const std::string& label) {
        const auto& [verdict, crossed, cut]{decided};

        const auto& [crossed_witness, crossed_exhaustive]{crossed};

        const auto& [cut_witness, cut_exhaustive]{cut};

        const auto length{[&](const bool was_cut) {
            const auto found{shortest.find({window, gap, was_cut})};

            if (found == shortest.end())
            {
                return std::size_t{0};
            }

            const auto& [key, found_length]{*found};

            return found_length;
        }};

        const auto crossing{length(false)};

        const auto cutting{length(true)};

        ++tally[verdict];

        ASSERT_TRUE(crossed_exhaustive && cut_exhaustive) << label;
        EXPECT_EQ(verdict == Gap::must, crossed_witness.empty() && !cut_witness.empty()) << label;
        EXPECT_EQ(verdict == Gap::never, !crossed_witness.empty() && cut_witness.empty()) << label;
        EXPECT_EQ(verdict == Gap::absent, crossed_witness.empty() && cut_witness.empty()) << label;

        if (verdict == Gap::absent || occurs_inside)
        {
            EXPECT_EQ(verdict == Gap::absent, crossing == 0 && cutting == 0) << label;
        }

        if (crossing > 0 || crossed_witness.size() <= oracle_bound)
        {
            EXPECT_EQ(crossed_witness.size(), crossing) << label;
        }

        if (cutting > 0 || cut_witness.size() <= oracle_bound)
        {
            EXPECT_EQ(cut_witness.size(), cutting) << label;
        }

        if (!crossed_witness.empty())
        {
            EXPECT_TRUE(shows(simulator, crossed_witness, window, gap, false)) << label;
        }

        if (!cut_witness.empty())
        {
            EXPECT_TRUE(shows(simulator, cut_witness, window, gap, true)) << label;
        }
    }};

    const auto check_capped{[&](const std::vector<Gap_verdict>& profile, const std::vector<Gap_verdict>& decided,
                                const bool occurs, const std::string& label) {
        const auto absent{std::ranges::count(profile, Gap::absent, &Gap_verdict::verdict)};

        ASSERT_EQ(profile.size(), decided.size()) << label;
        EXPECT_TRUE(absent == 0 || std::cmp_equal(absent, profile.size())) << label;

        for (std::size_t gap{0}; gap < profile.size(); ++gap)
        {
            const auto& [verdict, crossed, cut]{profile[gap]};

            const auto& [crossed_witness, crossed_exhaustive]{crossed};

            const auto& [cut_witness, cut_exhaustive]{cut};

            if (verdict == Gap::undetermined)
            {
                ++stopped;

                continue;
            }

            const auto& [decided_verdict, decided_crossed, decided_cut]{decided[gap]};

            const auto& [decided_crossed_witness, decided_crossed_exhaustive]{decided_crossed};

            const auto& [decided_cut_witness, decided_cut_exhaustive]{decided_cut};

            EXPECT_EQ(verdict, decided_verdict) << label << ' ' << gap;
            EXPECT_EQ(crossed_witness, decided_crossed_witness) << label << ' ' << gap;
            EXPECT_EQ(cut_witness, decided_cut_witness) << label << ' ' << gap;
            EXPECT_EQ(verdict == Gap::absent, !occurs) << label << ' ' << gap;
            EXPECT_EQ(verdict == Gap::absent, crossed_witness.empty() && cut_witness.empty()) << label << ' ' << gap;
        }
    }};

    constexpr std::size_t tables{60};

    for (std::size_t table{0}; table < tables; ++table)
    {
        const auto simulator{random_table(sequence)};

        const auto shortest{oracle(simulator, inputs, windows)};

        for (const auto& window : windows)
        {
            const auto name{std::format("{} {}", table, window)};

            constexpr std::size_t unreached_cap{1U << 16U};

            const auto [witness, exhaustive]{window_occurrence(simulator, window, unreached_cap)};

            ASSERT_TRUE(exhaustive) << name;

            const auto decided{boundary_profile(simulator, window, unreached_cap)};

            ASSERT_EQ(decided.size(), window.size() + 1) << name;

            const auto occurs_inside{!witness.empty() && witness.size() <= oracle_bound};

            for (std::size_t gap{0}; gap < decided.size(); ++gap)
            {
                const auto label{std::format("{} {}", name, gap)};

                check_decided(simulator, window, gap, decided[gap], occurs_inside, shortest, label);
            }

            constexpr std::size_t caps_per_window{4};

            constexpr std::size_t largest_small_cap{32};

            for (std::size_t round{0}; round < caps_per_window; ++round)
            {
                const auto cap{draw(sequence, largest_small_cap) + 1};

                const auto capped{boundary_profile(simulator, window, cap)};

                const auto label{std::format("{} cap {}", name, cap)};

                check_capped(capped, decided, !witness.empty(), label);
            }
        }
    }

    // Every verdict reached under the large cap, and some search stopped by a small one.
    for (const auto verdict : {Gap::must, Gap::never, Gap::may, Gap::absent})
    {
        EXPECT_GT(tally[verdict], 0U) << std::to_underlying(verdict);
    }

    EXPECT_GT(stopped, 0U);
}

TEST(Dfa_test, Segmentation_difference_separates_two_token_sets_by_domain_or_by_boundary_or_proves_them_one)
{
    // Three token sets over one letter built by hand: {a} is q0 -a-> q1 accepting; {aa} is q0 -a-> q1 -a-> q2
    // accepting; {aa, a} is the same chain with q1 accepting too. {a} and {aa, a} tokenize every run of a's and cut the
    // even ones apart, {aa} tokenizes the even runs alone: the first pair separates on the boundary half, the other two
    // on the domain half, and each set is one segmentation function with itself.

    const auto build{[](const bool pair, const bool single) {
        Builder builder{};

        const auto q0{builder.init_state()};
        const auto q1{builder.next_state()};

        builder.add_transition(q0, Label{'a'}, q1);

        if (single)
        {
            builder.add_accept_state(q1, Token{1});
        }

        if (pair)
        {
            const auto q2{builder.next_state()};

            builder.add_transition(q1, Label{'a'}, q2);
            builder.add_accept_state(q2, Token{2});
        }

        return Simulator{builder.build()};
    }};

    const auto single{build(false, true)};
    const auto pair{build(true, false)};
    const auto both{build(true, true)};

    const auto one_function_with_itself{[](const Simulator& simulator) {
        const auto [witness, half, exhaustive]{segmentation_difference(simulator, simulator)};

        EXPECT_TRUE(exhaustive);
        EXPECT_TRUE(witness.empty());
        EXPECT_FALSE(half.has_value());
    }};

    one_function_with_itself(single);
    one_function_with_itself(pair);
    one_function_with_itself(both);

    // The contract's example: the shortest marked run only one side accepts is a with no boundary, which {a} accepts
    // and {aa} does not, where the boundary route's witness is aa, one token against two.
    const auto [domain, domain_half, domain_settled]{segmentation_difference(single, pair)};

    EXPECT_TRUE(domain_settled);
    EXPECT_EQ(domain, "a");
    EXPECT_EQ(domain_half, Separation_half::domain);

    const auto [cut_apart, cut_apart_settled]{boundary_difference(single, pair)};

    const auto [reversed, reversed_half, reversed_settled]{segmentation_difference(pair, single)};

    EXPECT_TRUE(cut_apart_settled);
    EXPECT_EQ(cut_apart, "aa");
    EXPECT_TRUE(reversed_settled);
    EXPECT_EQ(reversed, "a");
    EXPECT_EQ(reversed_half, Separation_half::domain);

    // A boundary witness is a boundary_difference() witness: both sides tokenize aa and cut it apart.
    const auto [boundary, boundary_half, boundary_settled]{segmentation_difference(single, both)};

    EXPECT_TRUE(boundary_settled);
    EXPECT_EQ(boundary, "aa");
    EXPECT_EQ(boundary_half, Separation_half::boundary);

    const auto [both_cut, both_cut_settled]{boundary_difference(single, both)};

    EXPECT_TRUE(both_cut_settled);
    EXPECT_EQ(both_cut, "aa");

    const auto [pair_both, pair_both_half, pair_both_settled]{segmentation_difference(pair, both)};

    EXPECT_TRUE(pair_both_settled);
    EXPECT_EQ(pair_both, "a");
    EXPECT_EQ(pair_both_half, Separation_half::domain);

    // Zero holds nothing, not even the state the search starts in, and settles nothing.
    const auto [capped, capped_half, capped_settled]{segmentation_difference(single, pair, 0)};

    EXPECT_FALSE(capped_settled);
    EXPECT_TRUE(capped.empty());
    EXPECT_FALSE(capped_half.has_value());
}

TEST(Dfa_test,
     Domain_difference_finds_an_input_one_token_set_tokenizes_and_the_other_does_not_or_proves_the_domains_one)
{
    // Finite token sets over {a, b} and one nullable set: {a} and {aa} differ at a, which only {a} tokenizes, {a} and
    // {a, b} at b, which only {a, b} does, and {a} and {a, aa} not at all, every run of a tokenizing under both, though
    // the two cut aa apart. The nullable a* is decided through its positive-width equivalent a+, whose domain is {a}'s.
    const auto single{short_words(0b1U)};
    const auto letters{short_words(0b11U)};
    const auto pair{short_words(0b100U)};
    const auto both{short_words(0b101U)};

    Builder star{};

    const auto q0{star.init_state()};

    star.add_accept_state(q0, Token{1});
    star.add_transition(q0, Label{'a'}, q0);

    const Simulator nullable{star.build()};

    const auto expect{[](const Exclusion& decided, const std::string_view witness,
                         const std::optional<Tokenizing_side> side, const std::string_view label) {
        const auto& [found, found_side, exhaustive]{decided};

        EXPECT_TRUE(exhaustive) << label;
        EXPECT_EQ(found, witness) << label;
        EXPECT_EQ(found_side, side) << label;
    }};

    expect(domain_difference(single, pair), "a", Tokenizing_side::first, "{a} against {aa}");
    expect(domain_difference(pair, single), "a", Tokenizing_side::second, "{aa} against {a}");
    expect(domain_difference(single, letters), "b", Tokenizing_side::second, "{a} against {a, b}");
    expect(domain_difference(single, both), "", std::nullopt, "{a} against {a, aa}");
    expect(domain_difference(both, both), "", std::nullopt, "{a, aa} against itself");
    expect(domain_difference(nullable, single), "", std::nullopt, "a* against {a}");
    expect(domain_difference(nullable, pair), "a", Tokenizing_side::first, "a* against {aa}");

    const auto [cut_apart, cut_apart_settled]{boundary_difference(single, both)};

    EXPECT_TRUE(cut_apart_settled);
    EXPECT_EQ(cut_apart, "aa");

    // Zero holds nothing, not even the state the search starts in, and settles nothing.
    const auto [none, no_side, settled]{domain_difference(single, pair, 0)};

    EXPECT_FALSE(settled);
    EXPECT_TRUE(none.empty());
    EXPECT_FALSE(no_side.has_value());

    // Under a cap of one the first search finds a on the start's first byte, while the second must admit a key past it:
    // the witness is withheld, the question left open.
    const auto [withheld, withheld_side, withheld_settled]{domain_difference(single, pair, 1)};

    EXPECT_FALSE(withheld_settled);
    EXPECT_TRUE(withheld.empty());
    EXPECT_FALSE(withheld_side.has_value());

    // Under a cap of one both searches find their witness on the start's first byte, 0x80, which only {0x80} tokenizes,
    // and 0xFF, which only {0xFF} does, so the question settles, the first set's witness winning the tie.
    const Simulator low{literal_tokens({{"\x80", 1}})};
    const Simulator high{literal_tokens({{"\xFF", 1}})};

    expect(domain_difference(low, high, 1), "\x80", Tokenizing_side::first, "{0x80} against {0xFF} under a cap of one");
}

TEST(Dfa_test, Domain_difference_returns_the_shortest_input_one_token_set_tokenizes_as_enumerating_inputs_finds_it)
{
    // The decision against an oracle that enumerates every input to a bound and scans each by maximal munch under both
    // token sets: over every ordered pair of the 64 finite token sets of words among a, b, aa, ab, ba and bb, over
    // pairs of random tables, and over the certified-splitting paper's two reductions from intersection non-emptiness
    // at m of one to four automata of one to four states, the second token set extending the first. Wherever the oracle
    // sees a witness inside its bound the decision returns one as short, on the side the oracle's shortest falls on,
    // the first set's when both sides have one that short; where it sees none the decision's witness is empty or longer
    // than the bound. Every witness replays, the side tokenizing it completely and the other's scan failing on it,
    // segmentation_difference()'s witness is as long as the shorter of this one and boundary_difference()'s, and on the
    // domain reduction a witness exists exactly when the automata share a word y, as long as x^m y $ for a shortest
    // one, and only the extension tokenizes it.
    std::mt19937 sequence{0xD0A1U};

    std::map<std::optional<Tokenizing_side>, std::size_t> tally{};

    std::size_t stopped{0};

    std::size_t inside{0};

    std::array<std::size_t, 2> shared{};

    const auto check{[&](const Simulator& simulator, const Simulator& other, const std::vector<std::string>& inputs,
                         const std::size_t bound, const std::string& label) {
        const auto decided{domain_difference(simulator, other)};

        const auto& [witness, side, exhaustive]{decided};

        ++tally[side];

        EXPECT_TRUE(exhaustive) << label;
        EXPECT_EQ(witness.empty(), !side.has_value()) << label;

        const auto [first_length, second_length]{shortest_exclusions(simulator, other, inputs)};

        if (first_length > 0 || second_length > 0)
        {
            ++inside;

            const auto first_wins{first_length > 0 && (second_length == 0 || first_length <= second_length)};

            const auto expected_side{first_wins ? Tokenizing_side::first : Tokenizing_side::second};

            EXPECT_EQ(side, expected_side) << label;
            EXPECT_EQ(witness.size(), first_wins ? first_length : second_length) << label;
        }
        else
        {
            EXPECT_TRUE(witness.empty() || witness.size() > bound) << label;
        }

        if (!witness.empty())
        {
            const auto mine{token_starts(simulator, witness).has_value()};

            const auto theirs{token_starts(other, witness).has_value()};

            EXPECT_EQ(mine, side == Tokenizing_side::first) << label;
            EXPECT_EQ(theirs, side == Tokenizing_side::second) << label;
        }

        const auto [separating, half, separated]{segmentation_difference(simulator, other)};

        const auto [cut_apart, cut_apart_settled]{boundary_difference(simulator, other)};

        EXPECT_TRUE(separated && cut_apart_settled) << label;
        EXPECT_EQ(separating.empty(), witness.empty() && cut_apart.empty()) << label;

        // The shortest marked run exactly one side accepts is as long as the shorter witness of the two halves.
        std::vector<std::size_t> lengths{};

        for (const auto found : {std::string_view{witness}, std::string_view{cut_apart}})
        {
            if (!found.empty())
            {
                lengths.push_back(found.size());
            }
        }

        if (!separating.empty() && !lengths.empty())
        {
            EXPECT_EQ(separating.size(), std::ranges::min(lengths)) << label;
        }

        if (half == Separation_half::domain)
        {
            EXPECT_EQ(witness.size(), separating.size()) << label;
        }

        return decided;
    }};

    // A search a small cap stops settles nothing, and one it does not stop answers as the uncapped search does.
    const auto check_capped{[&](const Simulator& simulator, const Simulator& other, const Exclusion& decided,
                                const std::string& label) {
        constexpr std::size_t largest_small_cap{32};

        const auto cap{draw(sequence, largest_small_cap) + 1};

        const auto [witness, side, exhaustive]{domain_difference(simulator, other, cap)};

        if (!exhaustive)
        {
            ++stopped;

            EXPECT_TRUE(witness.empty()) << label << " cap " << cap;
            EXPECT_FALSE(side.has_value()) << label << " cap " << cap;

            return;
        }

        EXPECT_EQ(witness, decided.witness) << label << " cap " << cap;
        EXPECT_EQ(side, decided.side) << label << " cap " << cap;
    }};

    const auto ab_inputs{words("ab", oracle_bound)};

    constexpr std::size_t short_word_sets{64};

    for (std::size_t mine{0}; mine < short_word_sets; ++mine)
    {
        const auto simulator{short_words(mine)};

        for (std::size_t theirs{0}; theirs < short_word_sets; ++theirs)
        {
            std::ignore = check(
                    simulator, short_words(theirs), ab_inputs, oracle_bound, std::format("words {} {}", mine, theirs));
        }
    }

    constexpr std::size_t random_pairs{1000};

    for (std::size_t pair{0}; pair < random_pairs; ++pair)
    {
        const auto simulator{random_table(sequence)};

        const auto other{random_table(sequence)};

        const auto label{std::format("tables {}", pair)};

        const auto decided{check(simulator, other, ab_inputs, oracle_bound, label)};

        check_capped(simulator, other, decided, label);
    }

    constexpr std::size_t reduction_bound{6};

    const auto domain_inputs{words("01x$", reduction_bound)};

    const auto boundary_inputs{words("01x!$", reduction_bound - 1)};

    constexpr std::size_t instances{400};

    for (std::size_t instance{0}; instance < instances; ++instance)
    {
        std::vector<Binary_automaton> automata(draw(sequence, 4) + 1);

        for (auto& automaton : automata)
        {
            automaton = random_binary_automaton(sequence);
        }

        const auto common{shortest_common_word(automata)};

        ++shared[common ? 1 : 0];

        const auto label{std::format("reduction {}", instance)};

        const auto domain_first{reduction_side(automata, false, false)};

        const auto domain_extension{reduction_side(automata, false, true)};

        const auto [witness, side, exhaustive]{
                check(domain_first, domain_extension, domain_inputs, reduction_bound, label + " domain")};

        EXPECT_EQ(!witness.empty(), common.has_value()) << label;

        if (common)
        {
            EXPECT_EQ(witness.size(), automata.size() + common->size() + 1) << label;
            EXPECT_EQ(side, Tokenizing_side::second) << label;
        }

        const auto boundary_first{reduction_side(automata, true, false)};

        const auto boundary_extension{reduction_side(automata, true, true)};

        std::ignore =
                check(boundary_first, boundary_extension, boundary_inputs, reduction_bound - 1, label + " boundary");
    }

    // Both sides and none reached, the oracle's bound reached by some witness, reductions over automata sharing a word
    // and over automata sharing none, and some search stopped by a small cap.
    for (const auto side :
         {std::optional{Tokenizing_side::first}, std::optional{Tokenizing_side::second},
          std::optional<Tokenizing_side>{}})
    {
        EXPECT_GT(tally[side], 0U);
    }

    EXPECT_GT(inside, 0U);
    EXPECT_GT(shared[0], 0U);
    EXPECT_GT(shared[1], 0U);
    EXPECT_GT(stopped, 0U);
}

TEST(Dfa_test, Modulo_counterexample_decides_the_split_points_papers_examples_and_names_the_cut_and_how_it_fails)
{
    // The split-points paper's examples. Over the discarded a, b, c and abc and the kept k and kk, b is safe, though
    // the relaxed certificate refuses it: after a the scan reaches on b the prefix of abc, where the initial state
    // reaches the token b. Over ab discarded alone the cut before b leaves two chunks neither of which scans; over a
    // and ab, the chunk a scans and b does not; over a and aa, both scan and the kept streams differ.
    const std::vector<std::size_t> discarded{discarded_kind};

    const std::vector<std::size_t> none{};

    const auto expect{[](const Unsafe_cut& decided, const std::string_view witness, const std::size_t cut,
                         const std::optional<Cut_failure> failure, const std::string_view label) {
        const auto& [found, found_cut, found_failure, exhaustive]{decided};

        EXPECT_TRUE(exhaustive) << label;
        EXPECT_EQ(found, witness) << label;
        EXPECT_EQ(found_cut, cut) << label;
        EXPECT_EQ(found_failure, failure) << label;
    }};

    const auto rejoining{literal_tokens(
            {{"a", discarded_kind},
             {"b", discarded_kind},
             {"c", discarded_kind},
             {"abc", discarded_kind},
             {"k", 1},
             {"kk", 1}})};

    const Simulator safe_beyond{rejoining, discarded};

    expect(modulo_counterexample(safe_beyond, 'b', discarded), "", 0, std::nullopt, "b over a, b, c, abc, k, kk");
    EXPECT_FALSE(safe_beyond.is_split_point_ignoring('b'));

    const auto [kk, kk_cut, kk_failure, kk_settled]{modulo_counterexample(safe_beyond, 'k', discarded)};

    EXPECT_EQ(kk_failure, Cut_failure::streams_differ);
    EXPECT_EQ(first_unsafe_cut(safe_beyond, discarded, 'k', kk), std::pair(kk_cut, Cut_failure::streams_differ));

    const Simulator joined{literal_tokens({{"ab", discarded_kind}}), discarded};

    expect(modulo_counterexample(joined, 'b', discarded), "ab", 1, Cut_failure::left_incomplete, "b over ab");

    const Simulator prefixed{literal_tokens({{"a", 1}, {"ab", 1}})};

    expect(modulo_counterexample(prefixed, 'b', none), "ab", 1, Cut_failure::right_incomplete, "b over a and ab");

    // On a tie the left chunk's witness is taken: over b, c, abb and cbx the cut before the b at offset one fails in
    // abb, whose chunk a does not scan, and in cbx, whose chunk bx does not, both three bytes long.
    const Simulator tied{literal_tokens({{"b", 1}, {"c", 1}, {"abb", 1}, {"cbx", 1}})};

    expect(modulo_counterexample(tied, 'b', none), "abb", 1, Cut_failure::left_incomplete, "b over b, c, abb, cbx");

    const Simulator doubled{literal_tokens({{"a", 1}, {"aa", 1}})};

    const auto [pair, pair_cut, pair_failure, pair_settled]{modulo_counterexample(doubled, 'a', none)};

    EXPECT_TRUE(pair_settled);
    EXPECT_EQ(pair_failure, Cut_failure::streams_differ);
    EXPECT_EQ(first_unsafe_cut(doubled, none, 'a', pair), std::pair(pair_cut, Cut_failure::streams_differ));

    // Over the discarded x, xb, b and z and the kept by and yz of two kinds, xbyz scans whole as xb and yz and in its
    // chunks as x, by and z: the kept streams agree in length and differ only in kind.
    const Simulator kinds{literal_tokens(
            {{"x", discarded_kind},
             {"xb", discarded_kind},
             {"b", discarded_kind},
             {"by", 3},
             {"yz", 1},
             {"z", discarded_kind}})};

    expect(modulo_counterexample(kinds, 'b', discarded), "xbyz", 1, Cut_failure::streams_differ, "b over by and yz");

    // Runs of a kept and runs of space and newline discarded: newline is safe once the runs are discarded, as the
    // relaxed certificate already says, and not while they are kept, two newlines making one token; z occurs in no
    // input and is safe vacuously.
    Builder runs{};

    const auto q0{runs.init_state()};
    const auto letters{runs.next_state()};
    const auto blank{runs.next_state()};

    runs.add_accept_state(letters, Token{1});
    runs.add_accept_state(blank, Token{discarded_kind});
    runs.add_transition(q0, Label{'a'}, letters);
    runs.add_transition(letters, Label{'a'}, letters);

    for (const auto space : std::string_view{" \n"})
    {
        runs.add_transition(q0, Label{space}, blank);
        runs.add_transition(blank, Label{space}, blank);
    }

    const Simulator lines{runs.build(), discarded};

    EXPECT_TRUE(lines.is_split_point_ignoring('\n'));
    expect(modulo_counterexample(lines, '\n', discarded), "", 0, std::nullopt, "newline, runs discarded");
    expect(modulo_counterexample(lines, 'z', discarded), "", 0, std::nullopt, "z, in no input");

    const auto [kept_runs, kept_runs_cut, kept_runs_failure, kept_runs_settled]{
            modulo_counterexample(lines, '\n', none)};

    EXPECT_TRUE(kept_runs_settled);
    EXPECT_EQ(kept_runs_failure, Cut_failure::streams_differ);
    EXPECT_EQ(first_unsafe_cut(lines, none, '\n', kept_runs), std::pair(kept_runs_cut, Cut_failure::streams_differ));

    // The nullable a* is decided through its positive-width equivalent a+: aa is one token and its chunks two, so a is
    // unsafe kept and safe discarded.
    Builder star{};

    const auto start{star.init_state()};

    star.add_accept_state(start, Token{1});
    star.add_transition(start, Label{'a'}, start);

    const Simulator nullable{star.build()};

    const auto [nullable_kept, nullable_kept_cut, nullable_kept_failure, nullable_kept_settled]{
            modulo_counterexample(nullable, 'a', none)};

    EXPECT_EQ(nullable_kept_failure, Cut_failure::streams_differ);
    expect(modulo_counterexample(nullable, 'a', std::vector<std::size_t>{1}), "", 0, std::nullopt, "a* discarded");

    // The empty token set holds no input past its first byte, so every byte is safe vacuously.
    const Simulator empty{literal_tokens({})};

    expect(modulo_counterexample(empty, 'a', none), "", 0, std::nullopt, "the empty token set");

    // Zero holds nothing, not even the state a search starts in, and settles nothing.
    const auto [capped, capped_cut, capped_failure, capped_settled]{modulo_counterexample(joined, 'b', discarded, 0)};

    EXPECT_FALSE(capped_settled);
    EXPECT_TRUE(capped.empty());
    EXPECT_EQ(capped_cut, 0U);
    EXPECT_FALSE(capped_failure.has_value());
}

TEST(Dfa_test, Modulo_counterexample_finds_the_shortest_chunk_that_does_not_scan_as_enumerating_inputs_finds_it)
{
    // The decision against an oracle that enumerates every input to a bound, scans it and both chunks of every cut
    // before the symbol by maximal munch, and compares the kept tokens: over the 729 token sets of words among a, b,
    // aa, ab, ba and bb, each absent, kept as kind 1 or discarded as kind 2, over random tables of kinds 1 to 3, and
    // over the split-points paper's family whose complete scans need exponentially many states, the random tables and
    // the family asked with kind 2 discarded and with nothing discarded. Wherever the oracle sees a chunk that does not
    // scan the decision returns a witness as short; wherever it sees an unsafe cut the decision returns one; where it
    // sees none the witness is empty or longer than the bound. Every witness replays, its cut the first unsafe one and
    // its failure the oracle's there, and a byte either certificate admits is safe, by their soundness theorems.
    std::mt19937 sequence{0xC07U};

    std::map<std::optional<Cut_failure>, std::size_t> tally{};

    std::size_t stopped{0};

    const std::vector<std::size_t> discarded{discarded_kind};

    const std::vector<std::size_t> none{};

    const auto check{[&](const Simulator& simulator, const std::vector<std::size_t>& ignored, const char symbol,
                         const std::vector<std::string>& inputs, const std::size_t bound, const std::string& label) {
        const auto decided{modulo_counterexample(simulator, symbol, ignored)};

        const auto& [witness, cut, failure, exhaustive]{decided};

        ++tally[failure];

        EXPECT_TRUE(exhaustive) << label;
        EXPECT_EQ(witness.empty(), !failure.has_value()) << label;

        const auto [left, right, unsafe]{cut_census(simulator, ignored, symbol, inputs)};

        // A chunk that does not scan is found first, the shorter of the two chunks' shortest witnesses.
        std::vector<std::size_t> lengths{};

        for (const auto length : {left, right})
        {
            if (length > 0)
            {
                lengths.push_back(length);
            }
        }

        if (!lengths.empty())
        {
            EXPECT_EQ(witness.size(), std::ranges::min(lengths)) << label;
        }

        if (unsafe > 0)
        {
            EXPECT_FALSE(witness.empty()) << label;
        }
        else
        {
            EXPECT_TRUE(witness.empty() || witness.size() > bound) << label;
        }

        if (!witness.empty())
        {
            EXPECT_EQ(first_unsafe_cut(simulator, ignored, symbol, witness), std::pair(cut, *failure)) << label;
        }

        // Every table here is compiled with kind 2 discarded, the set the relaxed certificate speaks about.
        const auto relaxed{ignored == discarded && simulator.is_split_point_ignoring(symbol)};

        if (simulator.is_split_point(symbol) || relaxed)
        {
            EXPECT_TRUE(witness.empty()) << label;
        }

        return decided;
    }};

    // A search a small cap stops settles nothing, and one it does not stop answers as the uncapped search does.
    const auto check_capped{[&](const Simulator& simulator, const std::vector<std::size_t>& ignored, const char symbol,
                                const Unsafe_cut& decided, const std::string& label) {
        constexpr std::size_t largest_small_cap{32};

        const auto cap{draw(sequence, largest_small_cap) + 1};

        const auto [witness, cut, failure, exhaustive]{modulo_counterexample(simulator, symbol, ignored, cap)};

        if (!exhaustive)
        {
            ++stopped;

            EXPECT_TRUE(witness.empty()) << label << " cap " << cap;
            EXPECT_FALSE(failure.has_value()) << label << " cap " << cap;

            return;
        }

        EXPECT_EQ(witness, decided.witness) << label << " cap " << cap;
        EXPECT_EQ(cut, decided.cut) << label << " cap " << cap;
        EXPECT_EQ(failure, decided.failure) << label << " cap " << cap;
    }};

    constexpr std::size_t word_bound{6};

    const auto ab_inputs{words("ab", word_bound)};

    constexpr std::size_t kinded_sets{729};

    for (std::size_t choice{0}; choice < kinded_sets; ++choice)
    {
        const Simulator simulator{kinded_words(choice), discarded};

        for (const auto symbol : std::string_view{"ab"})
        {
            std::ignore = check(simulator, discarded, symbol, ab_inputs, word_bound, std::format("words {}", choice));
        }
    }

    const auto table_inputs{words("ab", oracle_bound)};

    constexpr std::size_t tables{300};

    for (std::size_t table{0}; table < tables; ++table)
    {
        const Simulator simulator{random_kinded_table(sequence), discarded};

        for (const auto& ignored : {discarded, none})
        {
            for (const auto symbol : std::string_view{"ab"})
            {
                const auto label{std::format("table {} {} discarded {}", table, symbol, ignored.size())};

                const auto decided{check(simulator, ignored, symbol, table_inputs, oracle_bound, label)};

                check_capped(simulator, ignored, symbol, decided, label);
            }
        }
    }

    constexpr std::size_t family_bound{8};

    const auto family_inputs{words("ab!", family_bound)};

    for (std::size_t k{1}; k <= 3; ++k)
    {
        const Simulator simulator{exponential_family(k), discarded};

        for (const auto& ignored : {discarded, none})
        {
            for (const auto symbol : std::string_view{"ab!"})
            {
                const auto label{std::format("family {} {} discarded {}", k, symbol, ignored.size())};

                std::ignore = check(simulator, ignored, symbol, family_inputs, family_bound, label);
            }
        }
    }

    // Every outcome reached, and some search stopped by a small cap.
    for (const auto failure :
         {std::optional{Cut_failure::left_incomplete}, std::optional{Cut_failure::right_incomplete},
          std::optional{Cut_failure::streams_differ}, std::optional<Cut_failure>{}})
    {
        EXPECT_GT(tally[failure], 0U);
    }

    EXPECT_GT(stopped, 0U);
}

TEST(Dfa_test, Modulo_counterexample_finds_a_cut_exactly_where_the_automata_of_the_hardness_reduction_share_a_word)
{
    // The reduction from intersection non-emptiness of binary DFAs at k of one to three automata of one to four states,
    // over six symbols and over their coding by three, with the kept $ and without it: # is safe modulo the discarded
    // kind exactly when no word lies in every automaton, and otherwise the kept streams differ, or without the kept $
    // the chunk from the cut does not scan. The proof's own witness [ # x^k y $ for a shortest common word y shows it.
    // On the first instances the decision is held against the oracle enumerating every input to a bound, which every
    // input of both codings is in the domain of.
    std::mt19937 sequence{0x5AFEU};

    std::array<std::size_t, 2> shared{};

    const std::vector<std::size_t> discarded{discarded_kind};

    constexpr std::size_t six_bound{6};

    constexpr std::size_t three_bound{9};

    const auto six_inputs{words("01x$[#", six_bound)};

    const auto three_inputs{words("01#", three_bound)};

    // The six symbols and their codes over three.
    constexpr std::string_view symbols{"#$01x["};

    constexpr std::array<std::string_view, 6> codes{"#", "1", "000", "001", "010", "011"};

    const auto coded{[&](const std::string_view input) {
        std::string out{};

        for (const auto symbol : input)
        {
            out += codes[symbols.find(symbol)];
        }

        return out;
    }};

    // The decision on one coding, and on the first instances the oracle, every input in the domain when $ is kept.
    const auto check{[&](const Simulator& simulator, const bool kept, const bool common, const std::string& canonical,
                         const std::vector<std::string>& inputs, const std::size_t bound, const bool enumerate,
                         const std::string& label) {
        const auto [witness, cut, failure, exhaustive]{modulo_counterexample(simulator, '#', discarded)};

        EXPECT_TRUE(exhaustive) << label;
        EXPECT_EQ(witness.empty(), !common) << label;

        if (common)
        {
            const auto expected{kept ? Cut_failure::streams_differ : Cut_failure::right_incomplete};

            EXPECT_EQ(failure, expected) << label;
            EXPECT_EQ(first_unsafe_cut(simulator, discarded, '#', witness), std::pair(cut, expected)) << label;
            EXPECT_EQ(first_unsafe_cut(simulator, discarded, '#', canonical), std::pair(canonical.find('#'), expected))
                    << label;
        }

        if (!enumerate)
        {
            return;
        }

        const auto in_domain{[&](const std::string& input) { return token_starts(simulator, input).has_value(); }};

        if (kept)
        {
            EXPECT_TRUE(std::ranges::all_of(inputs, in_domain)) << label;
        }

        const auto [left, right, unsafe]{cut_census(simulator, discarded, '#', inputs)};

        EXPECT_EQ(left, 0U) << label;
        EXPECT_TRUE(unsafe == 0 || !witness.empty()) << label;
        EXPECT_TRUE(witness.empty() || witness.size() > bound || unsafe > 0) << label;

        if (right > 0)
        {
            EXPECT_EQ(witness.size(), right) << label;
        }
    }};

    constexpr std::size_t instances{24};

    constexpr std::size_t enumerated{6};

    for (std::size_t instance{0}; instance < instances; ++instance)
    {
        std::vector<Binary_automaton> automata(draw(sequence, 3) + 1);

        for (auto& automaton : automata)
        {
            automaton = random_binary_automaton(sequence);
        }

        const auto common{shortest_common_word(automata)};

        ++shared[common ? 1 : 0];

        const auto links{std::string(automata.size(), 'x')};

        const auto canonical{std::format("[#{}{}$", links, common.value_or(""))};

        const auto enumerate{instance < enumerated};

        for (const auto kept : {true, false})
        {
            const auto label{std::format("reduction {} kept {}", instance, kept)};

            const auto six_symbol_table{hardness_tokens(automata, kept)};

            check(six_symbol_table, kept, common.has_value(), canonical, six_inputs, six_bound, enumerate,
                  label + " six symbols");

            const auto three_symbol_table{coded_hardness_tokens(automata, kept)};

            const auto coded_canonical{coded(canonical)};

            check(three_symbol_table, kept, common.has_value(), coded_canonical, three_inputs, three_bound, enumerate,
                  label + " three symbols");
        }
    }

    // Instances whose automata share a word and instances whose automata share none.
    EXPECT_GT(shared[0], 0U);
    EXPECT_GT(shared[1], 0U);
}

TEST(Dfa_test, Separator_failure_names_the_clause_a_byte_fails_and_the_words_that_show_it)
{
    const std::vector<std::size_t> discarded{discarded_kind};

    const std::vector<std::size_t> none{};

    const auto expect{[](const Separator_failure& decided, const std::optional<Separator_clause> clause,
                         const std::string_view kept, const std::string_view spelling, const std::string_view label) {
        const auto& [found_clause, found_kept, found_spelling]{decided};

        EXPECT_EQ(found_clause, clause) << label;
        EXPECT_EQ(found_kept, kept) << label;
        EXPECT_EQ(found_spelling, spelling) << label;
    }};

    const auto tokens_of{
            [](const Simulator& simulator, const std::string_view input) { return kept_scan(simulator, {}, input); }};

    // The constrained-decoding paper's counterexample: the kept a and aa of two kinds and # and a# discarded. The byte
    // # fails the second clause on a#, and a#a scans as a# and a, so no byte string scans as a followed by a.
    const Simulator joined{literal_tokens({{"a", 1}, {"aa", 3}, {"#", discarded_kind}, {"a#", discarded_kind}})};

    expect(separator_failure(joined, '#', discarded), Separator_clause::after_kept, "a", "a#", "# over a, aa, #, a#");
    EXPECT_EQ(tokens_of(joined, "a#a"), (Kept_t{{{discarded_kind, 2}, {1, 1}}}));

    // Without a# the byte # is a separator, and kept spellings joined by it scan as their sequence.
    const Simulator separated{literal_tokens({{"a", 1}, {"aa", 3}, {"#", discarded_kind}})};

    expect(separator_failure(separated, '#', discarded), std::nullopt, "", "", "# over a, aa, #");
    EXPECT_EQ(
            tokens_of(separated, "a#a#aa"),
            (Kept_t{{{1, 1}, {discarded_kind, 1}, {1, 1}, {discarded_kind, 1}, {3, 2}}}));

    // The first clause: a byte that is no token, and with nothing discarded a byte that is a kept token.
    expect(separator_failure(separated, 'b', discarded), Separator_clause::not_discarded, "", "b", "b, no token");
    expect(separator_failure(separated, '#', none), Separator_clause::not_discarded, "", "#", "#, kept");

    // The third clause: over the kept ab with # and #ac discarded, #ac begins with # and a. The condition is sufficient
    // and not necessary: ab joined by # still scans as ab every time, the scan from # dying at the b.
    const Simulator reaching{literal_tokens({{"ab", 1}, {"#", discarded_kind}, {"#ac", discarded_kind}})};

    expect(separator_failure(reaching, '#', discarded), Separator_clause::before_kept, "ab", "#ac",
           "# over ab, #, #ac");
    EXPECT_EQ(
            tokens_of(reaching, "ab#ab#ab"),
            (Kept_t{{{1, 2}, {discarded_kind, 1}, {1, 2}, {discarded_kind, 1}, {1, 2}}}));

    // The third clause names a shortest kept spelling beginning with the byte after the separator, whichever byte
    // continues it: ab before acc over the kept ab and acc with # and #ax discarded, and ac before abbb over the kept
    // abbb and ac with # and #ad discarded.
    const Simulator shorter_first{
            literal_tokens({{"ab", 1}, {"acc", 1}, {"#", discarded_kind}, {"#ax", discarded_kind}})};

    expect(separator_failure(shorter_first, '#', discarded), Separator_clause::before_kept, "ab", "#ax",
           "# over ab, acc, #, #ax");

    const Simulator shorter_last{
            literal_tokens({{"abbb", 1}, {"ac", 1}, {"#", discarded_kind}, {"#ad", discarded_kind}})};

    expect(separator_failure(shorter_last, '#', discarded), Separator_clause::before_kept, "ac", "#ad",
           "# over abbb, ac, #, #ad");

    // A spelling is a shortest one its clause forbids: over the kept a and b with #, a#bb and b#a discarded, the second
    // clause fails on both a#bb and b#a, and b#a is the shorter.
    const Simulator shortest{literal_tokens(
            {{"a", 1}, {"b", 1}, {"#", discarded_kind}, {"a#bb", discarded_kind}, {"b#a", discarded_kind}})};

    expect(separator_failure(shortest, '#', discarded), Separator_clause::after_kept, "b", "b#a",
           "the shorter spelling");

    // On a tie the second clause names the spelling leaving the first state: over the kept b and a, b's state first,
    // with #, a#a and b#b discarded, both spellings are three bytes long and b#b is named.
    const Simulator after_tie{literal_tokens(
            {{"b", 1}, {"a", 1}, {"#", discarded_kind}, {"a#a", discarded_kind}, {"b#b", discarded_kind}})};

    expect(separator_failure(after_tie, '#', discarded), Separator_clause::after_kept, "b", "b#b",
           "the first state on a tie");

    // On a tie the third clause names the spelling through the lowest byte: over the kept a and b with #, #b and #a
    // discarded, both spellings are two bytes long and #a is named.
    const Simulator before_tie{literal_tokens(
            {{"a", 1}, {"b", 1}, {"#", discarded_kind}, {"#b", discarded_kind}, {"#a", discarded_kind}})};

    expect(separator_failure(before_tie, '#', discarded), Separator_clause::before_kept, "a", "#a",
           "the lowest byte on a tie");

    // A dead state the byte leads into extends no spelling: over the kept a and # discarded, with a# leading into a
    // dead sink, # is a separator.
    Builder dead{};

    const auto root{dead.init_state()};
    const auto letter{dead.next_state()};
    const auto hash{dead.next_state()};
    const auto sink{dead.next_state()};

    dead.add_accept_state(letter, Token{1});
    dead.add_accept_state(hash, Token{discarded_kind});
    dead.add_transition(root, Label{'a'}, letter);
    dead.add_transition(root, Label{'#'}, hash);
    dead.add_transition(letter, Label{'#'}, sink);
    dead.add_transition(sink, Label{'#'}, sink);

    const Simulator sinking{dead.build()};

    expect(separator_failure(sinking, '#', discarded), std::nullopt, "", "", "# over a, #, and a dead a#");

    // A state no input reaches extends no spelling: an island accepting a kept kind steps on # into the state of #.
    Builder islanded{};

    const auto origin{islanded.init_state()};
    const auto mark{islanded.next_state()};
    const auto island{islanded.next_state()};

    islanded.add_accept_state(mark, Token{discarded_kind});
    islanded.add_accept_state(island, Token{1});
    islanded.add_transition(origin, Label{'#'}, mark);
    islanded.add_transition(island, Label{'#'}, mark);

    const Simulator unreached{islanded.build()};

    expect(separator_failure(unreached, '#', discarded), std::nullopt, "", "", "# beside an island");

    // The nullable a* beside # is decided through its positive-width equivalent a+, whose runs # separates.
    Builder star{};

    const auto start{star.init_state()};
    const auto run{star.next_state()};
    const auto bar{star.next_state()};

    star.add_accept_state(start, Token{1});
    star.add_accept_state(run, Token{1});
    star.add_accept_state(bar, Token{discarded_kind});
    star.add_transition(start, Label{'a'}, run);
    star.add_transition(run, Label{'a'}, run);
    star.add_transition(start, Label{'#'}, bar);

    const Simulator nullable{star.build()};

    expect(separator_failure(nullable, '#', discarded), std::nullopt, "", "", "# over a* and #");

    // One state looping on a and stepping on # also accepts a#, as the discarded kind, so # fails the second clause.
    Builder looped{};

    const auto loop{looped.init_state()};
    const auto after{looped.next_state()};

    looped.add_accept_state(loop, Token{1});
    looped.add_accept_state(after, Token{discarded_kind});
    looped.add_transition(loop, Label{'a'}, loop);
    looped.add_transition(loop, Label{'#'}, after);

    const Simulator extended{looped.build()};

    expect(separator_failure(extended, '#', discarded), Separator_clause::after_kept, "a", "a#", "# after a looped a*");

    // The empty token set has no token at all, so no byte is a token of a discarded kind.
    const Simulator empty{literal_tokens({})};

    expect(separator_failure(empty, '#', discarded), Separator_clause::not_discarded, "", "#", "the empty token set");
}

TEST(Dfa_test, Separator_failure_agrees_with_enumeration_and_its_separators_join_kept_spellings_into_their_sequence)
{
    // The decision against an oracle that enumerates every word over a, b and # to a bound and reads the three clauses
    // off the token spellings among them, over random tables, some with an accepting initial state, and random literal
    // sets, each asked of every byte with kind 2 discarded and with nothing discarded. A clause the decision passes the
    // oracle sees no word failing; the clause it names fails on its witness, which replays, its spelling as short as
    // the oracle's shortest, and every earlier clause passes the oracle. Where the decision finds a separator, random
    // sequences of the enumerated kept spellings joined by single copies of the byte scan by maximal munch as exactly
    // those tokens and the separators.
    std::mt19937 sequence{0x5E9U};

    std::map<std::optional<Separator_clause>, std::size_t> tally{};

    std::size_t joins{0};

    const std::vector<std::size_t> discarded{discarded_kind};

    const std::vector<std::size_t> none{};

    constexpr std::size_t bound{7};

    const auto inputs{words("ab#", bound)};

    const auto check{[&](const Simulator& simulator, const std::vector<std::size_t>& ignored, const char symbol,
                         const std::string& label) {
        const auto [clause, kept, spelling]{separator_failure(simulator, symbol, ignored)};

        ++tally[clause];

        const auto [discarded_alone, after_kept, before_kept, kept_spellings]{
                separator_census(simulator, ignored, symbol, inputs)};

        // Per clause in order, whether some enumerated word fails it.
        const std::array failing{!discarded_alone, after_kept.has_value(), before_kept.has_value()};

        for (const auto earlier :
             {Separator_clause::not_discarded, Separator_clause::after_kept, Separator_clause::before_kept})
        {
            if (clause == earlier)
            {
                break;
            }

            EXPECT_FALSE(failing[std::to_underlying(earlier)]) << label;
        }

        if (clause)
        {
            switch (*clause)
            {
            case Separator_clause::not_discarded:
                EXPECT_TRUE(failing[std::to_underlying(*clause)]) << label;
                EXPECT_TRUE(kept.empty()) << label;
                EXPECT_EQ(spelling, std::string{symbol}) << label;
                break;
            case Separator_clause::after_kept:
                EXPECT_TRUE(spells_kept(simulator, ignored, kept)) << label;
                EXPECT_TRUE(spells_token(simulator, spelling)) << label;
                EXPECT_TRUE(spelling.starts_with(kept + symbol)) << label;
                EXPECT_EQ(spelling.size(), after_kept.value_or(spelling.size())) << label;
                EXPECT_EQ(spelling.size() <= bound, after_kept.has_value()) << label;
                break;
            case Separator_clause::before_kept:
                EXPECT_TRUE(spells_kept(simulator, ignored, kept)) << label;
                EXPECT_TRUE(spells_token(simulator, spelling)) << label;
                ASSERT_GE(spelling.size(), 2U) << label;
                EXPECT_EQ(spelling.front(), symbol) << label;
                EXPECT_EQ(spelling[1], kept.front()) << label;
                EXPECT_EQ(spelling.size(), before_kept.value_or(spelling.size())) << label;
                EXPECT_TRUE(spelling.size() > bound || kept.size() > bound || before_kept.has_value()) << label;
                break;
            }

            return;
        }

        EXPECT_TRUE(kept.empty()) << label;
        EXPECT_TRUE(spelling.empty()) << label;

        const auto [separator_token, separator_length]{simulator.run(std::string{symbol})};

        for (std::size_t join{0}; join < 20 && !kept_spellings.empty(); ++join)
        {
            std::string input{};

            std::vector<std::pair<std::size_t, std::size_t>> expected{};

            for (std::size_t count{draw(sequence, 5) + 1}; count > 0; --count)
            {
                const auto& word{kept_spellings[draw(sequence, kept_spellings.size())]};

                if (!input.empty())
                {
                    input.push_back(symbol);

                    expected.emplace_back(separator_token->id(), separator_length);
                }

                input += word;

                const auto [token, length]{simulator.run(word)};

                expected.emplace_back(token->id(), length);
            }

            ++joins;

            EXPECT_EQ(kept_scan(simulator, {}, input), Kept_t{expected}) << label << " " << input;
        }
    }};

    std::size_t nullable{0};

    constexpr std::size_t drawn{1000};

    for (std::size_t index{0}; index < drawn; ++index)
    {
        const auto definition{random_separated_table(sequence)};

        const auto start{definition.has_accept_token(definition.init_state())};

        if (start)
        {
            ++nullable;
        }

        const Simulator table{definition};

        const Simulator literals{random_separated_literals(sequence)};

        for (const auto& ignored : {discarded, none})
        {
            for (const auto symbol : std::string_view{"ab#"})
            {
                check(table, ignored, symbol, std::format("table {} {} discarded {}", index, symbol, ignored.size()));
                check(literals, ignored, symbol,
                      std::format("literals {} {} discarded {}", index, symbol, ignored.size()));
            }
        }
    }

    // Every outcome reached, kept spellings joined wherever a separator was found, and some table nullable.
    for (const auto clause :
         {std::optional{Separator_clause::not_discarded}, std::optional{Separator_clause::after_kept},
          std::optional{Separator_clause::before_kept}, std::optional<Separator_clause>{}})
    {
        EXPECT_GT(tally[clause], 0U);
    }

    EXPECT_GT(joins, 0U);
    EXPECT_GT(nullable, 0U);
}

TEST(Dfa_test, Has_split_points_ignoring_holds_wherever_the_exact_test_does_and_on_the_sets_the_relaxation_rescues)
{
    // {a+, b} certifies b exactly, so both tests are true. a* alone re-enters its start on every a, which the exact
    // certificate refuses, and the relaxed one admits a only once the token is discarded: the exact test then reports
    // nothing to search for on precisely the set the relaxation exists to rescue.
    Builder exact{};

    const auto p0{exact.init_state()};
    const auto p1{exact.next_state()};
    const auto p2{exact.next_state()};

    exact.add_accept_state(p1, Token{1});
    exact.add_accept_state(p2, Token{2});
    exact.add_transition(p0, Label{'a'}, p1);
    exact.add_transition(p1, Label{'a'}, p1);
    exact.add_transition(p0, Label{'b'}, p2);

    const Simulator certified{exact.build()};

    EXPECT_TRUE(certified.has_split_points());
    EXPECT_TRUE(certified.has_split_points_ignoring());

    Builder run{};

    const auto q0{run.init_state()};

    run.add_accept_state(q0, Token{1});
    run.add_transition(q0, Label{'a'}, q0);

    const Simulator kept{run.build(), std::vector<std::size_t>{}};

    EXPECT_FALSE(kept.has_split_points());
    EXPECT_FALSE(kept.has_split_points_ignoring());

    const Simulator discarded{run.build(), std::vector<std::size_t>{1}};

    EXPECT_FALSE(discarded.has_split_points());
    EXPECT_TRUE(discarded.has_split_points_ignoring());
}

TEST(Dfa_test, Is_accepting_is_the_flag_alone_and_a_nullable_sets_fresh_start_never_carries_it)
{
    // The flag answers for every state the tables hold a column for, reachable or not.
    const auto simulator{six_state_shape()};

    EXPECT_FALSE(simulator.is_accepting(0));
    EXPECT_TRUE(simulator.is_accepting(1));
    EXPECT_TRUE(simulator.is_accepting(2));
    EXPECT_FALSE(simulator.is_accepting(3));
    EXPECT_FALSE(simulator.is_accepting(4));
    EXPECT_TRUE(simulator.is_accepting(5));

    // A start that accepts the empty word is compiled behind a fresh start that does not, so the state a scan starts in
    // never accepts; the old start keeps its flag under its own identifier.
    Builder nullable{};

    const auto r0{nullable.init_state()};
    const auto r1{nullable.next_state()};

    nullable.add_accept_state(r0, Token{1});
    nullable.add_accept_state(r1, Token{2});
    nullable.add_transition(r0, Label{'a'}, r1);

    const Simulator unrolled{nullable.build()};

    EXPECT_TRUE(unrolled.nullable());
    EXPECT_NE(unrolled.init_state(), r0);
    EXPECT_FALSE(unrolled.is_accepting(unrolled.init_state()));
    EXPECT_TRUE(unrolled.is_accepting(r0));
}

TEST(Dfa_test, Is_live_needs_a_state_reachable_from_the_start_that_can_still_reach_acceptance)
{
    // q3 is reached by c and can never accept, q4 and q5 can accept but nothing reaches them, so each fails one half of
    // the conjunction and only the a b route is live.
    const auto simulator{six_state_shape()};

    EXPECT_TRUE(simulator.is_live(0));
    EXPECT_TRUE(simulator.is_live(1));
    EXPECT_TRUE(simulator.is_live(2));
    EXPECT_FALSE(simulator.is_live(3));
    EXPECT_FALSE(simulator.is_live(4));
    EXPECT_FALSE(simulator.is_live(5));
}

TEST(Dfa_test, Accepted_resolves_the_token_of_an_accepting_state_and_nothing_for_any_other)
{
    // Two accepting states with different tokens, one reached and one on an island, beside a dead state and the start:
    // the token follows the flag, so the island's state resolves like a reached one.
    Builder builder{};

    const auto q0{builder.init_state()};
    const auto q1{builder.next_state()};
    const auto q2{builder.next_state()};
    const auto q3{builder.next_state()};

    builder.add_accept_state(q1, Token{1});
    builder.add_accept_state(q3, Token{3});
    builder.add_transition(q0, Label{'a'}, q1);
    builder.add_transition(q0, Label{'c'}, q2);

    const Simulator simulator{builder.build()};

    EXPECT_EQ(simulator.accepted(q0), std::nullopt);
    EXPECT_EQ(simulator.accepted(q1), std::optional{Token{1}});
    EXPECT_EQ(simulator.accepted(q2), std::nullopt);
    EXPECT_EQ(simulator.accepted(q3), std::optional{Token{3}});
}

TEST(Dfa_test, Shortest_split_window_finds_windows_far_longer_than_the_state_count)
{
    // The shortest windows of the family are lcm(1..m) + m + 2 bytes long: 4, 6, 11, 18, 67 and 68 for m = 1 to 6,
    // already past the 31 and 39 states of the last two, which no search by length would reach.
    const std::vector<std::size_t> shortest{4, 6, 11, 18, 67, 68};

    for (std::size_t m{1}; m <= shortest.size(); ++m)
    {
        const auto simulator{lcm_family(m)};

        const auto [outcome, window, origin]{shortest_split_window(simulator)};

        ASSERT_EQ(outcome, Shortest_window::Outcome::found);

        EXPECT_EQ(window.size(), shortest[m - 1]);

        EXPECT_EQ(is_split_window(simulator, window), std::optional{origin});
    }
}

TEST(Dfa_test, Shortest_split_window_proves_absence_and_reports_an_exhausted_budget)
{
    // A single self-looping accepting state: every byte may continue the run or begin a new one, so no window ever
    // resolves where its covering token began, and the search exhausts its nodes.
    Builder run{};

    const auto q0{run.init_state()};
    const auto q1{run.next_state()};

    run.add_accept_state(q1, Token{1});
    run.add_transition(q0, Label{'a'}, q1);
    run.add_transition(q1, Label{'a'}, q1);

    const Simulator simulator{run.build()};

    const auto [absent, absent_window, absent_origin]{shortest_split_window(simulator)};

    EXPECT_EQ(absent, Shortest_window::Outcome::none);

    // A budget too small to settle the family's search is reported as such, never as an answer.
    const auto [small, small_window, small_origin]{shortest_split_window(lcm_family(5), 8)};

    EXPECT_EQ(small, Shortest_window::Outcome::budget);

    // Zero visits nothing, rather than meaning no limit.
    const auto [zero, zero_window, zero_origin]{shortest_split_window(lcm_family(1), 0)};

    EXPECT_EQ(zero, Shortest_window::Outcome::budget);
}

TEST(Dfa_test, Window_walk_read_after_every_byte_holds_the_pairs_clouds_verdict_on_the_bytes_read)
{
    // The walk keeps each live state empty, single with its origin, or blocked, where the model keeps pairs of state
    // and origin. Over random tables, some with an initial state that is re-entered, some with states no byte reaches,
    // and over literal token sets, the walk from every start of every input over {a, b} of up to six bytes, one walk
    // reset at each start, read after each byte, is alive exactly when the pairs left are some, certified exactly when
    // they all carry one in-window origin, at that origin, and agrees with is_split_window() on the bytes read.
    std::mt19937 sequence{0x3A1CU};

    std::vector<Simulator> simulators{};

    for (std::size_t drawn{0}; drawn < 120; ++drawn)
    {
        simulators.push_back(random_table(sequence));
    }

    for (const auto& tokens : std::vector<std::vector<std::pair<std::string_view, std::size_t>>>{
                 {{"aab", 1}},
                 {{"aab", 1}, {"bab", 2}},
                 {{"a", 1}, {"ba", 2}, {"bba", 3}},
                 {{"a", 1}, {"ab", 2}, {"bba", 3}},
                 {{"aa", 1}, {"ab", 2}, {"b", 3}}})
    {
        simulators.emplace_back(literal_tokens(tokens));
    }

    const auto verdict{[](const std::set<std::pair<std::size_t, std::size_t>>& cloud) -> std::optional<std::size_t> {
        if (cloud.empty())
        {
            return std::nullopt;
        }

        const auto& [first_state, origin]{*cloud.begin()};

        const auto agrees{[origin](const std::size_t at) { return at == origin; }};

        if (origin == std::numeric_limits<std::size_t>::max() ||
            !std::ranges::all_of(cloud | std::views::values, agrees))
        {
            return std::nullopt;
        }

        return origin;
    }};

    std::size_t certified{0};

    std::size_t emptied{0};

    for (const auto& simulator : simulators)
    {
        Window_walk walk{simulator};

        for (const auto& input : words("ab", 6))
        {
            for (std::size_t start{0}; start < input.size(); ++start)
            {
                walk.reset();

                for (auto end{start + 1}; end <= input.size(); ++end)
                {
                    walk.step(static_cast<unsigned char>(input[end - 1]));

                    const auto read{std::string_view{input}.substr(start, end - start)};

                    const auto cloud{reference_cloud(simulator, read)};

                    const auto expected{verdict(cloud)};

                    ASSERT_EQ(walk.alive(), !cloud.empty()) << input << ' ' << start << ' ' << end;
                    ASSERT_EQ(walk.certified(), expected) << input << ' ' << start << ' ' << end;
                    ASSERT_EQ(is_split_window(simulator, read), expected) << input << ' ' << start << ' ' << end;

                    if (expected)
                    {
                        ++certified;
                    }

                    if (cloud.empty())
                    {
                        ++emptied;
                    }
                }
            }
        }
    }

    // Both verdicts and both endings occur, so the agreement is over real certificates and real empty clouds.
    EXPECT_GT(certified, 0U);
    EXPECT_GT(emptied, 0U);
}

TEST(Dfa_test, A_window_walk_whose_cloud_empties_stays_refused_though_a_later_start_certifies)
{
    // Over {aab} the walk over no bytes certifies nothing, every live state blocked; aa certifies at its start, and aaa
    // empties the cloud, since no completely tokenizable input holds it, so the walk stays refused through a fourth
    // byte although aab, the walk from the second byte, certifies at its start. A token set with no live state has no
    // hypothesis at all.
    const Simulator simulator{literal_tokens({{"aab", 1}})};

    Window_walk walk{simulator};

    EXPECT_TRUE(walk.alive());
    EXPECT_EQ(walk.certified(), std::nullopt);

    walk.step('a');

    EXPECT_EQ(walk.certified(), std::nullopt);

    walk.step('a');

    EXPECT_EQ(walk.certified(), std::optional<std::size_t>{0});

    walk.step('a');

    EXPECT_FALSE(walk.alive());
    EXPECT_EQ(walk.certified(), std::nullopt);

    walk.step('b');

    EXPECT_FALSE(walk.alive());
    EXPECT_EQ(walk.certified(), std::nullopt);

    EXPECT_EQ(is_split_window(simulator, "aaab"), std::nullopt);
    EXPECT_EQ(is_split_window(simulator, "aab"), std::optional<std::size_t>{0});

    const Simulator nothing{literal_tokens({})};

    const Window_walk none{nothing};

    EXPECT_FALSE(none.alive());
    EXPECT_EQ(none.certified(), std::nullopt);
}

TEST(Dfa_test, A_window_walk_copied_before_or_after_a_byte_goes_on_alone_and_one_moved_from_holds_no_hypothesis)
{
    // Over {aab} the walk over aa certifies at its start, and the one over aaba at 3. A copy made before the first byte
    // and one made after it each go on from the bytes read in storage of their own; a walk moved from holds no
    // hypothesis until it is reset, and the walk moved to goes on from the source's bytes and their count.
    const Simulator simulator{literal_tokens({{"aab", 1}})};

    Window_walk walk{simulator};

    Window_walk initial{walk};

    initial.step('a');

    EXPECT_TRUE(walk.alive());
    EXPECT_EQ(walk.certified(), std::nullopt);
    EXPECT_EQ(initial.certified(), std::nullopt);

    Window_walk stepped{initial};

    stepped.step('a');

    EXPECT_EQ(stepped.certified(), std::optional<std::size_t>{0});
    EXPECT_EQ(initial.certified(), std::nullopt);

    Window_walk taken{std::move(stepped)};

    EXPECT_EQ(taken.certified(), std::optional<std::size_t>{0});
    EXPECT_FALSE(stepped.alive());
    EXPECT_EQ(stepped.certified(), std::nullopt);

    taken.step('b');
    taken.step('a');

    EXPECT_EQ(taken.certified(), std::optional<std::size_t>{3});

    Window_walk taken_initial{std::move(walk)};

    EXPECT_TRUE(taken_initial.alive());
    EXPECT_FALSE(walk.alive());

    taken_initial.step('a');
    taken_initial.step('a');

    EXPECT_EQ(taken_initial.certified(), std::optional<std::size_t>{0});

    walk.step('a');

    EXPECT_FALSE(walk.alive());

    walk.reset();

    EXPECT_TRUE(walk.alive());

    walk.step('a');
    walk.step('a');

    EXPECT_EQ(walk.certified(), std::optional<std::size_t>{0});
}
