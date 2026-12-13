#include "munch/verifier/vocabulary_window.hpp"

#include <gtest/gtest.h>

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <format>
#include <fstream>
#include <iterator>
#include <map>
#include <optional>
#include <random>
#include <ranges>
#include <set>
#include <span>
#include <sstream>
#include <stdexcept>
#include <string>
#include <string_view>
#include <tuple>
#include <unordered_map>
#include <utility>
#include <variant>
#include <vector>

#include "munch/dfa/boundary_search.hpp"
#include "munch/dfa/builder.hpp"
#include "munch/dfa/dfa.hpp"
#include "munch/dfa/simulator.hpp"
#include "munch/dfa/split_window.hpp"
#include "munch/verifier/trie_chain.hpp"
#include "munch/verifier/verifier.hpp"
#include "munch/verifier/verifier_decisions.hpp"

using namespace munch::verifier;

namespace
{
/**
 * @brief How the shortest-window search ended.
 */
using Outcome_t = munch::dfa::Shortest_window::Outcome;

/**
 * @brief What the reference fixture holds, counted as it is checked.
 */
struct Fixture_counts
{
    /**
     * @brief The binary lines.
     */
    std::size_t binaries{0};

    /**
     * @brief The universe lines.
     */
    std::size_t universes{0};

    /**
     * @brief The vocabularies with a window.
     */
    std::size_t windows{0};

    /**
     * @brief The vocabularies whose scanner can fail.
     */
    std::size_t failing{0};

    /**
     * @brief The vocabularies whose scanner never fails and that have no window.
     */
    std::size_t unmerged{0};
};

/**
 * @brief The decisions munch already has on a vocabulary, against which a window is checked: the trie chain of the
 *        tokens for miscovering(), and the simulator of their trie DFA for window_occurrence().
 */
struct Oracle
{
    /**
     * @brief The verifier of maximal munch over the tokens, trie_chain(tokens, tokens).
     */
    Verifier chain;

    /**
     * @brief The simulator of the tokens' trie DFA.
     */
    munch::dfa::Simulator simulator;
};

/**
 * @brief Returns the characters of a text, each spelled by its bytes: the text split before every byte that is not a
 *        UTF-8 continuation byte.
 * @param text The text.
 * @return The characters, in order.
 */
std::vector<std::string> characters_of(const std::string_view text)
{
    constexpr unsigned char continuation_mask{0xC0};
    constexpr unsigned char continuation_bits{0x80};

    std::vector<std::string> characters{};

    for (const auto byte : text)
    {
        const auto value{static_cast<unsigned char>(byte)};

        const auto continues{(value & continuation_mask) == continuation_bits};

        if (continues && !characters.empty())
        {
            characters.back() += byte;

            continue;
        }

        characters.push_back(std::string{byte});
    }

    return characters;
}

/**
 * @brief Returns the words of a binary dictionary given by a mask of windows.cpp, the word of length l and value b,
 *        most significant bit first, at bit 2^l - 2 + b, over the letters 0 and 1.
 * @param mask The mask.
 * @return The words, by length and then by value.
 */
std::vector<std::string> words_of_mask(const std::uint64_t mask)
{
    constexpr std::size_t longest{5};

    std::vector<std::string> words{};

    for (std::size_t length{1}; length <= longest; ++length)
    {
        for (std::size_t value{0}; value < (std::size_t{1} << length); ++value)
        {
            const auto bit{(std::size_t{1} << length) - 2 + value};

            if (((mask >> bit) & 1U) == 0)
            {
                continue;
            }

            std::string word{};

            for (auto at{length}; at > 0; --at)
            {
                word += ((value >> (at - 1)) & 1U) != 0 ? '1' : '0';
            }

            words.push_back(word);
        }
    }

    return words;
}

/**
 * @brief Returns every word of one length over the letters 0 and 1, by value.
 * @param length The length.
 * @return The words.
 */
std::vector<std::string> binary_words(const std::size_t length)
{
    std::vector<std::string> words{};

    for (std::size_t value{0}; value < (std::size_t{1} << length); ++value)
    {
        std::string word{};

        for (auto at{length}; at > 0; --at)
        {
            word += ((value >> (at - 1)) & 1U) != 0 ? '1' : '0';
        }

        words.push_back(word);
    }

    return words;
}

/**
 * @brief Returns a dictionary of the two-length class over the letters 0 and 1: every word of r letters and the words
 *        of r + 1 letters a mask names, the word of value w at bit w, as census.cpp numbers them.
 * @param r The short length.
 * @param mask The mask of the long words.
 * @return The tokens.
 */
std::vector<std::string> two_length(const std::size_t r, const std::uint64_t mask)
{
    auto tokens{binary_words(r)};

    const auto longs{binary_words(r + 1)};

    for (std::size_t value{0}; value < longs.size(); ++value)
    {
        if (((mask >> value) & 1U) != 0)
        {
            tokens.push_back(longs[value]);
        }
    }

    return tokens;
}

/**
 * @brief Builds the trie DFA of a set of literal tokens, each token numbered by its position.
 * @param tokens The literal tokens, nonempty.
 * @return The DFA.
 */
munch::dfa::Dfa literal_dfa(const std::vector<std::string>& tokens)
{
    munch::dfa::Builder builder{};

    std::unordered_map<munch::dfa::Dfa::State_t, std::unordered_map<char, munch::dfa::Dfa::State_t>> children{};

    for (std::size_t index{0}; index < tokens.size(); ++index)
    {
        auto state{builder.init_state()};

        for (const auto byte : tokens[index])
        {
            const auto [entry, inserted]{children[state].try_emplace(byte, 0)};

            auto& [child_byte, child]{*entry};

            if (inserted)
            {
                child = builder.next_state();
                builder.add_transition(state, munch::dfa::Label{byte}, child);
            }

            state = child;
        }

        builder.add_accept_state(state, munch::dfa::Token{index});
    }

    return std::move(builder).build();
}

/**
 * @brief Builds the decisions munch already has on a vocabulary.
 * @param tokens The tokens, nonempty.
 * @return The trie chain and the trie DFA's simulator.
 */
Oracle oracle_of(const std::vector<std::string>& tokens)
{
    return {.chain = trie_chain(tokens, tokens), .simulator = munch::dfa::Simulator{literal_dfa(tokens)}};
}

/**
 * @brief Returns whether a window is certified at an origin and witnessed: miscovering() finds no occurrence covered
 *        from elsewhere, and window_occurrence() finds a completely tokenizable input that contains the window.
 * @param oracle The vocabulary's decisions.
 * @param window The window, nonempty.
 * @param origin The origin, a byte index of the window.
 * @return True when the window is a certified split window that some completely tokenizable input contains.
 */
bool is_witnessed_window(const Oracle& oracle, const std::string_view window, const std::size_t origin)
{
    const auto& [chain, simulator]{oracle};

    if (miscovering(chain, window, origin))
    {
        return false;
    }

    const auto [witness, exhaustive]{munch::dfa::window_occurrence(simulator, window)};

    EXPECT_TRUE(exhaustive) << window;

    return !witness.empty();
}

/**
 * @brief The size of a vocabulary's trie: the token prefixes with the empty one, N, and the longest token's length, K,
 *        both counted in characters.
 */
struct Trie_size
{
    /**
     * @brief N, the token prefixes with the empty one.
     */
    std::size_t states{};

    /**
     * @brief K, the longest token's length.
     */
    std::size_t longest{};
};

/**
 * @brief The two bounds on the nodes of the shortest-window search, with N and K counted in characters.
 */
struct Node_bounds
{
    /**
     * @brief The bound counting one node per word below K symbols, which grows with the number of symbols.
     */
    std::size_t by_words{};

    /**
     * @brief The bound counting the nodes by each image's longest state, whatever the number of symbols.
     */
    std::size_t by_longest_state{};
};

/**
 * @brief Returns the size of a vocabulary's trie, counted in characters.
 * @param tokens The tokens.
 * @return N and K.
 */
Trie_size trie_size_of(const std::vector<std::string>& tokens)
{
    std::set<std::string> prefixes{""};

    std::size_t longest{0};

    for (const auto& token : tokens)
    {
        const auto characters{characters_of(token)};

        longest = std::max(longest, characters.size());

        std::string prefix{};

        for (const auto& character : characters)
        {
            prefix += character;

            prefixes.insert(prefix);
        }
    }

    return {.states = prefixes.size(), .longest = longest};
}

/**
 * @brief Returns the bound on a merged window, (N - 1)(K - 1)^2 + 2K - 1 symbols.
 * @param tokens The tokens, nonempty.
 * @return The bound.
 */
std::size_t merged_bound(const std::vector<std::string>& tokens)
{
    const auto [states, longest]{trie_size_of(tokens)};

    return (states - 1) * (longest - 1) * (longest - 1) + 2 * longest - 1;
}

/**
 * @brief Returns the two bounds on the search's nodes for s >= 2 symbols, each a sum over the nonempty token prefixes p
 *        with c(p) the number of nonempty proper suffixes of p that are token prefixes: (s^K - 1)/(s - 1) plus the sum
 *        of 2^c(p), and 1 plus the sum of (|p| - 1) + (K - |p| + 1) 2^c(p).
 * @param tokens The tokens, nonempty.
 * @param symbols The number of symbols, s.
 * @return The two bounds.
 */
Node_bounds node_bounds_of(const std::vector<std::string>& tokens, const std::size_t symbols)
{
    std::set<std::vector<std::string>> prefixes{};

    std::size_t longest{0};

    for (const auto& token : tokens)
    {
        const auto characters{characters_of(token)};

        longest = std::max(longest, characters.size());

        for (std::size_t length{1}; length <= characters.size(); ++length)
        {
            const auto prefix{std::span{characters}.first(length)};

            prefixes.emplace(prefix.begin(), prefix.end());
        }
    }

    std::size_t power{1};

    for (std::size_t at{0}; at < longest; ++at)
    {
        power *= symbols;
    }

    Node_bounds bounds{.by_words = (power - 1) / (symbols - 1), .by_longest_state = 1};

    for (const auto& prefix : prefixes)
    {
        const auto is_token_prefix{[&prefixes, &prefix](const std::size_t count) {
            const auto suffix{std::span{prefix}.subspan(count)};

            const std::vector<std::string> spelled{suffix.begin(), suffix.end()};

            return prefixes.contains(spelled);
        }};

        const auto dropped{std::views::iota(std::size_t{1}, prefix.size())};

        const auto suffixes{static_cast<std::size_t>(std::ranges::count_if(dropped, is_token_prefix))};

        const auto images{std::size_t{1} << suffixes};

        const auto longer_than_window{prefix.size() - 1};

        const auto capped_lengths{longest - prefix.size() + 1};

        bounds.by_words += images;

        bounds.by_longest_state += longer_than_window + capped_lengths * images;
    }

    return bounds;
}

/**
 * @brief Returns the bound on the search's nodes, the smaller of the two node_bounds_of() gives, for s >= 2 symbols.
 * @param tokens The tokens, nonempty.
 * @param symbols The number of symbols, s.
 * @return The bound.
 */
std::size_t node_bound(const std::vector<std::string>& tokens, const std::size_t symbols)
{
    const auto [by_words, by_longest_state]{node_bounds_of(tokens, symbols)};

    return std::min(by_words, by_longest_state);
}

/**
 * @brief Returns a search's answer as the fixture writes a length: the window's length in characters, or "none".
 * @param found The answer, not a spent budget.
 * @return The length, or "none".
 */
std::string length_text(const munch::dfa::Shortest_window& found)
{
    const auto& [outcome, window, origin]{found};

    if (outcome == Outcome_t::none)
    {
        return "none";
    }

    return std::to_string(characters_of(window).size());
}

/**
 * @brief Returns the decision's answer as text: "merged", the window and the origin, "unmerged" and the two prefixes,
 *        or "failing", the prefix and the symbol, each field after a space.
 * @param decided The answer.
 * @return The text.
 */
std::string answer_of(const Vocabulary_window& decided)
{
    if (const auto* const failing{std::get_if<Failing_step>(&decided)})
    {
        const auto& [prefix, symbol]{*failing};

        return std::format("failing {} {}", prefix, symbol);
    }

    if (const auto* const pair{std::get_if<Unmerged_pair>(&decided)})
    {
        const auto& [longer, shorter]{*pair};

        return std::format("unmerged {} {}", longer, shorter);
    }

    const auto& [window, origin]{std::get<Merged_window>(decided)};

    return std::format("merged {} {}", window, origin);
}

/**
 * @brief Returns the decision's answer as the fixture writes it: "fails", "unmerged", or the window and its origin in
 *        characters joined by a comma.
 * @param decided The answer.
 * @return The text.
 */
std::string merged_text(const Vocabulary_window& decided)
{
    if (std::holds_alternative<Failing_step>(decided))
    {
        return "fails";
    }

    if (std::holds_alternative<Unmerged_pair>(decided))
    {
        return "unmerged";
    }

    const auto& [window, origin]{std::get<Merged_window>(decided)};

    const auto before{characters_of(std::string_view{window}.substr(0, origin)).size()};

    return std::format("{},{}", window, before);
}

/**
 * @brief Checks one vocabulary of the fixture: the search's length is the semantic decision's, every window either
 *        decision returns is certified by miscovering() on the trie chain, the merging decision gives the fixture's
 *        answer, decides existence alike and keeps its window within the bound, and over the characters of ASCII the
 *        byte overloads answer alike.
 * @param tokens The tokens.
 * @param alphabet The alphabet.
 * @param semantic The fixture's shortest length by the semantic decision.
 * @param merged The fixture's answer of the merging procedure.
 * @param counts The counts, updated.
 * @param context The fixture line checked.
 */
void expect_vocabulary(
        const std::vector<std::string>& tokens, const std::string_view alphabet, const std::string_view semantic,
        const std::string_view merged, Fixture_counts& counts, const std::string& context)
{
    const auto found{shortest_vocabulary_window(tokens, alphabet)};
    const auto& [outcome, window, origin]{found};

    ASSERT_NE(outcome, Outcome_t::budget) << context;
    EXPECT_EQ(length_text(found), semantic) << context;

    const auto chain{trie_chain(tokens, tokens)};

    if (outcome == Outcome_t::found)
    {
        EXPECT_FALSE(miscovering(chain, window, origin)) << context;

        ++counts.windows;
    }

    const auto decided{vocabulary_window(tokens, alphabet)};

    EXPECT_EQ(merged_text(decided), merged) << context;

    if (const auto* const window_merged{std::get_if<Merged_window>(&decided)})
    {
        const auto& [merged_window, merged_origin]{*window_merged};

        EXPECT_EQ(outcome, Outcome_t::found) << context;
        EXPECT_FALSE(miscovering(chain, merged_window, merged_origin)) << context;
        EXPECT_LE(characters_of(merged_window).size(), merged_bound(tokens)) << context;
    }

    if (std::holds_alternative<Unmerged_pair>(decided))
    {
        EXPECT_EQ(outcome, Outcome_t::none) << context;

        ++counts.unmerged;
    }

    const auto failing{std::holds_alternative<Failing_step>(decided)};

    // A scanner that can fail has windows certified vacuously, so the window found is also shown to occur.
    if (failing && outcome == Outcome_t::found)
    {
        const munch::dfa::Simulator simulator{literal_dfa(tokens)};

        const auto [witness, exhaustive]{munch::dfa::window_occurrence(simulator, window)};

        EXPECT_TRUE(exhaustive) << context;
        EXPECT_FALSE(witness.empty()) << context;
    }

    counts.failing += failing ? 1 : 0;

    constexpr unsigned char first_non_ascii{0x80};

    const auto ascii{std::ranges::all_of(
            alphabet, [](const char byte) { return static_cast<unsigned char>(byte) < first_non_ascii; })};

    if (!ascii)
    {
        return;
    }

    const auto [byte_outcome, byte_window, byte_origin]{shortest_vocabulary_window(tokens)};

    EXPECT_EQ(byte_outcome, outcome) << context;
    EXPECT_EQ(byte_window, window) << context;
    EXPECT_EQ(byte_origin, origin) << context;

    const auto holds_every{std::ranges::all_of(alphabet, [&tokens](const char letter) {
        return std::ranges::any_of(tokens, [letter](const std::string& token) { return token.contains(letter); });
    })};

    if (holds_every)
    {
        EXPECT_EQ(answer_of(vocabulary_window(tokens)), answer_of(decided)) << context;
    }
}

/**
 * @brief Returns tokens joined by commas, the context a failing check names.
 * @param tokens The tokens.
 * @return The text.
 */
std::string joined(const std::vector<std::string>& tokens)
{
    std::string text{};

    for (const auto& token : tokens)
    {
        text += text.empty() ? token : "," + token;
    }

    return text;
}

/**
 * @brief Returns whether maximal munch over the tokens consumes a text whole, each token the longest that is a prefix
 *        of the rest.
 * @param tokens The tokens.
 * @param text The text.
 * @return True when the text is completely tokenizable.
 */
bool scans_whole(const std::vector<std::string>& tokens, const std::string_view text)
{
    std::size_t at{0};

    while (at < text.size())
    {
        std::size_t taken{0};

        for (const auto& token : tokens)
        {
            if (text.substr(at).starts_with(token))
            {
                taken = std::max(taken, token.size());
            }
        }

        if (taken == 0)
        {
            return false;
        }

        at += taken;
    }

    return true;
}

/**
 * @brief Returns the refusal a vocabulary draws from both decisions, the message, or empty when it is taken; both must
 *        draw the same.
 *
 * The search runs at a budget of zero, so it checks the tokens and visits no node.
 * @param tokens The tokens.
 * @param alphabet The alphabet, or std::nullopt for the byte overloads.
 * @return The message, or empty.
 */
std::string refusal_of(const std::vector<std::string>& tokens, const std::optional<std::string_view> alphabet = {})
{
    const auto refused{[&](const auto& decide) -> std::string {
        try
        {
            decide();
        }
        catch (const std::invalid_argument& refusal)
        {
            return refusal.what();
        }

        return {};
    }};

    const auto decision{refused(
            [&] { std::ignore = alphabet ? vocabulary_window(tokens, *alphabet) : vocabulary_window(tokens); })};

    const auto search{refused([&] {
        std::ignore =
                alphabet ? shortest_vocabulary_window(tokens, *alphabet, 0) : shortest_vocabulary_window(tokens, 0);
    })};

    EXPECT_EQ(decision, search);

    return decision;
}

/**
 * @brief Returns a text with each byte b spelled as the character é, two bytes long.
 * @param text The text over a and b.
 * @return The text over a and é.
 */
std::string widened(const std::string_view text)
{
    std::string wide{};

    for (const auto byte : text)
    {
        wide += byte == 'b' ? std::string{"é"} : std::string{byte};
    }

    return wide;
}

/**
 * @brief Draws a random vocabulary over {a, b}: one to six distinct tokens of one to three letters.
 * @param sequence The random sequence.
 * @return The tokens.
 */
std::vector<std::string> random_tokens(std::mt19937& sequence)
{
    std::uniform_int_distribution<std::size_t> count{1, 6};
    std::uniform_int_distribution<std::size_t> length{1, 3};
    std::uniform_int_distribution<int> letter{0, 1};

    std::set<std::string> tokens{};

    const auto wanted{count(sequence)};

    while (tokens.size() < wanted)
    {
        std::string token{};

        const auto letters{length(sequence)};

        for (std::size_t at{0}; at < letters; ++at)
        {
            token += letter(sequence) == 0 ? 'a' : 'b';
        }

        tokens.insert(token);
    }

    return {tokens.begin(), tokens.end()};
}

} // namespace

TEST(Vocabulary_window_test, The_one_token_vocabulary_a_is_its_own_window_at_origin_zero)
{
    const std::vector<std::string> tokens{"a"};

    EXPECT_EQ(answer_of(vocabulary_window(tokens)), "merged a 0");

    const auto [outcome, window, origin]{shortest_vocabulary_window(tokens)};

    EXPECT_EQ(outcome, Outcome_t::found);
    EXPECT_EQ(window, "a");
    EXPECT_EQ(origin, 0U);
}

TEST(Vocabulary_window_test, The_unary_a_and_aa_have_no_window_and_the_pair_aa_and_a_proves_it)
{
    const std::vector<std::string> tokens{"a", "aa"};

    EXPECT_EQ(answer_of(vocabulary_window(tokens)), "unmerged aa a");
    EXPECT_EQ(shortest_vocabulary_window(tokens).outcome, Outcome_t::none);

    // Over the two-byte letter é the pair is spelled in whole characters, the shorter é and not a byte of the longer.
    const std::vector<std::string> accented{"é", "éé"};

    EXPECT_EQ(answer_of(vocabulary_window(accented, "é")), "unmerged éé é");
    EXPECT_EQ(shortest_vocabulary_window(accented, "é").outcome, Outcome_t::none);
}

TEST(Vocabulary_window_test, The_empty_vocabulary_has_no_window_whatever_the_budget_and_its_pair_is_two_empty_spellings)
{
    const std::vector<std::string> tokens{};

    EXPECT_EQ(answer_of(vocabulary_window(tokens)), "unmerged  ");
    EXPECT_EQ(answer_of(vocabulary_window(tokens, "ab")), "unmerged  ");
    EXPECT_EQ(shortest_vocabulary_window(tokens).outcome, Outcome_t::none);
    EXPECT_EQ(shortest_vocabulary_window(tokens, 0).outcome, Outcome_t::none);
    EXPECT_EQ(shortest_vocabulary_window(tokens, "ab", 0).outcome, Outcome_t::none);
}

TEST(Vocabulary_window_test,
     Over_the_one_token_abc_the_window_is_a_at_origin_zero_and_the_merging_decision_refuses_at_b)
{
    const std::vector<std::string> tokens{"abc"};

    const auto [outcome, window, origin]{shortest_vocabulary_window(tokens)};

    EXPECT_EQ(outcome, Outcome_t::found);
    EXPECT_EQ(window, "a");
    EXPECT_EQ(origin, 0U);
    EXPECT_TRUE(is_witnessed_window(oracle_of(tokens), window, origin));

    // The states a and ab never merge, a reading only b and ab only c, so merging is no criterion here.
    EXPECT_EQ(answer_of(vocabulary_window(tokens)), "failing  b");

    // Neither b nor c begins the token, and the refusal names the one the alphabet gives first.
    EXPECT_EQ(answer_of(vocabulary_window(tokens, "acb")), "failing  c");
}

TEST(Vocabulary_window_test, The_refusal_names_the_first_failing_step_and_its_input_begins_no_tokenizable_input)
{
    // From a the scanner reads a into aa, and on b it cuts no token, since a alone is none.
    const std::vector<std::string> tokens{"aa", "b"};

    EXPECT_EQ(answer_of(vocabulary_window(tokens)), "failing a b");

    // Over aaa, ab and bb both b then a and aa then b begin no tokenizable input, and the prefix b comes first.
    const std::vector<std::string> later{"aaa", "ab", "bb"};

    EXPECT_EQ(answer_of(vocabulary_window(later)), "failing b a");

    // Over bb and aa both a then b and b then a begin no tokenizable input, and the prefix a comes first, in whichever
    // order the tokens are given.
    const std::vector<std::string> reversed{"bb", "aa"};

    EXPECT_EQ(answer_of(vocabulary_window(reversed, "ab")), "failing a b");

    constexpr std::size_t continued{4};

    for (std::size_t length{0}; length <= continued; ++length)
    {
        for (const auto& continuation : binary_words(length))
        {
            std::string text{"ab"};

            for (const auto letter : continuation)
            {
                text += letter == '0' ? 'a' : 'b';
            }

            EXPECT_FALSE(scans_whole(tokens, text)) << text;
        }
    }

    for (const std::string_view text : {"a", "b", "aa", "ba", "bb"})
    {
        const auto completed{std::string{text} + "a"};

        EXPECT_TRUE(scans_whole(tokens, text) || scans_whole(tokens, completed)) << text;
    }

    // A character of the alphabet that no token holds begins no token, and over the bytes a vocabulary of UTF-8 words
    // fails at a continuation byte, which the overload over the characters reads inside its character.
    EXPECT_EQ(answer_of(vocabulary_window(tokens, "abc")), "failing  c");

    const std::vector<std::string> wide{"é"};

    EXPECT_EQ(answer_of(vocabulary_window(wide)), "failing  \xA9");
    EXPECT_EQ(answer_of(vocabulary_window(wide, "é")), "merged é 0");
}

TEST(Vocabulary_window_test, Refuses_an_empty_token_a_spelling_held_twice_a_character_held_twice_and_one_outside_it)
{
    EXPECT_EQ(refusal_of({"a", ""}), "vocabulary_window: the token at index 1 is empty");
    EXPECT_EQ(
            refusal_of({"ab", "b", std::string{"a\0b", 3}, "ab"}), R"(vocabulary_window: the tokens carry "ab" twice)");
    EXPECT_EQ(refusal_of({"\x01\"", "\x01\""}), R"(vocabulary_window: the tokens carry "\x01\"" twice)");
    EXPECT_EQ(refusal_of({"a"}, "aéé"), R"(vocabulary_window: the alphabet carries "\xC3\xA9" twice)");
    EXPECT_EQ(
            refusal_of({"a", "ab"}, "a"),
            R"(vocabulary_window: the token "ab" holds "b", which the alphabet does not carry)");
    EXPECT_EQ(refusal_of({"a", ""}, "a"), "vocabulary_window: the token at index 1 is empty");
    EXPECT_TRUE(refusal_of({"a", "b"}, "ab").empty());
    EXPECT_TRUE(refusal_of({}).empty());
    EXPECT_TRUE(refusal_of({}, "").empty());
}

TEST(Vocabulary_window_test, A_budget_of_zero_visits_nothing_and_one_short_of_the_answer_is_reported_as_spent)
{
    // Every word of two letters over 0 and 1 with every word of three letters but 000: the window 00011000.
    const auto tokens{two_length(2, 0xFEU)};

    EXPECT_EQ(shortest_vocabulary_window(tokens, 0).outcome, Outcome_t::budget);

    std::size_t needed{1};

    while (shortest_vocabulary_window(tokens, needed).outcome == Outcome_t::budget)
    {
        ++needed;
    }

    const auto [outcome, window, origin]{shortest_vocabulary_window(tokens, needed)};

    EXPECT_EQ(outcome, Outcome_t::found);
    EXPECT_EQ(window, "00011000");
    EXPECT_EQ(origin, 7U);
    // The start node and the 31 nodes the search reaches up to the window's, which it finds on reaching it.
    EXPECT_EQ(needed, 32U);
    EXPECT_EQ(shortest_vocabulary_window(tokens).window, window);
}

TEST(Vocabulary_window_test, A_node_reached_again_spends_no_budget_so_three_nodes_prove_a_and_aa_have_no_window)
{
    // Over a and aa the search holds the start, the node after a and the node after aa, whose next a leads back to
    // itself. A budget of two is spent before the third node; at three the search recognizes the repeated node without
    // spending budget on it and proves that no window exists.
    const std::vector<std::string> tokens{"a", "aa"};

    EXPECT_EQ(shortest_vocabulary_window(tokens, 2).outcome, Outcome_t::budget);
    EXPECT_EQ(shortest_vocabulary_window(tokens, 3).outcome, Outcome_t::none);
}

TEST(Vocabulary_window_test, Over_the_bytes_the_symbols_ascend_unsigned_so_the_least_window_of_a_and_80_is_a)
{
    // Either token is a shortest window, and a is the least: the byte 80 is above a as an unsigned value, though below
    // it as a signed char.
    const std::vector<std::string> tokens{"a", "\x80"};

    EXPECT_EQ(answer_of(vocabulary_window(tokens)), "merged a 0");

    const auto [outcome, window, origin]{shortest_vocabulary_window(tokens)};

    EXPECT_EQ(outcome, Outcome_t::found);
    EXPECT_EQ(window, "a");
    EXPECT_EQ(origin, 0U);
}

TEST(Vocabulary_window_test, A_character_of_four_bytes_is_one_symbol_so_the_sole_token_of_it_is_its_window_whole)
{
    const std::vector<std::string> tokens{"😀"};

    EXPECT_EQ(answer_of(vocabulary_window(tokens, "😀")), "merged 😀 0");

    const auto [outcome, window, origin]{shortest_vocabulary_window(tokens, "😀")};

    EXPECT_EQ(outcome, Outcome_t::found);
    EXPECT_EQ(window, "😀");
    EXPECT_EQ(origin, 0U);
}

TEST(Vocabulary_window_test, Over_0_1_and_a_run_of_n_zeroes_the_merged_window_is_the_run_and_then_1_at_origin_n)
{
    // The merging decision first reads n copies of 0 from every state, a run whose steps leave the states as they were
    // after the first few, and the rest of the run is not stepped. It gives the n zeroes and then 1, at origin n, and
    // the search gives 1 at origin 0, each certified by the trie chain, up to a run of 256.
    for (const std::size_t run : {2U, 3U, 4U, 5U, 8U, 13U, 64U, 256U})
    {
        const std::vector<std::string> tokens{"0", "1", std::string(run, '0')};

        const auto chain{trie_chain(tokens, tokens)};

        const auto merged{std::string(run, '0') + "1"};

        EXPECT_EQ(answer_of(vocabulary_window(tokens, "01")), std::format("merged {} {}", merged, run)) << run;
        EXPECT_FALSE(miscovering(chain, merged, run)) << run;

        const auto [outcome, window, origin]{shortest_vocabulary_window(tokens, "01")};

        EXPECT_EQ(outcome, Outcome_t::found) << run;
        EXPECT_EQ(window, "1") << run;
        EXPECT_EQ(origin, 0U) << run;
        EXPECT_FALSE(miscovering(chain, window, origin)) << run;
    }
}

TEST(Vocabulary_window_test, Over_257_characters_a_step_on_the_last_is_taken_so_the_sole_token_of_it_is_its_window)
{
    // The characters U+0100 to U+0200 are the symbols 0 to 256 in the alphabet's order, and a word's first step is
    // taken whatever its symbol: the search finds the sole token of the last at its second node, after the start.
    std::string alphabet{};

    for (char32_t character{0x100}; character <= 0x200; ++character)
    {
        const auto lead{static_cast<char>(0xC0U | (character >> 6U))};
        const auto continuation{static_cast<char>(0x80U | (character & 0x3FU))};

        alphabet += lead;
        alphabet += continuation;
    }

    const std::vector<std::string> tokens{"Ȁ"};

    const auto [outcome, window, origin]{shortest_vocabulary_window(tokens, alphabet, 2)};

    EXPECT_EQ(outcome, Outcome_t::found);
    EXPECT_EQ(window, "Ȁ");
    EXPECT_EQ(origin, 0U);
}

TEST(Vocabulary_window_test, Each_node_bound_is_the_smaller_on_a_vocabulary_of_its_own_and_the_search_stays_within_both)
{
    // The 26 letters with aaa: the bound by words is 735 and the bound by longest states 90.
    std::vector<std::string> letters{};

    for (char letter{'a'}; letter <= 'z'; ++letter)
    {
        letters.push_back(std::string{letter});
    }

    letters.push_back("aaa");

    const auto [letter_words, letter_states]{node_bounds_of(letters, 26)};

    EXPECT_EQ(letter_words, 735U);
    EXPECT_EQ(letter_states, 90U);
    EXPECT_EQ(node_bound(letters, 26), 90U);
    EXPECT_EQ(shortest_vocabulary_window(letters, node_bound(letters, 26)).outcome, Outcome_t::found);

    // Every word of three letters over 0 and 1: the bound by words is 49 and the bound by longest states 75.
    const auto words{binary_words(3)};

    const auto [binary_words_bound, binary_states]{node_bounds_of(words, 2)};

    EXPECT_EQ(binary_words_bound, 49U);
    EXPECT_EQ(binary_states, 75U);
    EXPECT_EQ(node_bound(words, 2), 49U);

    // The search meets every one of its 15 nodes and finds no window.
    EXPECT_EQ(shortest_vocabulary_window(words, "01", node_bound(words, 2)).outcome, Outcome_t::none);
    EXPECT_EQ(shortest_vocabulary_window(words, "01", 15).outcome, Outcome_t::none);
    EXPECT_EQ(shortest_vocabulary_window(words, "01", 14).outcome, Outcome_t::budget);
}

TEST(Vocabulary_window_test, Over_ascii_the_overloads_agree_and_over_a_two_byte_letter_the_windows_are_the_byte_windows)
{
    std::mt19937 sequence{0x5EEDU};

    constexpr std::size_t draws{400};

    for (std::size_t draw{0}; draw < draws; ++draw)
    {
        const auto tokens{random_tokens(sequence)};

        std::vector<std::string> wide{};

        for (const auto& token : tokens)
        {
            wide.push_back(widened(token));
        }

        const auto context{joined(tokens)};

        const auto [outcome, window, origin]{shortest_vocabulary_window(tokens, "ab")};
        const auto [byte_outcome, byte_window, byte_origin]{shortest_vocabulary_window(tokens)};

        EXPECT_EQ(byte_outcome, outcome) << context;
        EXPECT_EQ(byte_window, window) << context;
        EXPECT_EQ(byte_origin, origin) << context;

        const auto [wide_outcome, wide_window, wide_origin]{shortest_vocabulary_window(wide, "aé")};

        EXPECT_EQ(wide_outcome, outcome) << context;
        EXPECT_EQ(wide_window, widened(window)) << context;
        EXPECT_EQ(wide_origin, widened(window.substr(0, origin)).size()) << context;

        const auto decided{vocabulary_window(tokens, "ab")};
        const auto wide_decided{vocabulary_window(wide, "aé")};

        // Each field of the answer widened, the origin counted in the bytes of the widened window's prefix.
        const auto expected{[&decided] -> std::string {
            if (const auto* const merged{std::get_if<Merged_window>(&decided)})
            {
                const auto& [merged_window, merged_origin]{*merged};

                const auto before{widened(merged_window.substr(0, merged_origin))};

                return std::format("merged {} {}", widened(merged_window), before.size());
            }

            if (const auto* const pair{std::get_if<Unmerged_pair>(&decided)})
            {
                const auto& [longer, shorter]{*pair};

                return std::format("unmerged {} {}", widened(longer), widened(shorter));
            }

            const auto& [prefix, symbol]{std::get<Failing_step>(decided)};

            return std::format("failing {} {}", widened(prefix), widened(symbol));
        }()};

        EXPECT_EQ(answer_of(wide_decided), expected) << context;

        const auto holds_both{
                std::ranges::any_of(tokens, [](const std::string& token) { return token.contains('a'); }) &&
                std::ranges::any_of(tokens, [](const std::string& token) { return token.contains('b'); })};

        if (holds_both)
        {
            EXPECT_EQ(answer_of(vocabulary_window(tokens)), answer_of(decided)) << context;
        }
    }
}

TEST(Vocabulary_window_test,
     Over_an_alphabet_the_least_window_follows_its_order_so_b_over_ba_and_a_two_byte_letter_before_a)
{
    // Every one-letter window ties for the shortest, and the least in symbol order is the alphabet's first letter.
    const std::vector<std::string> letters{"a", "b"};

    EXPECT_EQ(answer_of(vocabulary_window(letters, "ba")), "merged b 0");

    const auto [outcome, window, origin]{shortest_vocabulary_window(letters, "ba")};

    EXPECT_EQ(outcome, Outcome_t::found);
    EXPECT_EQ(window, "b");
    EXPECT_EQ(origin, 0U);

    const std::vector<std::string> accented{"a", "é"};

    EXPECT_EQ(answer_of(vocabulary_window(accented, "éa")), "merged é 0");

    const auto [accented_outcome, accented_window, accented_origin]{shortest_vocabulary_window(accented, "éa")};

    EXPECT_EQ(accented_outcome, Outcome_t::found);
    EXPECT_EQ(accented_window, "é");
    EXPECT_EQ(accented_origin, 0U);

    // Past the first letter too: over é, aa and aé no one letter is a window, and of the two-letter words éé, the first
    // in the alphabet's order, is one, certified after its first é, two bytes in.
    const std::vector<std::string> later{"é", "aa", "aé"};

    EXPECT_EQ(answer_of(vocabulary_window(later, "éa")), "merged éé 2");

    const auto [later_outcome, later_window, later_origin]{shortest_vocabulary_window(later, "éa")};

    EXPECT_EQ(later_outcome, Outcome_t::found);
    EXPECT_EQ(later_window, "éé");
    EXPECT_EQ(later_origin, 2U);
}

TEST(Vocabulary_window_test, Both_decisions_give_the_reference_answers_on_every_vocabulary_of_the_fixture)
{
    std::ifstream file{std::string{SOURCE_DIR} + "/libs/verifier/tests/data/vocabulary_window_reference.txt"};

    ASSERT_TRUE(file.is_open());

    Fixture_counts counts{};

    std::string alphabet{};

    std::vector<std::string> tokens{};

    std::string universe_line{};

    for (std::string line{}; std::getline(file, line);)
    {
        std::istringstream fields{line};

        std::string kind{};

        if (!(fields >> kind) || kind.starts_with('#') || kind == "census")
        {
            continue;
        }

        if (kind == "binary")
        {
            std::uint64_t mask{};
            std::string shortest{};
            std::string semantic{};
            std::string merged{};

            fields >> mask >> shortest >> semantic >> merged;

            EXPECT_EQ(shortest, semantic) << line;

            expect_vocabulary(words_of_mask(mask), "01", semantic, merged, counts, line);

            ++counts.binaries;

            continue;
        }

        if (kind == "universe")
        {
            fields >> alphabet;

            tokens.clear();

            for (std::string token{}; fields >> token;)
            {
                tokens.push_back(token);
            }

            universe_line = line;

            ++counts.universes;

            continue;
        }

        ASSERT_EQ(kind, "answer") << line;

        std::string semantic{};
        std::string merged{};

        fields >> semantic >> merged;

        expect_vocabulary(tokens, alphabet, semantic, merged, counts, universe_line);
    }

    EXPECT_EQ(counts.binaries, 19383U);
    EXPECT_EQ(counts.universes, 4395U);
    EXPECT_EQ(counts.windows, 23535U);
    EXPECT_EQ(counts.failing, 13280U);
    EXPECT_EQ(counts.unmerged, 202U);
}

TEST(Vocabulary_window_test, Every_two_length_dictionary_up_to_r_3_has_the_census_histogram_and_merges_alike)
{
    std::ifstream file{std::string{SOURCE_DIR} + "/libs/verifier/tests/data/vocabulary_window_reference.txt"};

    ASSERT_TRUE(file.is_open());

    std::size_t censuses{0};

    for (std::string line{}; std::getline(file, line);)
    {
        std::istringstream fields{line};

        std::string kind{};

        if (!(fields >> kind) || kind != "census")
        {
            continue;
        }

        std::size_t r{};
        std::size_t none{};

        fields >> r >> none;

        std::map<std::size_t, std::size_t> expected{};

        for (std::string entry{}; fields >> entry;)
        {
            const auto colon{entry.find(':')};

            expected[std::stoul(entry.substr(0, colon))] = std::stoul(entry.substr(colon + 1));
        }

        std::map<std::size_t, std::size_t> found{};

        std::size_t absent{0};

        const auto masks{std::uint64_t{1} << (std::uint64_t{1} << (r + 1))};

        for (std::uint64_t mask{0}; mask < masks; ++mask)
        {
            const auto tokens{two_length(r, mask)};

            // A budget at the node bound is never spent.
            const auto [outcome, window, origin]{shortest_vocabulary_window(tokens, "01", node_bound(tokens, 2))};

            const auto decided{vocabulary_window(tokens, "01")};

            ASSERT_NE(outcome, Outcome_t::budget) << line << " " << mask;
            EXPECT_FALSE(std::holds_alternative<Failing_step>(decided)) << line << " " << mask;
            EXPECT_EQ(std::holds_alternative<Merged_window>(decided), outcome == Outcome_t::found)
                    << line << " " << mask;

            if (outcome == Outcome_t::none)
            {
                ++absent;

                continue;
            }

            ++found[window.size()];
        }

        EXPECT_EQ(absent, none) << line;
        EXPECT_EQ(found, expected) << line;

        ++censuses;
    }

    EXPECT_EQ(censuses, 3U);
}

TEST(Vocabulary_window_test, The_two_length_family_without_one_long_word_needs_2r_squared_letters_up_to_r_6)
{
    constexpr std::size_t largest{6};

    // miscovering() on the merged window takes seconds past r = 4, 15 s at r = 6.
    constexpr std::size_t largest_merged_checked{4};

    for (std::size_t r{1}; r <= largest; ++r)
    {
        // Every word of r letters and every word of r + 1 letters but 0^(r+1), the first of them; every word over 0 and
        // 1 begins a completely tokenizable input, so every certified window is witnessed.
        auto tokens{binary_words(r)};

        const auto longs{binary_words(r + 1)};

        tokens.insert(tokens.end(), std::next(longs.begin()), longs.end());

        const auto bound{2 * r * r};

        const auto [outcome, window, origin]{shortest_vocabulary_window(tokens, "01")};

        ASSERT_EQ(outcome, Outcome_t::found) << r;
        EXPECT_EQ(window.size(), bound) << r;

        const auto chain{trie_chain(tokens, tokens)};

        EXPECT_FALSE(miscovering(chain, window, origin)) << r;

        // The word 0^k (1^r 0^k)^(r - 1), k = r + 1, certified at its last letter.
        const std::string zeros(r + 1, '0');
        const std::string ones(r, '1');

        auto family{zeros};

        for (std::size_t copy{1}; copy < r; ++copy)
        {
            family += ones + zeros;
        }

        EXPECT_EQ(family.size(), bound) << r;
        EXPECT_FALSE(miscovering(chain, family, bound - 1)) << r;

        const auto decided{vocabulary_window(tokens, "01")};

        ASSERT_TRUE(std::holds_alternative<Merged_window>(decided)) << r;

        const auto& [merged, merged_origin]{std::get<Merged_window>(decided)};

        EXPECT_GE(merged.size(), bound) << r;
        EXPECT_LE(merged.size(), merged_bound(tokens)) << r;

        if (r <= largest_merged_checked)
        {
            EXPECT_FALSE(miscovering(chain, merged, merged_origin)) << r;
        }
    }
}

TEST(Vocabulary_window_test,
     On_every_binary_dictionary_of_tokens_up_to_two_letters_no_shorter_window_holds_at_any_origin)
{
    // The masks of windows.cpp's numbering with every bit below the words of three letters: bits 0 to 5.
    constexpr std::uint64_t masks{1U << 6U};

    constexpr std::size_t longest_absent{4};

    for (std::uint64_t mask{1}; mask < masks; ++mask)
    {
        const auto tokens{words_of_mask(mask)};

        const auto oracle{oracle_of(tokens)};

        // A budget at the node bound is never spent.
        const auto [outcome, window, origin]{shortest_vocabulary_window(tokens, "01", node_bound(tokens, 2))};

        ASSERT_NE(outcome, Outcome_t::budget) << mask;

        const auto shorter{outcome == Outcome_t::found ? window.size() - 1 : longest_absent};

        if (outcome == Outcome_t::found)
        {
            EXPECT_TRUE(is_witnessed_window(oracle, window, origin)) << mask;
        }

        for (std::size_t length{1}; length <= shorter; ++length)
        {
            for (const auto& candidate : binary_words(length))
            {
                for (std::size_t at{0}; at < length; ++at)
                {
                    EXPECT_FALSE(is_witnessed_window(oracle, candidate, at)) << mask << " " << candidate << " " << at;
                }
            }
        }
    }
}

TEST(Vocabulary_window_test, The_cloud_model_certifies_none_of_the_two_length_dictionaries_at_r_2_and_agrees_at_r_1)
{
    for (const std::size_t r : {1U, 2U})
    {
        const auto masks{std::uint64_t{1} << (std::uint64_t{1} << (r + 1))};

        for (std::uint64_t mask{0}; mask < masks; ++mask)
        {
            const auto tokens{two_length(r, mask)};

            const munch::dfa::Simulator simulator{literal_dfa(tokens)};

            const auto [cloud_outcome, cloud_window, cloud_origin]{munch::dfa::shortest_split_window(simulator)};
            const auto [outcome, window, origin]{shortest_vocabulary_window(tokens, "01")};

            if (r == 2)
            {
                EXPECT_EQ(cloud_outcome, Outcome_t::none) << mask;

                continue;
            }

            EXPECT_EQ(cloud_outcome, outcome) << mask;
            EXPECT_EQ(cloud_window.size(), window.size()) << mask;
        }
    }
}
