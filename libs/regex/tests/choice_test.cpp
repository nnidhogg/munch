#include "munch/regex/choice.hpp"

#include <gtest/gtest.h>

#include <algorithm>
#include <optional>
#include <stdexcept>
#include <tuple>

#include "munch/nfa/simulator.hpp"
#include "munch/regex/regex.hpp"

using namespace munch::nfa;
using namespace munch::regex;

/**
 * @brief A match the NFA simulator reports.
 */
using Match_t = Simulator::Match;

/**
 * @brief The match of a scan that matched nothing.
 */
const Match_t no_match{.token = std::nullopt, .length = 0};

TEST(Choice_test, A_choice_of_two_bytes_matches_either)
{
    const auto a{text('a')};
    const auto b{text('b')};

    const auto regex{choice(a, b)};

    const Token token{1, 1};

    const auto nfa{to_nfa(regex).set_accept_token(token).build()};

    EXPECT_EQ(Simulator::run(nfa, "a"), (Match_t{.token = token, .length = 1}));
    EXPECT_EQ(Simulator::run(nfa, "b"), (Match_t{.token = token, .length = 1}));
    EXPECT_EQ(Simulator::run(nfa, "ab"), (Match_t{.token = token, .length = 1}));

    EXPECT_EQ(Simulator::run(nfa, ""), no_match);
    EXPECT_EQ(Simulator::run(nfa, "c"), no_match);
}

TEST(Choice_test, A_choice_of_three_texts_matches_each_whole)
{
    const auto a{text('a')};
    const auto bc{text("bc")};
    const auto def{text("def")};

    const auto regex{choice(a, bc, def)};

    const Token token{2, 1};

    const auto nfa{to_nfa(regex).set_accept_token(token).build()};

    EXPECT_EQ(Simulator::run(nfa, "a"), (Match_t{.token = token, .length = 1}));
    EXPECT_EQ(Simulator::run(nfa, "bc"), (Match_t{.token = token, .length = 2}));
    EXPECT_EQ(Simulator::run(nfa, "def"), (Match_t{.token = token, .length = 3}));

    EXPECT_EQ(Simulator::run(nfa, ""), no_match);
    EXPECT_EQ(Simulator::run(nfa, "b"), no_match);
    EXPECT_EQ(Simulator::run(nfa, "de"), no_match);
}

TEST(Choice_test, A_choice_of_texts_lowers_to_a_trie_with_one_state_per_distinct_prefix)
{
    const auto regex{choice(text("int"), text("if"), text("in"))};

    const Token token{3, 1};

    const auto nfa{to_nfa(regex).set_accept_token(token).build()};

    // The prefixes "", "i", "in", "int" and "if", one byte each from the one before, and no epsilon transition.
    const auto& transitions{nfa.transitions()};

    const auto by_symbol{[](const Nfa::Transitions_t::value_type& entry) {
        const auto& [key, targets]{entry};

        const auto& [state, label]{key};

        return label.is_symbol() && targets.size() == 1;
    }};

    EXPECT_EQ(transitions.size(), 4U);
    EXPECT_TRUE(std::ranges::all_of(transitions, by_symbol));
    EXPECT_EQ(nfa.accept_states().size(), 3U);

    EXPECT_EQ(Simulator::run(nfa, "int"), (Match_t{.token = token, .length = 3}));
    EXPECT_EQ(Simulator::run(nfa, "if"), (Match_t{.token = token, .length = 2}));
    EXPECT_EQ(Simulator::run(nfa, "inx"), (Match_t{.token = token, .length = 2}));

    EXPECT_EQ(Simulator::run(nfa, "i"), no_match);
}

TEST(Choice_test, A_choice_of_texts_keys_each_trie_child_by_its_parent_so_abx_and_cby_never_spell_aby)
{
    const auto regex{choice(text("abx"), text("cby"))};

    const Token token{4, 1};

    const auto nfa{to_nfa(regex).set_accept_token(token).build()};

    // The two texts share no prefix, so each b leads from its own first byte to a state of its own.
    EXPECT_EQ(Simulator::run(nfa, "abx"), (Match_t{.token = token, .length = 3}));
    EXPECT_EQ(Simulator::run(nfa, "cby"), (Match_t{.token = token, .length = 3}));

    EXPECT_EQ(Simulator::run(nfa, "aby"), no_match);
    EXPECT_EQ(Simulator::run(nfa, "cbx"), no_match);
}

TEST(Choice_test, A_choice_of_texts_holding_the_empty_text_accepts_at_the_trie_root)
{
    const auto texts{choice(text(""), text("a"), text("a"))};

    const Token token{5, 1};

    const auto trie{to_nfa(texts).set_accept_token(token).build()};

    // The prefixes "" and "a", both accepting: the empty text ends at the trie's root, and both copies of a end at one
    // state. The one transition leads from the root on a to that state alone, with no epsilon transition beside it.
    const auto root{trie.init_state()};

    ASSERT_EQ(trie.transitions().size(), 1U);

    const auto& [key, targets]{*trie.transitions().begin()};

    EXPECT_EQ(key, (Nfa::Key_t{root, Label{'a'}}));
    ASSERT_EQ(targets.size(), 1U);
    EXPECT_FALSE(targets.contains(root));
    EXPECT_TRUE(trie.accept_states().contains(*targets.begin()));
    EXPECT_EQ(trie.accept_states().size(), 2U);
    EXPECT_TRUE(trie.accept_states().contains(root));

    const auto regex{concat(texts, text("b"))};

    const auto nfa{to_nfa(regex).set_accept_token(token).build()};

    EXPECT_EQ(Simulator::run(nfa, "b"), (Match_t{.token = token, .length = 1}));
    EXPECT_EQ(Simulator::run(nfa, "ab"), (Match_t{.token = token, .length = 2}));

    EXPECT_EQ(Simulator::run(nfa, "aab"), no_match);
}

TEST(Choice_test, A_choice_of_nothing_throws)
{
    EXPECT_THROW(std::ignore = to_nfa(Choice{.regexes = {}}), std::invalid_argument);
}
