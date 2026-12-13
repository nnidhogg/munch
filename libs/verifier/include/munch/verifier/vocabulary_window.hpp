#ifndef MUNCH_LIBS_VERIFIER_INCLUDE_MUNCH_VERIFIER_VOCABULARY_WINDOW_HPP
#define MUNCH_LIBS_VERIFIER_INCLUDE_MUNCH_VERIFIER_VOCABULARY_WINDOW_HPP

#include <cstddef>
#include <span>
#include <string>
#include <string_view>
#include <variant>

#include "munch/dfa/split_window.hpp"

namespace munch::verifier
{
/**
 * @brief A certified split window that some completely tokenizable input contains, found by merging the states of the
 *        vocabulary's scanner.
 */
struct Merged_window
{
    /**
     * @brief The window, a completely tokenizable input itself, ending with a token that begins at the origin, where
     *        the token covering its last byte begins at every occurrence.
     */
    std::string window{};

    /**
     * @brief The origin, the byte of the window at which the token covering its last byte begins at every occurrence.
     */
    std::size_t origin{};
};

/**
 * @brief Two token prefixes, the shorter a suffix of the longer, whose scans no continuation brings to one pending
 *        start, or, for an empty vocabulary, two empty prefixes: the proof that no certified split window occurs in a
 *        completely tokenizable input.
 */
struct Unmerged_pair
{
    /**
     * @brief The longer token prefix.
     */
    std::string longer{};

    /**
     * @brief The shorter token prefix, a proper suffix of the longer, or, for an empty vocabulary, empty as it is.
     */
    std::string shorter{};
};

/**
 * @brief A step on which the vocabulary's scanner fails, a token prefix and a symbol: the prefix followed by the symbol
 *        begins no completely tokenizable input, so the scanner can fail and vocabulary_window() does not decide.
 */
struct Failing_step
{
    /**
     * @brief The token prefix, empty when the symbol begins no token.
     */
    std::string prefix{};

    /**
     * @brief The symbol: one byte over the bytes, and a character's UTF-8 bytes over an alphabet of characters.
     */
    std::string symbol{};
};

/**
 * @brief Whether a vocabulary whose scanner never fails has a certified split window that some completely tokenizable
 *        input contains: a window with its origin, the pair of token prefixes that proves there is none, or the step on
 *        which the scanner fails.
 */
using Vocabulary_window = std::variant<Merged_window, Unmerged_pair, Failing_step>;

/**
 * @brief The number of search nodes shortest_vocabulary_window() visits before giving up unless told otherwise.
 */
inline constexpr std::size_t shortest_vocabulary_window_budget{1U << 20U};

/**
 * @brief Decides whether a vocabulary whose scanner never fails has a certified split window that some completely
 *        tokenizable input contains, with a window or the pair of token prefixes that proves there is none.
 *
 * The scan is maximal munch over the tokens, the scan of trie_chain(tokens, tokens): at each token start the longest
 * token that is a prefix of the rest of the input, an input being completely tokenizable when the scan consumes it
 * whole. A certified split window (W, o) promises: in every completely tokenizable input containing W, the token
 * covering the occurrence's final byte begins exactly o bytes into the occurrence. The windows decided here are also
 * witnessed, some completely tokenizable input containing them, so none is certified vacuously. The symbols are the
 * bytes some token holds, ascending.
 *
 * The decision runs on the committed scanner of the tokens' trie. Its states are the token prefixes, N of them with the
 * empty one, for K the longest token's length: a state is the pending token prefix, the text since the last boundary
 * the scanner has committed. A step appends the symbol and, while the text is no token prefix, cuts off its longest
 * token prefix, which is the maximal-munch token on every continuation, and fails when there is none. Each node keeps
 * one fallback, the state its spelling reaches without its longest token prefix, so a step that leaves the trie is the
 * step from the fallback, at most K fallbacks a step. A word W is a window exactly when it brings every state, the
 * failing scans dropped, to one state p whose last byte no continuation covers from elsewhere than its own start and
 * that is no longer than W, the origin being |W| - |p|, which shortest_vocabulary_window() decides for every
 * vocabulary.
 *
 * This function decides when the scanner never fails, that is when every input over the symbols begins a completely
 * tokenizable input: among others when every symbol is a token, as in forward maximum matching over a dictionary that
 * holds every character, for every word of r symbols with any words of r + 1 symbols, and for a maximal prefix code.
 * There a window exists exactly when some word brings every state to one. The decision reads K copies of the least
 * symbol, which leaves at most K states, every two a word and a proper suffix of it, and merges the two longest by a
 * breadth-first search over the pairs of a state and a proper suffix of it, at most (N - 1)(K - 1) of them, the symbols
 * ascending, until one state is left; it then extends that state to a token along its first children. The word read is
 * a Merged_window of at most (N - 1)(K - 1)^2 + 2K - 1 symbols, not necessarily shortest, and a search that exhausts
 * leaves an Unmerged_pair, which no word merges, so that no window exists. With s symbols the check that no step fails
 * takes at most s N steps, reading K symbols from every state at most N K, the searches O(s N K^2) and reading the
 * words found O(N K^3). A nonempty vocabulary whose scanner can fail is refused, since merging is not the criterion
 * there: over the one token abc the states a and ab never merge, yet a is a window at origin 0. The refusal is the
 * first Failing_step, the token prefixes taken by length and then by spelling and the symbols ascending, so the prefix
 * and the symbol spell one of the shortest inputs that begin no completely tokenizable input. Read over the bytes, a
 * vocabulary holding a character beyond ASCII can fail, at a continuation byte, which begins no token, among others;
 * the overload over an alphabet of characters reads no continuation byte alone, and decides such a vocabulary when its
 * scanner over the characters never fails. An empty vocabulary has no window, and the answer is an Unmerged_pair of two
 * empty spellings.
 * @param tokens The tokens, each spelled by its bytes, nonempty and each once.
 * @return A window with its origin, a pair that no word merges, the pair of two empty spellings for an empty
 *         vocabulary, or the scanner's first failing step.
 * @throws std::invalid_argument If a token is empty, the message naming its index, or the tokens hold a spelling twice,
 *         the message naming it quoted, a byte outside printable ASCII written `\xHH` and the quote and the backslash
 *         escaped.
 */
[[nodiscard]] Vocabulary_window vocabulary_window(std::span<const std::string> tokens);

/**
 * @brief Decides whether a vocabulary over an alphabet of characters whose scanner never fails has a certified split
 *        window that some completely tokenizable input contains, as vocabulary_window(tokens) does over the bytes.
 *
 * The alphabet is UTF-8 text, each character once, and every token is a string over it. The symbols are the alphabet's
 * characters, in its order, and the inputs the strings over them, so a character no token holds makes the scanner fail.
 * The decision is the byte overload's, with N and K counted in characters and the window's length bound as well. The
 * window and the pair are spelled in UTF-8 and the origin is in bytes, as every position over the character overloads
 * is. Over the characters U+0000 to U+007F in ascending order, when the alphabet holds exactly the bytes the tokens
 * hold, it returns what vocabulary_window(tokens) returns, to the byte.
 * @param tokens The tokens, each a nonempty string over the alphabet, each once.
 * @param alphabet The alphabet, UTF-8 text whose characters are the symbols, each once.
 * @return A window with its origin, a pair that no word merges, the pair of two empty spellings for an empty
 *         vocabulary, or the scanner's first failing step.
 * @throws std::invalid_argument If the alphabet holds a character twice, a token is empty, the tokens hold a spelling
 *         twice, or a token holds a character outside the alphabet; the message names the index, or the spelling and
 *         the character, each quoted as vocabulary_window(tokens) quotes them.
 */
[[nodiscard]] Vocabulary_window vocabulary_window(std::span<const std::string> tokens, std::string_view alphabet);

/**
 * @brief Finds, by an exact search, a shortest certified split window that some completely tokenizable input contains,
 *        for every finite vocabulary.
 *
 * The scanner, its states and the windows are vocabulary_window()'s, and the answer is exact, not relative to any
 * model: (W, o) is a certified split window that some completely tokenizable input contains exactly when the scanner
 * brings every token prefix through W, the failing scans dropped, to one state p that is forced and no longer than W,
 * with o = |W| - |p|. A state is forced when no continuation covers its last byte from elsewhere than its own start,
 * that is when there is no t with 0 < t < |p| and token c beginning with the last |p| - t symbols of p such that the
 * scan of the first t symbols of p followed by c has a boundary at t. Every token is forced; when every symbol is a
 * token the forced states are the tokens, and in a prefix code every nonempty prefix is forced. The test walks, for
 * each t, the tokens below the node of those last symbols, each path cut off at its first token, since a longer token
 * that shows the state unforced makes the token it extends show it too, and it runs once per state, when the state is
 * first the one state of an image no longer than the window. shortest_split_window() decides over the cloud model,
 * which refuses some windows a greedy scanner allows: over every word of two symbols on {a, b} with every word of three
 * symbols but aaa it certifies no window, where this search finds aaabbaaa at origin 7.
 *
 * The search is breadth first over the pairs of an image and the window's length capped at K, from every state and
 * length zero, the symbols ascending, so that the window returned is the least in symbol order among the shortest, and
 * its exhaustion proves that none exists. Below K symbols there is at most one node per word, and from K symbols on
 * every state of an image is a nonempty suffix of the last K symbols, so an image is its longest state p with some of
 * the c(p) nonempty proper suffixes of p that are token prefixes; with s >= 2 symbols the nodes are at most
 * (s^K - 1)/(s - 1) plus the sum of 2^c(p) over the nonempty token prefixes p, at most (s^K - 1)/(s - 1) + N 2^(K - 1).
 * After a nonempty window every state of an image is a nonempty suffix of a state followed by the window, so below K
 * symbols a longest state p longer than the window ends with the whole window, and p with the window's length, one of
 * |p| - 1 lengths, names the node, and otherwise every state is a suffix of the window, so the image is p with some of
 * those c(p) suffixes, at each of the K - |p| + 1 capped lengths from |p| to K; so with the start the nodes are also at
 * most 1 plus the sum of (|p| - 1) + (K - |p| + 1) 2^c(p) over the nonempty token prefixes p, at most
 * 1 + (N - 1)(K - 1 + 2^(K - 1)) whatever the number of symbols, since c(p) <= |p| - 1 and 2^m >= m + 1. With s >= 2
 * symbols the search meets at most the smaller of the two sums, and neither implies the other: over the 26 letters with
 * aaa the first is 735 and the second 90, and over the eight words of three symbols on {a, b} the first is 49 and the
 * second 75. Both are exponential in K alone, against (n + 2) 2^(n - 1) for shortest_split_window() over n live states.
 * Over two symbols, with every word of r symbols and any words of r + 1 symbols, a shortest window, when one exists,
 * has at most 2r^2 symbols for r up to 3, where the tests decide every such dictionary, and every word of r + 1 symbols
 * but a^(r+1), for a symbol a, gives one of exactly 2r^2 symbols for r up to 6, as the tests check. The budget bounds
 * the nodes visited, as it bounds shortest_split_window()'s, and running out is reported as such, never as an answer. A
 * node holds its image, up to N states below K symbols and at most K from K symbols on, so a caller with little memory
 * to spare on a large vocabulary passes less. A window found is certified and witnessed, where
 * shortest_split_window()'s is certified on the condition that it occurs. An empty vocabulary has no window, and the
 * answer is Outcome::none whatever the budget.
 * @param tokens The tokens, each spelled by its bytes, nonempty and each once.
 * @param budget The most search nodes visited before the search gives up; zero visits none.
 * @return A shortest certified window that some completely tokenizable input contains, with its origin, Outcome::none
 *         when no window of any length is, or Outcome::budget when the search stopped first.
 * @throws std::invalid_argument As for vocabulary_window(tokens).
 */
[[nodiscard]] dfa::Shortest_window shortest_vocabulary_window(
        std::span<const std::string> tokens, std::size_t budget = shortest_vocabulary_window_budget);

/**
 * @brief Finds, by an exact search, a shortest certified split window that some completely tokenizable input contains
 *        over an alphabet of characters, as shortest_vocabulary_window(tokens, budget) does over the bytes.
 *
 * The alphabet, the symbols and the inputs are vocabulary_window(tokens, alphabet)'s, so the shortest window has the
 * fewest characters and is the least among those in the alphabet's order, and the node bound counts characters. The
 * window is spelled in UTF-8 and the origin is in bytes, as every position over the character overloads is. A character
 * no token holds leaves no state, so over the characters U+0000 to U+007F in ascending order, when the alphabet holds
 * every byte the tokens hold, it returns what shortest_vocabulary_window(tokens, budget) returns, to the byte.
 * @param tokens The tokens, each a nonempty string over the alphabet, each once.
 * @param alphabet The alphabet, UTF-8 text whose characters are the symbols, each once.
 * @param budget The most search nodes visited before the search gives up; zero visits none.
 * @return A shortest certified window that some completely tokenizable input contains, with its origin, Outcome::none
 *         when no window of any length is, or Outcome::budget when the search stopped first.
 * @throws std::invalid_argument As for vocabulary_window(tokens, alphabet).
 */
[[nodiscard]] dfa::Shortest_window shortest_vocabulary_window(
        std::span<const std::string> tokens, std::string_view alphabet,
        std::size_t budget = shortest_vocabulary_window_budget);

} // namespace munch::verifier

#endif // MUNCH_LIBS_VERIFIER_INCLUDE_MUNCH_VERIFIER_VOCABULARY_WINDOW_HPP
