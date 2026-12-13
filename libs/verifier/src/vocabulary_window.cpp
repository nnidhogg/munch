#include "munch/verifier/vocabulary_window.hpp"

#include <algorithm>
#include <array>
#include <boost/container_hash/hash.hpp>
#include <cstddef>
#include <format>
#include <map>
#include <numeric>
#include <optional>
#include <ranges>
#include <span>
#include <stdexcept>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <variant>
#include <vector>

namespace munch::verifier
{
namespace
{
/**
 * @brief A node of the tokens' trie, a token prefix and a state of the scanner, by its index; the root, the empty
 *        prefix, is zero.
 */
using Node_t = std::size_t;

/**
 * @brief A symbol of the alphabet, by its place in it.
 */
using Symbol_t = std::size_t;

/**
 * @brief A pair of scanner states, the longer first.
 */
using Pair_t = std::pair<Node_t, Node_t>;

/**
 * @brief The root of the trie, the empty prefix.
 */
constexpr Node_t root{0};

/**
 * @brief The number of bytes.
 */
constexpr std::size_t byte_count{256};

/**
 * @brief Returns a spelling as a refusal quotes it: a printable ASCII byte as itself, the quote and the backslash
 *        escaped, and every other byte as `\xHH`, so that a NUL in a spelling cannot cut the message short.
 * @param spelling The spelling.
 * @return The spelling, quoted.
 */
[[nodiscard]] std::string quoted(const std::string_view spelling)
{
    constexpr unsigned char first_printable{0x20};
    constexpr unsigned char last_printable{0x7E};

    std::string out{'"'};

    for (const auto byte : spelling)
    {
        const auto value{static_cast<unsigned char>(byte)};

        const auto printable{value >= first_printable && value <= last_printable};

        if (byte == '"' || byte == '\\')
        {
            out += std::format(R"(\{})", byte);
        }
        else if (printable)
        {
            out += byte;
        }
        else
        {
            out += std::format(R"(\x{:02X})", value);
        }
    }

    out += '"';

    return out;
}

/**
 * @brief Returns the bytes of each token, each spelled by itself: the tokens read as strings of byte symbols.
 * @param tokens The tokens.
 * @return The bytes of each token, in order.
 */
[[nodiscard]] std::vector<std::vector<std::string>> bytes_of(const std::span<const std::string> tokens)
{
    std::vector<std::vector<std::string>> words{};

    for (const auto& token : tokens)
    {
        auto& bytes{words.emplace_back()};

        for (const auto byte : token)
        {
            bytes.emplace_back(1, byte);
        }
    }

    return words;
}

/**
 * @brief Returns the bytes some token holds, ascending, each spelled by itself: the symbols over the bytes.
 * @param tokens The tokens.
 * @return The bytes' spellings.
 */
[[nodiscard]] std::vector<std::string> bytes_held(const std::span<const std::string> tokens)
{
    std::vector held(byte_count, false);

    for (const auto& token : tokens)
    {
        for (const auto byte : token)
        {
            held[static_cast<unsigned char>(byte)] = true;
        }
    }

    std::vector<std::string> symbols{};

    for (std::size_t byte{0}; byte < byte_count; ++byte)
    {
        if (!held[byte])
        {
            continue;
        }

        const std::string spelling{static_cast<char>(byte)};

        symbols.push_back(spelling);
    }

    return symbols;
}

/**
 * @brief Returns the characters of a text, each spelled by its bytes: the text split before every byte that is not a
 *        UTF-8 continuation byte.
 * @param text The text.
 * @return The characters, in order.
 */
[[nodiscard]] std::vector<std::string> characters_of(const std::string_view text)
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
 * @brief Returns the characters of an alphabet given as UTF-8 text, the symbols over it in its order.
 * @param alphabet The alphabet.
 * @return The characters, in order.
 * @throws std::invalid_argument If the alphabet holds a character twice.
 */
[[nodiscard]] std::vector<std::string> alphabet_characters(const std::string_view alphabet)
{
    auto characters{characters_of(alphabet)};

    std::unordered_set<std::string_view> seen{};

    for (const auto& character : characters)
    {
        const auto [entry, inserted]{seen.insert(character)};

        if (!inserted)
        {
            throw std::invalid_argument{
                    std::format("vocabulary_window: the alphabet carries {} twice", quoted(character))};
        }
    }

    return characters;
}

/**
 * @brief Returns the characters of each token: the tokens read as strings of character symbols.
 * @param tokens The tokens.
 * @return The characters of each token, in order.
 */
[[nodiscard]] std::vector<std::vector<std::string>> characters_of_each(const std::span<const std::string> tokens)
{
    std::vector<std::vector<std::string>> words{};

    for (const auto& token : tokens)
    {
        words.push_back(characters_of(token));
    }

    return words;
}

/**
 * @brief The committed scanner of a finite vocabulary over its trie: maximal munch with the pending token prefix, the
 *        text since the last boundary the scanner has committed, as its state.
 *
 * The states are the token prefixes, the nodes of the trie. A step from a state on a symbol moves to the child when
 * there is one, and otherwise cuts the state's longest token prefix off the state followed by the symbol, again until
 * what is left is a node, and fails when at some point no token is a prefix: a token cut this way is the maximal-munch
 * token on every continuation, since every token that could begin there is a prefix of the text. Each nonempty node
 * keeps its fallback, the state its spelling reaches from the root without its longest token prefix, so a step that
 * leaves the trie is the step from the fallback; the fallbacks are set breadth first, the fallback of a node being the
 * root when the node is a token and otherwise the step from its parent's fallback on its last symbol.
 */
class Scanner
{
public:
    /**
     * @brief Builds the trie of the tokens over the symbols, then the fallbacks breadth first.
     * @param tokens The tokens, each spelled by its bytes.
     * @param words Each token's symbols, each spelled by its bytes, in the tokens' order.
     * @param symbols The alphabet's symbols, each spelled by its bytes, in their order.
     * @throws std::invalid_argument If a token is empty, holds a symbol outside the alphabet, or the tokens hold a
     *         spelling twice.
     */
    Scanner(std::span<const std::string> tokens, std::span<const std::vector<std::string>> words,
            std::vector<std::string> symbols);

    /**
     * @brief Returns the number of states, N, the root included.
     * @return N.
     */
    [[nodiscard]] std::size_t size() const noexcept;

    /**
     * @brief Returns the number of symbols, s.
     * @return s.
     */
    [[nodiscard]] std::size_t symbol_count() const noexcept;

    /**
     * @brief Returns the length of the longest token in symbols, K.
     * @return K, zero for a vocabulary with no token.
     */
    [[nodiscard]] std::size_t longest() const noexcept;

    /**
     * @brief Returns the first step on which the scanner fails, the nodes taken in the order of their length and then
     *        of their spelling in symbol order, and the symbols ascending.
     * @return The node's spelling and the symbol's, or std::nullopt when the scanner never fails.
     */
    [[nodiscard]] std::optional<Failing_step> failing_step() const;

    /**
     * @brief Returns the state the scanner enters from a state on a symbol: the child when there is one, and otherwise
     *        the step from the state's fallback, the step failing at the root or at a node with no fallback.
     * @param node The state.
     * @param symbol The symbol.
     * @return The state entered, or std::nullopt when the step fails.
     */
    [[nodiscard]] std::optional<Node_t> step(Node_t node, Symbol_t symbol) const;

    /**
     * @brief Returns the image of a set of states under a word: the state each enters, the failing scans dropped.
     *
     * The image of a set under a symbol depends on the set alone, so a step that leaves the states as they were, in
     * their order, leaves them so on every remaining step in that run, and the rest of the run is not stepped; the
     * states given need not be ascending, as every image is, so the first step can keep the set and change its order.
     * @param states The states.
     * @param word The word, as symbols.
     * @return The states entered, ascending and each once.
     */
    [[nodiscard]] std::vector<Node_t> image(std::span<const Node_t> states, std::span<const Symbol_t> word) const;

    /**
     * @brief Returns the length of a state in symbols.
     * @param node The state.
     * @return Its length.
     */
    [[nodiscard]] std::size_t length(Node_t node) const;

    /**
     * @brief Returns the spelling of a state in bytes.
     * @param node The state.
     * @return Its spelling.
     */
    [[nodiscard]] const std::string& spelling(Node_t node) const;

    /**
     * @brief Returns the spelling of a word in bytes, each symbol's spelling in turn.
     * @param word The word, as symbols.
     * @return Its spelling.
     */
    [[nodiscard]] std::string spell(std::span<const Symbol_t> word) const;

    /**
     * @brief Returns whether a state is a token.
     * @param node The state.
     * @return True when the state's spelling is a token.
     */
    [[nodiscard]] bool is_token(Node_t node) const;

    /**
     * @brief Returns the least symbol with a child of a state, and that child.
     * @param node The state, a nonempty prefix that is no token, or any node with a child.
     * @return The symbol and the child.
     */
    [[nodiscard]] std::pair<Symbol_t, Node_t> first_child(Node_t node) const;

    /**
     * @brief Returns whether a nonempty state is forced: whether no continuation that completes its spelling covers its
     *        last symbol from elsewhere than the state's start.
     *
     * A state p is not forced exactly when there are t with 0 < t < |p| and a token c beginning with the last |p| - t
     * symbols of p such that the scan of the first t symbols of p followed by c has a boundary at t. The tokens c are
     * those below the node of the last |p| - t symbols, and only the first token on each path below it is tried: a
     * longer token extending it that passes makes it pass, since the shorter text has the same longest token prefix at
     * every boundary before t. A token is forced without a test.
     * @param node The state, nonempty.
     * @return True when the state is forced.
     */
    [[nodiscard]] bool is_forced(Node_t node) const;

private:
    /**
     * @brief A node of the trie: a token prefix with its children, its parent, its fallback and its spelling.
     */
    struct Node
    {
        /**
         * @brief The children, by the symbol read to each.
         */
        std::map<Symbol_t, Node_t> children{};

        /**
         * @brief The parent, the root's own for the root.
         */
        Node_t parent{root};

        /**
         * @brief The symbol read from the parent, zero for the root.
         */
        Symbol_t symbol{};

        /**
         * @brief The state the node's spelling reaches from the root without its longest token prefix, none when it has
         *        no token prefix or that run fails, and none for the root.
         */
        std::optional<Node_t> fallback{};

        /**
         * @brief The node's spelling in bytes.
         */
        std::string spelling{};

        /**
         * @brief The node's length in symbols.
         */
        std::size_t length{};

        /**
         * @brief Whether the node's spelling is a token.
         */
        bool token{false};
    };

    /**
     * @brief Adds a token to the trie, a node per symbol of it past the nodes already there.
     * @param index The token's index among the tokens.
     * @param token The token's spelling.
     * @param word The token's symbols, each spelled by its bytes.
     * @param index_of The place of each symbol of the alphabet, by its spelling.
     * @throws std::invalid_argument If the token is empty, holds a symbol outside the alphabet, or is a token already.
     */
    void add_token(
            std::size_t index, std::string_view token, std::span<const std::string> word,
            const std::unordered_map<std::string, Symbol_t>& index_of);

    /**
     * @brief Sets the order of the nodes breadth first from the root, the children by ascending symbol, which is the
     *        order of their length and then of their spelling in symbol order.
     */
    void order_breadth_first();

    /**
     * @brief Sets every node's fallback in breadth-first order, each from its parent's, which is shorter.
     */
    void link_fallbacks();

    /**
     * @brief Returns the child of a node on a symbol.
     * @param node The node.
     * @param symbol The symbol.
     * @return The child, or std::nullopt when the node has none on the symbol.
     */
    [[nodiscard]] std::optional<Node_t> child(Node_t node, Symbol_t symbol) const;

    /**
     * @brief Returns the symbols of a node's spelling, from the root.
     * @param node The node.
     * @return The symbols.
     */
    [[nodiscard]] std::vector<Symbol_t> path_of(Node_t node) const;

    /**
     * @brief Returns the node a word spells from the root.
     * @param word The word, as symbols.
     * @return The node, or std::nullopt when the word is no token prefix.
     */
    [[nodiscard]] std::optional<Node_t> node_of(std::span<const Symbol_t> word) const;

    /**
     * @brief Returns whether the maximal-munch scan of a text has a boundary at a position, every token before it
     *        ending at or before it.
     * @param text The text, as symbols.
     * @param position The position, at most the text's length.
     * @return True when the scan reaches the position as a boundary.
     */
    [[nodiscard]] bool has_boundary_at(std::span<const Symbol_t> text, std::size_t position) const;

    /**
     * @brief Returns the length of the longest token that is a prefix of a text.
     * @param text The text, as symbols.
     * @return The length, zero when no token is a prefix.
     */
    [[nodiscard]] std::size_t longest_token_prefix(std::span<const Symbol_t> text) const;

    /**
     * @brief The alphabet's symbols, each spelled by its bytes, in their order.
     */
    std::vector<std::string> symbols_{};

    /**
     * @brief The nodes, the root first.
     */
    std::vector<Node> nodes_{};

    /**
     * @brief The nodes in breadth-first order, the root first.
     */
    std::vector<Node_t> breadth_first_{};

    /**
     * @brief The length of the longest token in symbols.
     */
    std::size_t longest_{0};
};

Scanner::Scanner(
        const std::span<const std::string> tokens, const std::span<const std::vector<std::string>> words,
        std::vector<std::string> symbols)
    : symbols_{std::move(symbols)}, nodes_{Node{}}
{
    std::unordered_map<std::string, Symbol_t> index_of{};

    for (Symbol_t symbol{0}; symbol < symbols_.size(); ++symbol)
    {
        index_of.try_emplace(symbols_[symbol], symbol);
    }

    for (std::size_t index{0}; index < tokens.size(); ++index)
    {
        add_token(index, tokens[index], words[index], index_of);
    }

    order_breadth_first();

    link_fallbacks();
}

void Scanner::add_token(
        const std::size_t index, const std::string_view token, const std::span<const std::string> word,
        const std::unordered_map<std::string, Symbol_t>& index_of)
{
    if (token.empty())
    {
        throw std::invalid_argument{std::format("vocabulary_window: the token at index {} is empty", index)};
    }

    Node_t node{root};

    for (const auto& spelled : word)
    {
        const auto found{index_of.find(spelled)};

        if (found == index_of.cend())
        {
            throw std::invalid_argument{std::format(
                    "vocabulary_window: the token {} holds {}, which the alphabet does not carry", quoted(token),
                    quoted(spelled))};
        }

        const auto& [spelling, symbol]{*found};

        const auto [edge, inserted]{nodes_[node].children.try_emplace(symbol, nodes_.size())};

        // The child copied out before a new node can move the map it sits in.
        const auto [label, next]{*edge};

        if (inserted)
        {
            auto grown{nodes_[node].spelling + spelling};

            const auto length{nodes_[node].length + 1};

            nodes_.push_back(
                    {.children = {},
                     .parent = node,
                     .symbol = symbol,
                     .fallback = std::nullopt,
                     .spelling = std::move(grown),
                     .length = length,
                     .token = false});
        }

        node = next;
    }

    if (nodes_[node].token)
    {
        throw std::invalid_argument{std::format("vocabulary_window: the tokens carry {} twice", quoted(token))};
    }

    nodes_[node].token = true;

    longest_ = std::max(longest_, nodes_[node].length);
}

void Scanner::order_breadth_first()
{
    breadth_first_.push_back(root);

    for (std::size_t at{0}; at < breadth_first_.size(); ++at)
    {
        for (const auto& [symbol, next] : nodes_[breadth_first_[at]].children)
        {
            breadth_first_.push_back(next);
        }
    }
}

void Scanner::link_fallbacks()
{
    for (const auto node : breadth_first_ | std::views::drop(1))
    {
        auto& [children, parent, symbol, fallback, spelling, length, token]{nodes_[node]};

        if (token)
        {
            fallback = root;

            continue;
        }

        const auto& above{nodes_[parent].fallback};

        if (parent == root || !above)
        {
            continue;
        }

        fallback = step(*above, symbol);
    }
}

std::size_t Scanner::size() const noexcept
{
    return nodes_.size();
}

std::size_t Scanner::symbol_count() const noexcept
{
    return symbols_.size();
}

std::size_t Scanner::longest() const noexcept
{
    return longest_;
}

std::optional<Failing_step> Scanner::failing_step() const
{
    for (const auto node : breadth_first_)
    {
        for (Symbol_t symbol{0}; symbol < symbols_.size(); ++symbol)
        {
            if (step(node, symbol))
            {
                continue;
            }

            return Failing_step{.prefix = nodes_[node].spelling, .symbol = symbols_[symbol]};
        }
    }

    return std::nullopt;
}

std::optional<Node_t> Scanner::step(const Node_t node, const Symbol_t symbol) const
{
    for (auto at{node};;)
    {
        if (const auto next{child(at, symbol)})
        {
            return next;
        }

        const auto& fallback{nodes_[at].fallback};

        if (at == root || !fallback)
        {
            return std::nullopt;
        }

        at = *fallback;
    }
}

std::optional<Node_t> Scanner::child(const Node_t node, const Symbol_t symbol) const
{
    const auto& children{nodes_[node].children};

    const auto found{children.find(symbol)};

    if (found == children.cend())
    {
        return std::nullopt;
    }

    const auto& [label, next]{*found};

    return next;
}

std::vector<Node_t> Scanner::image(const std::span<const Node_t> states, const std::span<const Symbol_t> word) const
{
    std::vector<Node_t> entered{states.begin(), states.end()};

    // The symbol of the last step taken, when that step left the states as they were.
    std::optional<Symbol_t> settled{};

    for (const auto symbol : word)
    {
        if (settled == symbol)
        {
            continue;
        }

        std::vector<Node_t> next{};

        for (const auto state : entered)
        {
            if (const auto stepped{step(state, symbol)})
            {
                next.push_back(*stepped);
            }
        }

        std::ranges::sort(next);

        const auto repeated{std::ranges::unique(next)};

        next.erase(repeated.begin(), repeated.end());

        settled = next == entered ? std::optional{symbol} : std::nullopt;

        entered = std::move(next);
    }

    return entered;
}

std::size_t Scanner::length(const Node_t node) const
{
    return nodes_[node].length;
}

const std::string& Scanner::spelling(const Node_t node) const
{
    return nodes_[node].spelling;
}

std::string Scanner::spell(const std::span<const Symbol_t> word) const
{
    std::string spelled{};

    for (const auto symbol : word)
    {
        spelled += symbols_[symbol];
    }

    return spelled;
}

bool Scanner::is_token(const Node_t node) const
{
    return nodes_[node].token;
}

std::pair<Symbol_t, Node_t> Scanner::first_child(const Node_t node) const
{
    const auto& [symbol, next]{*nodes_[node].children.cbegin()};

    return {symbol, next};
}

bool Scanner::is_forced(const Node_t node) const
{
    if (nodes_[node].token)
    {
        return true;
    }

    const auto path{path_of(node)};

    for (std::size_t t{1}; t < path.size(); ++t)
    {
        const auto last{std::span{path}.subspan(t)};

        const auto tail{node_of(last)};

        if (!tail)
        {
            continue;
        }

        const std::span head{path.data(), t};

        std::vector below{*tail};

        while (!below.empty())
        {
            const auto at{below.back()};

            below.pop_back();

            if (!nodes_[at].token)
            {
                for (const auto& [symbol, next] : nodes_[at].children)
                {
                    below.push_back(next);
                }

                continue;
            }

            auto text{path_of(at)};

            text.insert(text.begin(), head.begin(), head.end());

            if (has_boundary_at(text, t))
            {
                return false;
            }
        }
    }

    return true;
}

std::vector<Symbol_t> Scanner::path_of(const Node_t node) const
{
    std::vector<Symbol_t> path{};

    for (auto at{node}; at != root; at = nodes_[at].parent)
    {
        path.push_back(nodes_[at].symbol);
    }

    std::ranges::reverse(path);

    return path;
}

std::optional<Node_t> Scanner::node_of(const std::span<const Symbol_t> word) const
{
    Node_t node{root};

    for (const auto symbol : word)
    {
        const auto next{child(node, symbol)};

        if (!next)
        {
            return std::nullopt;
        }

        node = *next;
    }

    return node;
}

bool Scanner::has_boundary_at(const std::span<const Symbol_t> text, const std::size_t position) const
{
    std::size_t at{0};

    while (at < position)
    {
        const auto taken{longest_token_prefix(text.subspan(at))};

        if (taken == 0 || at + taken > position)
        {
            return false;
        }

        at += taken;
    }

    return true;
}

std::size_t Scanner::longest_token_prefix(const std::span<const Symbol_t> text) const
{
    std::size_t longest{0};

    Node_t node{root};

    for (std::size_t read{0}; read < text.size(); ++read)
    {
        const auto next{child(node, text[read])};

        if (!next)
        {
            break;
        }

        node = *next;

        if (nodes_[node].token)
        {
            longest = read + 1;
        }
    }

    return longest;
}

/**
 * @brief Returns every state of a scanner, the root first.
 * @param scanner The scanner.
 * @return The states, ascending.
 */
[[nodiscard]] std::vector<Node_t> every_state(const Scanner& scanner)
{
    std::vector<Node_t> states(scanner.size());

    std::ranges::iota(states, Node_t{0});

    return states;
}

/**
 * @brief How a breadth-first search reached a node or a pair: the one it was reached from and the symbol read.
 */
struct Reached
{
    /**
     * @brief The number of the node or the pair it was reached from.
     */
    std::size_t parent{};

    /**
     * @brief The symbol read.
     */
    Symbol_t symbol{};
};

/**
 * @brief Searches breadth first from a nested pair of states, the symbols ascending, for a shortest word that brings
 *        both to one state; the pairs it meets are nested too, the shorter a proper suffix of the longer.
 * @param scanner The scanner, which never fails.
 * @param pair The pair, the longer first.
 * @return The word, or std::nullopt when the search exhausts and no word merges the pair.
 */
[[nodiscard]] std::optional<std::vector<Symbol_t>> merging_word(const Scanner& scanner, const Pair_t& pair)
{
    // The pairs reached, in the order reached, which is also the queue, with each one's parent and the symbol read.
    std::vector<Pair_t> pairs{pair};

    std::vector<Reached> reached{{.parent = 0, .symbol = 0}};

    std::unordered_set<Pair_t, boost::hash<Pair_t>> seen{pair};

    const auto word_to{[&reached](const std::size_t last, const Symbol_t symbol) {
        std::vector<Symbol_t> word{symbol};

        for (auto walk{last}; walk != 0;)
        {
            const auto [parent, read]{reached[walk]};

            word.push_back(read);

            walk = parent;
        }

        std::ranges::reverse(word);

        return word;
    }};

    for (std::size_t at{0}; at < pairs.size(); ++at)
    {
        // Copied, since the list of pairs grows below.
        const auto [longer, shorter]{pairs[at]};

        for (Symbol_t symbol{0}; symbol < scanner.symbol_count(); ++symbol)
        {
            const auto first{scanner.step(longer, symbol).value()};
            const auto second{scanner.step(shorter, symbol).value()};

            if (first == second)
            {
                return word_to(at, symbol);
            }

            const auto ordered{scanner.length(first) > scanner.length(second)};

            const auto next{ordered ? Pair_t{first, second} : Pair_t{second, first}};

            const auto [entry, inserted]{seen.insert(next)};

            if (!inserted)
            {
                continue;
            }

            pairs.push_back(next);
            reached.push_back({.parent = at, .symbol = symbol});
        }
    }

    return std::nullopt;
}

/**
 * @brief Decides a window of a scanner that never fails by merging nested pairs: K copies of the least symbol, then a
 *        merging word for the two longest states while two remain, then the first children down to a token.
 * @param scanner The scanner, of a nonempty vocabulary, which never fails.
 * @return The window with its origin, or the pair no word merges.
 */
[[nodiscard]] Vocabulary_window merged_window(const Scanner& scanner)
{
    std::vector word(scanner.longest(), Symbol_t{0});

    const auto states{every_state(scanner)};

    auto left{scanner.image(states, word)};

    const auto by_length{[&scanner](const Node_t state) { return scanner.length(state); }};

    while (left.size() > 1)
    {
        std::ranges::sort(left, std::ranges::greater{}, by_length);

        const Pair_t pair{left[0], left[1]};

        const auto merging{merging_word(scanner, pair)};

        if (!merging)
        {
            const auto& [longer, shorter]{pair};

            return Unmerged_pair{.longer = scanner.spelling(longer), .shorter = scanner.spelling(shorter)};
        }

        word.insert(word.end(), merging->begin(), merging->end());

        left = scanner.image(left, *merging);
    }

    auto state{left.front()};

    while (!scanner.is_token(state))
    {
        const auto [symbol, next]{scanner.first_child(state)};

        word.push_back(symbol);

        state = next;
    }

    auto window{scanner.spell(word)};

    const auto origin{window.size() - scanner.spelling(state).size()};

    return Merged_window{.window = std::move(window), .origin = origin};
}

/**
 * @brief Decides vocabulary_window() on a vocabulary's scanner: the pair of two empty spellings for an empty
 *        vocabulary, the first failing step for a scanner that can fail, and otherwise the merged window or the pair.
 * @param scanner The scanner.
 * @return The answer.
 */
[[nodiscard]] Vocabulary_window window_of(const Scanner& scanner)
{
    if (scanner.size() == 1)
    {
        return Unmerged_pair{.longer = {}, .shorter = {}};
    }

    if (auto failing{scanner.failing_step()})
    {
        return std::move(*failing);
    }

    return merged_window(scanner);
}

/**
 * @brief A node of the shortest-window search: the image of every state under the window read so far, the failing scans
 *        dropped, and the window's length capped at K.
 */
struct Search_node
{
    /**
     * @brief Equal when the images and the capped lengths match.
     */
    bool operator==(const Search_node&) const = default;

    /**
     * @brief The image, ascending and each state once.
     */
    std::vector<Node_t> image{};

    /**
     * @brief The window's length in symbols, capped at K.
     */
    std::size_t length{};
};

/**
 * @brief Hashes a node for the set of nodes already reached.
 */
struct Node_hash
{
    /**
     * @brief Combines the hashes of the image and of the capped length.
     * @param node The node hashed.
     * @return Its hash.
     */
    std::size_t operator()(const Search_node& node) const noexcept
    {
        auto seed{boost::hash_range(node.image.cbegin(), node.image.cend())};

        boost::hash_combine(seed, node.length);

        return seed;
    }
};

/**
 * @brief Hashes a reached node by its number, or a node by value, alike, so the set of reached nodes holds numbers and
 *        is searched by a node's value before that node has a number.
 */
struct Number_hash
{
    /**
     * @brief Admits lookups by a node's value beside lookups by number.
     */
    using is_transparent = void;

    /**
     * @brief Returns the hash of the node with this number.
     * @param number The node's number.
     * @return The hash of the node it names.
     */
    std::size_t operator()(const std::size_t number) const noexcept { return Node_hash{}(nodes[number]); }

    /**
     * @brief Returns the hash of a node by value.
     * @param node The node.
     * @return Its hash.
     */
    std::size_t operator()(const Search_node& node) const noexcept { return Node_hash{}(node); }

    /**
     * @brief The nodes reached, numbered by position.
     */
    const std::vector<Search_node>& nodes;
};

/**
 * @brief Compares reached nodes by number with each other and with a node by value.
 */
struct Number_equal
{
    /**
     * @brief Admits comparisons with a node's value beside comparisons of numbers.
     */
    using is_transparent = void;

    /**
     * @brief Returns whether the nodes with these numbers are equal.
     * @param left The first node's number.
     * @param right The second node's number.
     * @return True when the nodes they name are equal.
     */
    bool operator()(const std::size_t left, const std::size_t right) const { return nodes[left] == nodes[right]; }

    /**
     * @brief Returns whether the node with this number equals a node by value.
     * @param number The reached node's number.
     * @param node The node by value.
     * @return True when they are equal.
     */
    bool operator()(const std::size_t number, const Search_node& node) const { return nodes[number] == node; }

    /**
     * @brief Returns whether a node by value equals the node with this number.
     * @param node The node by value.
     * @param number The reached node's number.
     * @return True when they are equal.
     */
    bool operator()(const Search_node& node, const std::size_t number) const { return node == nodes[number]; }

    /**
     * @brief The nodes reached, numbered by position.
     */
    const std::vector<Search_node>& nodes;
};

/**
 * @brief Searches breadth first over the pairs of an image and the window's capped length for a shortest window, the
 *        first node whose image is one forced state no longer than the window.
 * @param scanner The scanner, of a nonempty vocabulary.
 * @param budget The most search nodes visited before the search gives up; zero visits none.
 * @return The shortest window with its origin, Outcome::none on exhaustion, or Outcome::budget.
 */
[[nodiscard]] dfa::Shortest_window shortest_window_of(const Scanner& scanner, const std::size_t budget)
{
    if (budget == 0)
    {
        return {.outcome = dfa::Shortest_window::Outcome::budget, .window = {}, .origin = 0};
    }

    // Each node is held once, in the list of nodes reached in the order they were reached, which is also the queue; the
    // set of reached nodes holds their numbers in that list, and a number always names the same node.
    std::vector<Search_node> nodes{{.image = every_state(scanner), .length = 0}};

    std::unordered_set<std::size_t, Number_hash, Number_equal> index{
            {0},
            1,
            Number_hash{.nodes = nodes},
            Number_equal{.nodes = nodes}};

    std::vector<Reached> reached{{.parent = 0, .symbol = 0}};

    // Whether each state is forced, decided when it is first the one state of an image no longer than the window.
    std::vector<std::optional<bool>> forced(scanner.size());

    const auto is_goal{[&](const Search_node& node) {
        const auto& [image, length]{node};

        if (image.size() != 1 || scanner.length(image.front()) > length)
        {
            return false;
        }

        auto& known{forced[image.front()]};

        if (!known)
        {
            known = scanner.is_forced(image.front());
        }

        return *known;
    }};

    const auto window_to{[&](const std::size_t last) -> dfa::Shortest_window {
        std::vector<Symbol_t> word{};

        for (auto walk{last}; walk != 0;)
        {
            const auto [parent, symbol]{reached[walk]};

            word.push_back(symbol);

            walk = parent;
        }

        std::ranges::reverse(word);

        auto window{scanner.spell(word)};

        const auto state{nodes[last].image.front()};

        const auto origin{window.size() - scanner.spelling(state).size()};

        return {.outcome = dfa::Shortest_window::Outcome::found, .window = std::move(window), .origin = origin};
    }};

    const auto expand_symbol{[&](const std::size_t at, const Symbol_t symbol) -> std::optional<dfa::Shortest_window> {
        const std::array read{symbol};

        auto image{scanner.image(nodes[at].image, read)};

        if (image.empty())
        {
            return std::nullopt;
        }

        const auto length{std::min(nodes[at].length + 1, scanner.longest())};

        Search_node next{.image = std::move(image), .length = length};

        if (index.contains(next))
        {
            return std::nullopt;
        }

        if (nodes.size() >= budget)
        {
            return dfa::Shortest_window{.outcome = dfa::Shortest_window::Outcome::budget, .window = {}, .origin = 0};
        }

        const auto goal{is_goal(next)};

        nodes.push_back(std::move(next));

        const auto number{nodes.size() - 1};

        index.insert(number);

        reached.push_back({.parent = at, .symbol = symbol});

        if (goal)
        {
            return window_to(number);
        }

        return std::nullopt;
    }};

    const auto expand{[&](const std::size_t at) -> std::optional<dfa::Shortest_window> {
        for (Symbol_t symbol{0}; symbol < scanner.symbol_count(); ++symbol)
        {
            if (auto finished{expand_symbol(at, symbol)})
            {
                return finished;
            }
        }

        return std::nullopt;
    }};

    for (std::size_t at{0}; at < nodes.size(); ++at)
    {
        if (auto finished{expand(at)})
        {
            return std::move(*finished);
        }
    }

    return {};
}

/**
 * @brief Decides shortest_vocabulary_window() on a vocabulary's scanner: Outcome::none for an empty vocabulary, and
 *        otherwise the search.
 * @param scanner The scanner.
 * @param budget The most search nodes visited before the search gives up; zero visits none.
 * @return The answer.
 */
[[nodiscard]] dfa::Shortest_window shortest_of(const Scanner& scanner, const std::size_t budget)
{
    if (scanner.size() == 1)
    {
        return {};
    }

    return shortest_window_of(scanner, budget);
}

} // namespace

Vocabulary_window vocabulary_window(const std::span<const std::string> tokens)
{
    const auto words{bytes_of(tokens)};

    const Scanner scanner{tokens, words, bytes_held(tokens)};

    return window_of(scanner);
}

Vocabulary_window vocabulary_window(const std::span<const std::string> tokens, const std::string_view alphabet)
{
    auto symbols{alphabet_characters(alphabet)};

    const auto words{characters_of_each(tokens)};

    const Scanner scanner{tokens, words, std::move(symbols)};

    return window_of(scanner);
}

dfa::Shortest_window shortest_vocabulary_window(const std::span<const std::string> tokens, const std::size_t budget)
{
    const auto words{bytes_of(tokens)};

    const Scanner scanner{tokens, words, bytes_held(tokens)};

    return shortest_of(scanner, budget);
}

dfa::Shortest_window shortest_vocabulary_window(
        const std::span<const std::string> tokens, const std::string_view alphabet, const std::size_t budget)
{
    auto symbols{alphabet_characters(alphabet)};

    const auto words{characters_of_each(tokens)};

    const Scanner scanner{tokens, words, std::move(symbols)};

    return shortest_of(scanner, budget);
}

} // namespace munch::verifier
