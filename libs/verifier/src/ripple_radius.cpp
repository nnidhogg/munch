#include "munch/verifier/ripple_radius.hpp"

#include <algorithm>
#include <bit>
#include <boost/container_hash/hash.hpp>
#include <cstddef>
#include <cstdint>
#include <format>
#include <iterator>
#include <limits>
#include <map>
#include <numeric>
#include <optional>
#include <span>
#include <stdexcept>
#include <string>
#include <string_view>
#include <tuple>
#include <unordered_map>
#include <utility>
#include <vector>

namespace munch::verifier
{
namespace
{
/**
 * @brief A token of the table's vocabulary: a symbol of the alphabet by its place in it, so a byte by its value, or a
 *        product by its merge's rank past the symbols.
 */
using Token_t = std::size_t;

/**
 * @brief The rank of each merge an encoding applies, by its two parts.
 */
using Ranks_t = std::unordered_map<std::pair<Token_t, Token_t>, std::size_t, boost::hash<std::pair<Token_t, Token_t>>>;

/**
 * @brief A node of the overlap graph, numbered in the order it is found, in 32 bits so that an edge to it takes four
 *        bytes.
 */
using Node_t = std::uint32_t;

/**
 * @brief The number of bytes, the symbols of the byte alphabet.
 */
constexpr std::size_t byte_count{256};

/**
 * @brief The rank standing for no merge, past the rank of every merge.
 */
constexpr std::size_t no_merge{std::numeric_limits<std::size_t>::max()};

/**
 * @brief The token number of a position at the start, no token guessed, past the number of every token a position
 *        holds.
 */
constexpr std::uint32_t no_token{std::numeric_limits<std::uint32_t>::max()};

/**
 * @brief The node number of an empty slot of the interned pairs' table, past the number of every node.
 */
constexpr Node_t no_node{std::numeric_limits<Node_t>::max()};

/**
 * @brief The merge table resolved to tokens over an alphabet: the token of each symbol, and each merge's parts by rank,
 *        the product of rank r being the token r past the symbols.
 */
struct Table
{
    /**
     * @brief The token of each symbol of the alphabet, by its spelling.
     */
    std::unordered_map<std::string, Token_t> symbols{};

    /**
     * @brief The left part of each merge, by rank.
     */
    std::vector<Token_t> lefts{};

    /**
     * @brief The right part of each merge, by rank.
     */
    std::vector<Token_t> rights{};
};

/**
 * @brief A place in a run on the spelling of canonical tokens: the first and the last token of the tokens the run has
 *        reached, and the rank of its next merge.
 */
struct Trace_place
{
    /**
     * @brief The first token.
     */
    Token_t first{};

    /**
     * @brief The last token.
     */
    Token_t last{};

    /**
     * @brief The rank of the run's next merge, no_merge where the run ends.
     */
    std::size_t next{};
};

/**
 * @brief The places of a run, one per merge and one more: the trace of a canonical token is the run on the token alone,
 *        from its symbols to the token, and a token that is not canonical has none.
 */
using Trace_t = std::vector<Trace_place>;

/**
 * @brief Where the next merge of the run on the spelling of two canonical tokens together lies.
 */
enum class Next_merge : std::size_t
{
    /**
     * @brief Inside the left token, the next merge of its trace.
     */
    left,

    /**
     * @brief Across the join, the left token's last token merged with the right token's first.
     */
    across,

    /**
     * @brief Inside the right token, the next merge of its trace.
     */
    right,

    /**
     * @brief Nowhere: the run ends in the two tokens.
     */
    none
};

/**
 * @brief The merges taken in rank order: the useful ones before the first effective self-pair, the trace of every
 *        canonical token, and that self-pair's rank when there is one.
 */
struct Stages
{
    /**
     * @brief The ranks of the useful merges, ascending, each with unequal parts.
     */
    std::vector<std::size_t> useful{};

    /**
     * @brief The rank of each useful merge by its two parts, the merges the encoding applies.
     */
    Ranks_t ranks{};

    /**
     * @brief The trace of each token, by token, empty for a token that is not canonical.
     */
    std::vector<Trace_t> traces{};

    /**
     * @brief The rank of the first useful merge with equal parts, the effective self-pair.
     */
    std::optional<std::size_t> self_pair{};
};

/**
 * @brief A node of the trie of the canonical tokens: its children by byte, the token it spells, every token whose
 *        spelling begins with what it spells, and every token spelled on the path to it.
 */
struct Trie_node
{
    /**
     * @brief The children, by the byte read to each.
     */
    std::map<unsigned char, std::size_t> children{};

    /**
     * @brief The token the bytes read to the node spell, none when they spell no canonical token.
     */
    std::optional<Token_t> token{};

    /**
     * @brief The tokens whose spelling begins with the bytes read to the node, ascending, none at the root.
     */
    std::vector<Token_t> below{};

    /**
     * @brief The tokens whose spelling the bytes read to the node begin with, ascending, none at the root.
     */
    std::vector<Token_t> above{};
};

/**
 * @brief The trie of the canonical tokens, the root first.
 */
using Trie_t = std::vector<Trie_node>;

/**
 * @brief The canonical tokens of a table with no effective self-pair, with what the encoding and the graph read.
 */
struct Vocabulary
{
    /**
     * @brief The spelling of every token, the symbols and every product, by token.
     */
    std::vector<std::string> spellings{};

    /**
     * @brief The rank of each useful merge by its two parts, the merges the encoding applies.
     */
    Ranks_t ranks{};

    /**
     * @brief The trace of each token, by token, empty for a token that is not canonical.
     */
    std::vector<Trace_t> traces{};

    /**
     * @brief The symbols the table names, ascending.
     */
    std::vector<Token_t> named{};

    /**
     * @brief The place of each canonical token among the canonical tokens, the named symbols ascending and then the
     *        useful products in rank order, by token, unused for a token that is not canonical.
     */
    std::vector<std::size_t> places{};

    /**
     * @brief The number of canonical tokens.
     */
    std::size_t count{};

    /**
     * @brief The trie of the canonical tokens' spellings.
     */
    Trie_t trie{};
};

/**
 * @brief Where one copy of the spelling automaton is: the token it has guessed and how many of its bytes it has read,
 *        or the start, no token guessed, each in 32 bits so that a pair takes sixteen bytes.
 */
struct Position
{
    /**
     * @brief Equal when the token and the bytes read match.
     */
    bool operator==(const Position&) const = default;

    /**
     * @brief The guessed token's number, no_token at the start.
     */
    std::uint32_t token{no_token};

    /**
     * @brief The bytes of the token read, from one to its length, zero at the start.
     */
    std::uint32_t read{};
};

/**
 * @brief A node of the overlap graph: the copy reading the input alone and the copy that read the prepended symbol
 *        first, in sixteen bytes.
 */
struct Pair
{
    /**
     * @brief Equal when both copies' positions match.
     */
    bool operator==(const Pair&) const = default;

    /**
     * @brief The copy reading the input alone, at the start before the first byte.
     */
    Position base{};

    /**
     * @brief The copy that read the prepended symbol as the first symbol of its first token.
     */
    Position prepended{};
};

/**
 * @brief Hashes a position for the live graph's choices beside it.
 */
struct Position_hash
{
    /**
     * @brief Combines the hashes of the token and of the bytes read.
     * @param position The position hashed.
     * @return Its hash.
     */
    std::size_t operator()(const Position& position) const noexcept
    {
        auto seed{boost::hash_value(position.token)};

        boost::hash_combine(seed, position.read);

        return seed;
    }
};

/**
 * @brief Hashes a pair for the table of interned ones.
 */
struct Pair_hash
{
    /**
     * @brief Combines the hashes of the two copies' positions.
     * @param pair The pair hashed.
     * @return Its hash.
     */
    std::size_t operator()(const Pair& pair) const noexcept
    {
        auto seed{Position_hash{}(pair.base)};

        const auto prepended_hash{Position_hash{}(pair.prepended)};

        boost::hash_combine(seed, prepended_hash);

        return seed;
    }
};

/**
 * @brief The edges of a graph, each node's together in the order found: where each node's edges begin, and the node at
 *        the far end of each edge.
 */
struct Edges
{
    /**
     * @brief The index of each node's first edge among the ends, by node, and the number of edges last.
     */
    std::vector<std::size_t> firsts{};

    /**
     * @brief The node at the far end of each edge.
     */
    std::vector<Node_t> ends{};
};

/**
 * @brief A node on the path of the depth-first exploration: the node, where its steps begin among the steps of the
 *        nodes on the path, and how many of them the exploration has followed.
 */
struct Visit
{
    /**
     * @brief The node.
     */
    Node_t node{};

    /**
     * @brief The index of the node's first step among the path's steps.
     */
    std::size_t first{};

    /**
     * @brief The number of the node's steps followed so far.
     */
    std::size_t followed{};
};

/**
 * @brief A step of the overlap graph, named by the node it leaves and the node it reaches, whose pair gives the byte
 *        read, the byte's offset in the base copy's token and whether the two copies' tokens covering it differ.
 */
struct Step
{
    /**
     * @brief The node the step leaves.
     */
    Node_t source{};

    /**
     * @brief The node the step reaches.
     */
    Node_t target{};
};

/**
 * @brief The longest paths inside the marked part of the graph: each node's longest distance from a source and the node
 *        before it on a path that attains it.
 */
struct Longest
{
    /**
     * @brief The longest distance from a source, by node, zero outside the marked part.
     */
    std::vector<std::size_t> depths{};

    /**
     * @brief The node before each node on its longest path, none at a source or outside the marked part.
     */
    std::vector<std::optional<Node_t>> arrivals{};
};

/**
 * @brief The marked step attaining a value, and the value.
 */
struct Best
{
    /**
     * @brief The value attained, zero when no marked step attains one.
     */
    std::size_t value{};

    /**
     * @brief The marked step attaining it.
     */
    std::optional<Step> step{};
};

/**
 * @brief The decision on a merge table with the number of steps of the overlap graph it explored.
 */
struct Explored_radius
{
    /**
     * @brief The radius with the mirrored constant when finite, otherwise the first effective self-pair.
     */
    Ripple_radius radius{};

    /**
     * @brief The number of steps of the explored graph, zero when the merges meet an effective self-pair first.
     */
    std::size_t steps{};
};

/**
 * @brief Returns the token of a merge's product, past the symbols of the alphabet.
 * @param table The resolved merge table.
 * @param rank The merge's rank.
 * @return The product's token.
 */
[[nodiscard]] Token_t product_of(const Table& table, const std::size_t rank) noexcept
{
    return table.symbols.size() + rank;
}

/**
 * @brief Returns a token's spelling as a refusal quotes it: a printable ASCII byte as itself, the quote and the
 *        backslash escaped, and every other byte as `\xHH`, so that a NUL in a spelling cannot cut the message short.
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
 * @brief Resolves a merge table to tokens over an alphabet, each part looked up among the symbols and the earlier
 *        products.
 * @param merges The merge table in rank order.
 * @param symbols The alphabet's symbols, each spelled by its bytes, numbered in order.
 * @return The resolved table.
 * @throws std::invalid_argument If the alphabet holds a symbol twice, or a merge names a part the vocabulary so far
 *         does not carry, or a product it already carries.
 */
[[nodiscard]] Table table_of(const std::span<const Merge> merges, const std::span<const std::string> symbols)
{
    Table table{};

    for (Token_t symbol{0}; symbol < symbols.size(); ++symbol)
    {
        const auto& spelling{symbols[symbol]};

        const auto [entry, inserted]{table.symbols.try_emplace(spelling, symbol)};

        if (!inserted)
        {
            throw std::invalid_argument{std::format("ripple_radius: the alphabet carries {} twice", quoted(spelling))};
        }
    }

    auto tokens{table.symbols};

    for (std::size_t rank{0}; rank < merges.size(); ++rank)
    {
        const auto& [left, right]{merges[rank]};

        const auto left_found{tokens.find(left)};
        const auto right_found{tokens.find(right)};

        if (left_found == tokens.cend() || right_found == tokens.cend())
        {
            const auto& missing{left_found == tokens.cend() ? left : right};

            throw std::invalid_argument{std::format(
                    "ripple_radius: the merge ({}, {}) at rank {} names {}, which neither the alphabet nor an earlier "
                    "merge carries",
                    quoted(left), quoted(right), rank, quoted(missing))};
        }

        const auto& [left_spelling, left_token]{*left_found};
        const auto& [right_spelling, right_token]{*right_found};

        table.lefts.push_back(left_token);
        table.rights.push_back(right_token);

        const auto spelling{left + right};

        const auto [product, inserted]{tokens.try_emplace(spelling, product_of(table, rank))};

        if (!inserted)
        {
            throw std::invalid_argument{std::format(
                    "ripple_radius: the merge ({}, {}) at rank {} recreates the token {}, which the alphabet or an "
                    "earlier merge already carries",
                    quoted(left), quoted(right), rank, quoted(spelling))};
        }
    }

    return table;
}

/**
 * @brief Returns the byte alphabet: every byte, each a symbol spelled by itself, in order of value.
 * @return The spellings of the 256 bytes.
 */
[[nodiscard]] std::vector<std::string> byte_alphabet()
{
    std::vector<std::string> symbols{};

    for (std::size_t byte{0}; byte < byte_count; ++byte)
    {
        const std::string spelling{static_cast<char>(byte)};

        symbols.push_back(spelling);
    }

    return symbols;
}

/**
 * @brief Returns the characters of an alphabet given as UTF-8 text, each spelled by its bytes: the text split before
 *        every byte that is not a continuation byte.
 * @param alphabet The alphabet, UTF-8.
 * @return The characters, in order.
 */
[[nodiscard]] std::vector<std::string> characters_of(const std::string_view alphabet)
{
    constexpr unsigned char continuation_mask{0xC0};
    constexpr unsigned char continuation_bits{0x80};

    std::vector<std::string> characters{};

    for (const auto byte : alphabet)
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
 * @brief Returns the spelling of every token: each symbol as itself and each product as its two parts.
 * @param merges The merge table in rank order.
 * @param symbols The alphabet's symbols, each spelled by its bytes, numbered in order.
 * @return The spellings, by token.
 */
[[nodiscard]] std::vector<std::string> spellings_of(
        const std::span<const Merge> merges, const std::span<const std::string> symbols)
{
    std::vector<std::string> spellings{symbols.begin(), symbols.end()};

    for (const auto& [left, right] : merges)
    {
        spellings.push_back(left + right);
    }

    return spellings;
}

/**
 * @brief Returns the symbols of a text as tokens, the text split wherever the bytes read since the last split spell a
 *        symbol.
 * @param table The resolved merge table.
 * @param text The text, the spelling of tokens.
 * @return The symbol tokens.
 */
[[nodiscard]] std::vector<Token_t> symbols_of(const Table& table, const std::string_view text)
{
    std::vector<Token_t> tokens{};

    std::string pending{};

    for (const auto byte : text)
    {
        pending += byte;

        const auto found{table.symbols.find(pending)};

        if (found == table.symbols.cend())
        {
            continue;
        }

        const auto& [spelling, symbol]{*found};

        tokens.push_back(symbol);
        pending.clear();
    }

    return tokens;
}

/**
 * @brief Returns the next merge of the run on the spelling of two canonical tokens together, at a place in each token's
 *        trace, no merge having crossed the join of the two.
 *
 * While no merge has crossed the join, the merges inside each token are, by the projection lemma of the report The Left
 * Ripple of Byte-Pair Encoding (arXiv:2611.13061v1, Lemma 8), the beginning of the run on that token alone, so the run
 * stands at one place in each trace. Its next merge is the lowest-ranked of three: the next merge of the left trace,
 * the merge of the left token's last token with the right token's first, and the next merge of the right trace. A rank
 * names one merge, so equal ranks are one merge at two places, and the run takes the leftmost: the left trace before
 * the join and the join before the right trace. A merge across the join is never undone, so the run ends in the two
 * tokens exactly when both traces end with no merge joining them. It takes one lookup of the merges' ranks, and nothing
 * here assumes the merges' order.
 * @param left The run's place in the trace of the left token.
 * @param right The run's place in the trace of the right token.
 * @param ranks The rank of each merge to apply, by its two parts.
 * @return Where the next merge lies, or that the run ends.
 */
[[nodiscard]] Next_merge next_merge(const Trace_place& left, const Trace_place& right, const Ranks_t& ranks)
{
    const auto rank_of{[&ranks](const Token_t first, const Token_t second) {
        const auto found{ranks.find({first, second})};

        if (found == ranks.cend())
        {
            return no_merge;
        }

        const auto& [parts, rank]{*found};

        return rank;
    }};

    const auto& [left_first, left_last, left_next]{left};
    const auto& [right_first, right_last, right_next]{right};

    const auto across{rank_of(left_last, right_first)};

    if (left_next != no_merge && left_next <= across && left_next <= right_next)
    {
        return Next_merge::left;
    }

    if (across != no_merge && across <= right_next)
    {
        return Next_merge::across;
    }

    if (right_next == no_merge)
    {
        return Next_merge::none;
    }

    return Next_merge::right;
}

/**
 * @brief Follows the run on the spelling of two canonical tokens together by their traces, until a merge crosses the
 *        join of the two or the run ends, recording its places.
 *
 * Each step moves on in a trace or stops, at most |u| + |v| - 1 steps for tokens u and v, each with one lookup of the
 * merges' ranks.
 * @param left The trace of the left token.
 * @param right The trace of the right token.
 * @param ranks The rank of each merge to apply, by its two parts.
 * @return The places of the run on the two tokens' spelling, the last at the two tokens with no merge next, or
 *         std::nullopt when a merge crosses the join.
 */
[[nodiscard]] std::optional<Trace_t> joined(const Trace_t& left, const Trace_t& right, const Ranks_t& ranks)
{
    std::size_t in_left{0};
    std::size_t in_right{0};

    Trace_t places{{.first = left.front().first, .last = right.front().last, .next = no_merge}};

    for (;;)
    {
        const auto next{next_merge(left[in_left], right[in_right], ranks)};

        if (next == Next_merge::across)
        {
            return std::nullopt;
        }

        if (next == Next_merge::none)
        {
            return places;
        }

        const auto takes_left{next == Next_merge::left};

        places.back().next = takes_left ? left[in_left].next : right[in_right].next;

        if (takes_left)
        {
            ++in_left;
        }
        else
        {
            ++in_right;
        }

        places.push_back({.first = left[in_left].first, .last = right[in_right].last, .next = no_merge});
    }
}

/**
 * @brief Takes the merges in rank order, each useful when both parts are canonical and the useful merges before it
 *        encode the two parts as the two of them, until the first useful merge with equal parts, recording the trace of
 *        every canonical token.
 *
 * A symbol's trace is its one place. A useful merge's product is canonical, and its trace is the run on its two parts
 * together under the useful merges before it, followed by the merge itself. Every merge of that run ranks below the
 * merge and every later useful merge above it, so no later merge is taken before the run ends, and the trace is also
 * the run under every useful merge.
 * @param table The resolved merge table.
 * @return The useful merges before the first effective self-pair, by rank and by parts, the traces of the canonical
 *         tokens, and the self-pair's rank when there is one.
 */
[[nodiscard]] Stages stages_of(const Table& table)
{
    const auto symbol_count{table.symbols.size()};

    Stages stages{
            .useful = {},
            .ranks = {},
            .traces = std::vector<Trace_t>(symbol_count + table.lefts.size()),
            .self_pair = std::nullopt};

    for (Token_t symbol{0}; symbol < symbol_count; ++symbol)
    {
        stages.traces[symbol] = {{.first = symbol, .last = symbol, .next = no_merge}};
    }

    for (std::size_t rank{0}; rank < table.lefts.size(); ++rank)
    {
        const auto left{table.lefts[rank]};
        const auto right{table.rights[rank]};

        const auto& left_trace{stages.traces[left]};
        const auto& right_trace{stages.traces[right]};

        if (left_trace.empty() || right_trace.empty())
        {
            continue;
        }

        auto places{joined(left_trace, right_trace, stages.ranks)};

        if (!places)
        {
            continue;
        }

        if (left == right)
        {
            stages.self_pair = rank;

            return stages;
        }

        const auto product{product_of(table, rank)};

        places->back().next = rank;
        places->push_back({.first = product, .last = product, .next = no_merge});

        stages.useful.push_back(rank);
        stages.ranks.emplace(std::pair{left, right}, rank);
        stages.traces[product] = std::move(*places);
    }

    return stages;
}

/**
 * @brief Adds a canonical token to a trie, a node per byte of its spelling past the nodes already there, and lists the
 *        token below every node on the way.
 * @param trie The trie, extended in place.
 * @param spelling The token's spelling.
 * @param token The token, past every token added before it.
 */
void add_token(Trie_t& trie, const std::string_view spelling, const Token_t token)
{
    std::size_t node{0};

    for (const auto byte : spelling)
    {
        const auto [edge, inserted]{trie[node].children.try_emplace(static_cast<unsigned char>(byte), trie.size())};

        // The child copied out before a new node can move the map it sits in.
        const auto [label, child]{*edge};

        if (inserted)
        {
            trie.emplace_back();
        }

        node = child;
        trie[node].below.push_back(token);
    }

    trie[node].token = token;
}

/**
 * @brief Lists at every node of a trie the tokens spelled on the path to it: its parent's list with the node's own
 *        token, each node numbered after its parent.
 * @param trie The trie, every token added.
 */
void list_prefixes(Trie_t& trie)
{
    for (std::size_t node{0}; node < trie.size(); ++node)
    {
        for (const auto& [label, child] : trie[node].children)
        {
            auto& above{trie[child].above};

            above = trie[node].above;

            const auto& token{trie[child].token};

            if (!token)
            {
                continue;
            }

            const auto place{std::ranges::upper_bound(above, *token)};

            above.insert(place, *token);
        }
    }
}

/**
 * @brief Returns the canonical tokens of a table with no effective self-pair: the symbols the table names and the
 *        useful products, with their traces, in a trie of their spellings.
 * @param table The resolved merge table.
 * @param merges The merge table in rank order.
 * @param spellings The spelling of every token, by token.
 * @param useful The ranks of the useful merges, ascending.
 * @param ranks The rank of each useful merge by its two parts.
 * @param traces The trace of each token, by token, empty for a token that is not canonical.
 * @return The vocabulary.
 */
[[nodiscard]] Vocabulary vocabulary_of(
        const Table& table, const std::span<const Merge> merges, std::vector<std::string> spellings,
        const std::span<const std::size_t> useful, Ranks_t ranks, std::vector<Trace_t> traces)
{
    std::vector<bool> named(table.symbols.size(), false);

    for (const auto& [left, right] : merges)
    {
        const auto spelling{left + right};

        for (const auto symbol : symbols_of(table, spelling))
        {
            named[symbol] = true;
        }
    }

    const auto token_count{spellings.size()};

    Vocabulary vocabulary{
            .spellings = std::move(spellings),
            .ranks = std::move(ranks),
            .traces = std::move(traces),
            .named = {},
            .places = std::vector<std::size_t>(token_count, 0),
            .count = 0,
            .trie = Trie_t(1)};

    const auto add_canonical{[&vocabulary](const Token_t token) {
        vocabulary.places[token] = vocabulary.count;
        ++vocabulary.count;
        add_token(vocabulary.trie, vocabulary.spellings[token], token);
    }};

    for (Token_t symbol{0}; symbol < named.size(); ++symbol)
    {
        if (!named[symbol])
        {
            continue;
        }

        vocabulary.named.push_back(symbol);
        add_canonical(symbol);
    }

    for (const auto rank : useful)
    {
        const auto product{product_of(table, rank)};

        add_canonical(product);
    }

    list_prefixes(vocabulary.trie);

    return vocabulary;
}

/**
 * @brief Returns the child of a trie node on a byte.
 * @param node The node.
 * @param byte The byte.
 * @return The child, or std::nullopt when the node has none on the byte.
 */
[[nodiscard]] std::optional<std::size_t> child_of(const Trie_node& node, const unsigned char byte)
{
    const auto found{node.children.find(byte)};

    if (found == node.children.cend())
    {
        return std::nullopt;
    }

    const auto& [label, child]{*found};

    return child;
}

/**
 * @brief Returns the canonical tokens whose spelling begins with a text, ascending.
 * @param trie The trie of the canonical tokens.
 * @param text The text, nonempty.
 * @return The tokens, none when no token begins with the text.
 */
[[nodiscard]] std::span<const Token_t> beginning_with(const Trie_t& trie, const std::string_view text)
{
    std::size_t node{0};

    for (const auto byte : text)
    {
        const auto child{child_of(trie[node], static_cast<unsigned char>(byte))};

        if (!child)
        {
            return {};
        }

        node = *child;
    }

    return trie[node].below;
}

/**
 * @brief Returns the canonical tokens one of whose spelling and a text is a prefix of the other, ascending: the tokens
 *        spelled on the path that reads the text short of its last byte, and those beginning with the whole text.
 * @param trie The trie of the canonical tokens.
 * @param text The text, nonempty.
 * @return The tokens.
 */
[[nodiscard]] std::vector<Token_t> comparable_to(const Trie_t& trie, const std::string_view text)
{
    std::size_t node{0};

    for (const auto byte : text.substr(0, text.size() - 1))
    {
        const auto child{child_of(trie[node], static_cast<unsigned char>(byte))};

        if (!child)
        {
            break;
        }

        node = *child;
    }

    const auto& shorter{trie[node].above};

    const auto longer{beginning_with(trie, text)};

    std::vector<Token_t> tokens{};

    std::ranges::merge(shorter, longer, std::back_inserter(tokens));

    return tokens;
}

/**
 * @brief Returns the position of a copy that has guessed a token and read its first bytes, each held in 32 bits.
 * @param token The token, numbered below no_token.
 * @param read The bytes of the token read, fewer than 2^32.
 * @return The position.
 */
[[nodiscard]] Position position_of(const Token_t token, const std::size_t read) noexcept
{
    return {.token = static_cast<std::uint32_t>(token), .read = static_cast<std::uint32_t>(read)};
}

/**
 * @brief Returns whether the run on the spelling of two canonical tokens together ends in the two tokens, no merge
 *        crossing their join, following their traces as joined() does and recording no place, in at most
 *        |u| + |v| - 1 steps for tokens u and v.
 * @param left The trace of the left token.
 * @param right The trace of the right token.
 * @param ranks The rank of each merge to apply, by its two parts.
 * @return True when the two tokens encode as themselves.
 */
[[nodiscard]] bool encode_as_themselves(const Trace_t& left, const Trace_t& right, const Ranks_t& ranks)
{
    std::size_t in_left{0};
    std::size_t in_right{0};

    for (;;)
    {
        const auto next{next_merge(left[in_left], right[in_right], ranks)};

        if (next == Next_merge::across)
        {
            return false;
        }

        if (next == Next_merge::none)
        {
            return true;
        }

        if (next == Next_merge::left)
        {
            ++in_left;
        }
        else
        {
            ++in_right;
        }
    }
}

/**
 * @brief Returns the edges of a node, the nodes at their far ends in the order found.
 * @param edges The edges of the graph.
 * @param node The node.
 * @return The far ends of its edges.
 */
[[nodiscard]] std::span<const Node_t> edges_of(const Edges& edges, const std::size_t node)
{
    const auto first{edges.firsts[node]};
    const auto last{edges.firsts[node + 1]};

    const std::span ends{edges.ends};

    return ends.subspan(first, last - first);
}

/**
 * @brief Returns the nodes from which a path leads to the given ones, the given ones included.
 * @param predecessors The predecessors, the edges of each node to the nodes with a step into it.
 * @param reached Whether each node is given, by node.
 * @return Whether each node leads to a given one, by node.
 */
[[nodiscard]] std::vector<bool> leading_to(const Edges& predecessors, std::vector<bool> reached)
{
    std::vector<std::size_t> frontier{};

    for (std::size_t node{0}; node < reached.size(); ++node)
    {
        if (reached[node])
        {
            frontier.push_back(node);
        }
    }

    while (!frontier.empty())
    {
        const auto node{frontier.back()};

        frontier.pop_back();

        for (const auto predecessor : edges_of(predecessors, node))
        {
            if (reached[predecessor])
            {
                continue;
            }

            reached[predecessor] = true;
            frontier.push_back(predecessor);
        }
    }

    return reached;
}

/**
 * @brief The live part of an explored overlap graph, the nodes leading to a node ending both copies, numbered in the
 *        order a breadth-first search from the sources finds them: the spelling of every token, the pair each node
 *        reads as, the nodes ending both copies, and each node's steps to live nodes in the order found.
 */
class Live_part
{
public:
    /**
     * @brief Takes the live nodes of an explored graph with the steps between them.
     * @param spellings The spelling of every token, by token.
     * @param pairs The pair each node reads as, by node.
     * @param accepting Whether each node ends both copies at a token end, by node.
     * @param steps The steps, each node's to the nodes they reach in the order found.
     */
    Live_part(std::vector<std::string> spellings, std::vector<Pair> pairs, std::vector<bool> accepting, Edges steps);

    /**
     * @brief Returns the radius and the mirrored constant read off the live part, each with a prepended input attaining
     *        it.
     * @return The finite ripple.
     */
    [[nodiscard]] Finite_ripple ripple() const;

private:
    /**
     * @brief Returns every node's predecessors, the nodes with a step into it, as the edges of each node to them.
     * @return The predecessors.
     */
    [[nodiscard]] Edges predecessors_of() const;

    /**
     * @brief Returns the nodes with a marked step, every step of the live part reaching a live node.
     * @return Whether each node has such a step, by node.
     */
    [[nodiscard]] std::vector<bool> marking() const;

    /**
     * @brief Returns whether the step into a node is marked, the two copies' tokens covering the byte read differing in
     *        offset or length, every step into a node reading the byte both copies have read last.
     * @param node The node, not a source.
     * @return True when the step is marked.
     */
    [[nodiscard]] bool is_marked(std::size_t node) const;

    /**
     * @brief Returns the longest paths from the sources inside the marked part, the nodes leading to a marked step,
     *        which is acyclic without an effective self-pair, taken in topological order.
     * @param marked_part Whether each node is in the marked part, by node.
     * @return Each node's longest distance and the node before it on a path attaining it.
     */
    [[nodiscard]] Longest longest_paths(const std::vector<bool>& marked_part) const;

    /**
     * @brief Returns the marked steps from the marked part that attain the radius, one past the longest distance to the
     *        step, and the mirrored constant, that less the step's offset in the base copy's token, each the first to
     *        attain its value, the nodes taken in order and each node's steps in the order found.
     * @param marked_part Whether each node is in the marked part, by node.
     * @param longest The longest paths inside the marked part.
     * @return The step attaining the radius and the one attaining the mirrored constant.
     */
    [[nodiscard]] std::pair<Best, Best> best_steps(const std::vector<bool>& marked_part, const Longest& longest) const;

    /**
     * @brief Returns the prepended input a marked step attains its value on: the prepended symbol of the source the
     *        longest path to the step begins at, and the bytes of that path, the step and a shortest completion.
     * @param longest The longest paths inside the marked part.
     * @param best The step attaining the value.
     * @return The prepended input, none when no step attains a value.
     */
    [[nodiscard]] std::optional<Prepended_input> witness(const Longest& longest, const Best& best) const;

    /**
     * @brief Returns the byte the step into a node reads, the last byte its base copy has read.
     * @param node The node, not a source.
     * @return The byte.
     */
    [[nodiscard]] unsigned char byte_into(std::size_t node) const;

    /**
     * @brief Returns the bytes of a shortest path from a node to a node ending both copies.
     * @param from The node.
     * @return The bytes read on the path.
     */
    [[nodiscard]] std::string completion(Node_t from) const;

    /**
     * @brief The spelling of every token, the symbols and every product, by token.
     */
    std::vector<std::string> spellings_{};

    /**
     * @brief The pair each node reads as, by node.
     */
    std::vector<Pair> pairs_{};

    /**
     * @brief Whether each node ends both copies at a token end, by node.
     */
    std::vector<bool> accepting_{};

    /**
     * @brief The steps, each node's to the live nodes they reach.
     */
    Edges steps_{};
};

Live_part::Live_part(
        std::vector<std::string> spellings, std::vector<Pair> pairs, std::vector<bool> accepting, Edges steps)
    : spellings_{std::move(spellings)}
    , pairs_{std::move(pairs)}
    , accepting_{std::move(accepting)}
    , steps_{std::move(steps)}
{}

Finite_ripple Live_part::ripple() const
{
    const auto predecessors{predecessors_of()};

    const auto marked{marking()};

    const auto marked_part{leading_to(predecessors, marked)};

    const auto longest{longest_paths(marked_part)};

    const auto [radius, mirrored]{best_steps(marked_part, longest)};

    auto radius_witness{witness(longest, radius)};

    auto mirrored_witness{witness(longest, mirrored)};

    return {.radius = radius.value,
            .radius_witness = std::move(radius_witness),
            .mirrored = mirrored.value,
            .mirrored_witness = std::move(mirrored_witness)};
}

Edges Live_part::predecessors_of() const
{
    const auto node_count{pairs_.size()};

    std::vector<std::size_t> firsts(node_count + 1, 0);

    for (std::size_t node{0}; node < node_count; ++node)
    {
        for (const auto target : edges_of(steps_, node))
        {
            ++firsts[target + 1];
        }
    }

    std::partial_sum(firsts.cbegin(), firsts.cend(), firsts.begin());

    auto filled{firsts};

    std::vector<Node_t> ends(steps_.ends.size());

    for (Node_t node{0}; node < node_count; ++node)
    {
        for (const auto target : edges_of(steps_, node))
        {
            ends[filled[target]] = node;
            ++filled[target];
        }
    }

    return {.firsts = std::move(firsts), .ends = std::move(ends)};
}

std::vector<bool> Live_part::marking() const
{
    const auto node_count{pairs_.size()};

    std::vector<bool> marks(node_count, false);

    const auto marked{[this](const std::size_t target) { return is_marked(target); }};

    for (std::size_t node{0}; node < node_count; ++node)
    {
        marks[node] = std::ranges::any_of(edges_of(steps_, node), marked);
    }

    return marks;
}

bool Live_part::is_marked(const std::size_t node) const
{
    const auto& [base, prepended]{pairs_[node]};

    const auto base_length{spellings_[base.token].size()};
    const auto prepended_length{spellings_[prepended.token].size()};

    return base.read != prepended.read || base_length != prepended_length;
}

Longest Live_part::longest_paths(const std::vector<bool>& marked_part) const
{
    const auto node_count{pairs_.size()};

    std::vector<std::size_t> incoming(node_count, 0);

    for (std::size_t node{0}; node < node_count; ++node)
    {
        for (const auto target : edges_of(steps_, node))
        {
            if (!marked_part[node] || !marked_part[target])
            {
                continue;
            }

            ++incoming[target];
        }
    }

    // The sources, the nodes whose base copy is at the start, have no step into them.
    std::vector<Node_t> ready{};

    for (Node_t node{0}; node < node_count; ++node)
    {
        if (marked_part[node] && pairs_[node].base.token == no_token)
        {
            ready.push_back(node);
        }
    }

    Longest longest{
            .depths = std::vector<std::size_t>(node_count, 0),
            .arrivals = std::vector<std::optional<Node_t>>(node_count)};

    for (std::size_t head{0}; head < ready.size(); ++head)
    {
        const auto node{ready[head]};

        for (const auto target : edges_of(steps_, node))
        {
            if (!marked_part[target])
            {
                continue;
            }

            if (longest.depths[node] + 1 > longest.depths[target])
            {
                longest.depths[target] = longest.depths[node] + 1;
                longest.arrivals[target] = node;
            }

            --incoming[target];

            if (incoming[target] == 0)
            {
                ready.push_back(target);
            }
        }
    }

    return longest;
}

std::pair<Best, Best> Live_part::best_steps(const std::vector<bool>& marked_part, const Longest& longest) const
{
    Best radius{};
    Best mirrored{};

    for (Node_t node{0}; node < pairs_.size(); ++node)
    {
        if (!marked_part[node])
        {
            continue;
        }

        for (const auto target : edges_of(steps_, node))
        {
            if (!is_marked(target))
            {
                continue;
            }

            const auto reach{longest.depths[node] + 1};

            // The byte's offset in the base copy's token, which the base copy has read up to it.
            const auto offset{pairs_[target].base.read - 1};

            if (reach > radius.value)
            {
                radius = {.value = reach, .step = Step{.source = node, .target = target}};
            }

            if (reach - offset > mirrored.value)
            {
                mirrored = {.value = reach - offset, .step = Step{.source = node, .target = target}};
            }
        }
    }

    return {radius, mirrored};
}

std::optional<Prepended_input> Live_part::witness(const Longest& longest, const Best& best) const
{
    if (!best.step)
    {
        return std::nullopt;
    }

    const auto [node, target]{*best.step};

    std::string bytes{static_cast<char>(byte_into(target))};

    auto source{node};

    for (auto arrival{longest.arrivals[source]}; arrival; arrival = longest.arrivals[source])
    {
        bytes += static_cast<char>(byte_into(source));
        source = *arrival;
    }

    std::ranges::reverse(bytes);

    bytes += completion(target);

    const auto& [base, prepended]{pairs_[source]};

    const auto& first_token{spellings_[prepended.token]};

    auto symbol{first_token.substr(0, prepended.read)};

    return Prepended_input{.symbol = std::move(symbol), .input = std::move(bytes)};
}

unsigned char Live_part::byte_into(const std::size_t node) const
{
    const auto& [token, read]{pairs_[node].base};

    const auto& spelling{spellings_[token]};

    return static_cast<unsigned char>(spelling[read - 1]);
}

std::string Live_part::completion(const Node_t from) const
{
    std::vector<std::optional<Node_t>> arrivals(pairs_.size());
    std::vector<bool> seen(pairs_.size(), false);
    std::vector<Node_t> frontier{from};

    seen[from] = true;

    auto end{from};

    for (std::size_t head{0}; !accepting_[end]; ++head)
    {
        const auto node{frontier[head]};

        for (const auto target : edges_of(steps_, node))
        {
            if (accepting_[end])
            {
                break;
            }

            if (seen[target])
            {
                continue;
            }

            seen[target] = true;
            arrivals[target] = node;
            frontier.push_back(target);
            end = target;
        }
    }

    std::string bytes{};

    for (auto node{end}; node != from; node = *arrivals[node])
    {
        bytes += static_cast<char>(byte_into(node));
    }

    std::ranges::reverse(bytes);

    return bytes;
}

/**
 * @brief The pairs the nodes of the overlap graph read as, by node, held in blocks of one fixed number of pairs, a
 *        power of two, so that growing them copies the pairs of the last block at most: a node's pair lies in the block
 *        of its number over the block's pairs, at the remainder.
 */
class Pairs
{
public:
    /**
     * @brief Returns the pair a node reads as.
     * @param node The node.
     * @return Its pair.
     */
    [[nodiscard]] const Pair& operator[](std::size_t node) const;

    /**
     * @brief Adds the pair of the next node, in a new block when the last holds all its pairs.
     * @param pair The pair.
     */
    void push_back(const Pair& pair);

    /**
     * @brief Returns the number of pairs.
     * @return The number of pairs.
     */
    [[nodiscard]] std::size_t size() const;

private:
    /**
     * @brief The base-two logarithm of the pairs of a block.
     */
    static constexpr std::size_t block_bits{16};

    /**
     * @brief The blocks, every one but the last holding all its pairs.
     */
    std::vector<std::vector<Pair>> blocks_{};

    /**
     * @brief The number of pairs.
     */
    std::size_t size_{};
};

const Pair& Pairs::operator[](const std::size_t node) const
{
    constexpr auto mask{(std::size_t{1} << block_bits) - 1};

    return blocks_[node >> block_bits][node & mask];
}

void Pairs::push_back(const Pair& pair)
{
    constexpr auto block_pairs{std::size_t{1} << block_bits};

    const auto full{blocks_.empty() || blocks_.back().size() == block_pairs};

    if (full)
    {
        blocks_.emplace_back();
    }

    blocks_.back().push_back(pair);
    ++size_;
}

std::size_t Pairs::size() const
{
    return size_;
}

/**
 * @brief The overlap graph under exploration, depth-first, up to the token boundaries the two copies share: the
 *        vocabulary of the merge table, the part of the graph explored, the pair each node reads as, the interned pairs
 *        with their nodes, the nodes ending both copies, entered and found live, the live nodes with their steps to
 *        live nodes, the number of steps, and the adjacencies and the comparable tokens decided so far.
 */
class Exploration
{
public:
    /**
     * @brief Takes the vocabulary of a merge table and the part of the graph to explore, nothing explored yet, with the
     *        two adjacency tables when their bits come to at most the budget's bytes and none otherwise.
     * @param vocabulary The canonical tokens of the table, which has no effective self-pair.
     * @param graph The part of the overlap graph to explore.
     * @param budget The most bytes the bits of the two adjacency tables come to.
     */
    Exploration(Vocabulary vocabulary, Overlap_graph graph, std::size_t budget);

    /**
     * @brief Explores the overlap graph depth-first from every node pairing the start with a canonical token, a node
     *        ending both copies a leaf, keeping every node found live with its steps to live nodes.
     */
    void explore();

    /**
     * @brief Returns the number of steps of the explored graph, out of every node it expands.
     * @return The number of steps.
     */
    [[nodiscard]] std::size_t steps() const;

    /**
     * @brief Returns the live part of the explored graph, its nodes numbered in the order a breadth-first search from
     *        the sources finds them, the sources in the order found and each node's steps in the order found, first
     *        dropping what only the exploration reads, the table of interned pairs, the adjacencies and the comparable
     *        tokens, while the pair each node reads as stays for the live part.
     * @return The live part.
     */
    [[nodiscard]] Live_part live_part() &&;

private:
    /**
     * @brief Returns the node of a pair, interning it as a new node when it is first found.
     * @param pair The pair.
     * @return The pair's node.
     * @throws std::runtime_error If the pair is new and would grow the graph past 2^32 - 1 nodes.
     */
    [[nodiscard]] Node_t intern(const Pair& pair);

    /**
     * @brief Grows the table of interned pairs to the least power of two of slots at least twice the nodes with one
     *        more, placing every node again by its pair, so that at most half the slots hold a node once a pair is
     *        added.
     */
    void grow_interned();

    /**
     * @brief Returns the slot of a pair in the table of interned pairs, probing linearly from the slot of its hash: the
     *        slot holding its node, or the first empty slot when it has none.
     * @param pair The pair.
     * @return The slot.
     */
    [[nodiscard]] std::size_t slot_of(const Pair& pair) const;

    /**
     * @brief Returns whether a copy is at a token end: at the start, or with every byte of its token read.
     * @param position The copy's position.
     * @return True when the copy may end or begin a token.
     */
    [[nodiscard]] bool is_at_end(const Position& position) const;

    /**
     * @brief Explores depth-first every node a source leads to that no earlier source led to: enters a node the first
     *        time a step reaches it, holding its steps until the last of them is followed, and then leaves it.
     * @param source The source, not entered.
     */
    void descend(Node_t source);

    /**
     * @brief Reads the one byte a node can read, the next byte of a copy inside its token, both copies reading it,
     *        interning the pairs reached and adding a step to each; the node is not one ending both copies, so one copy
     *        is inside its token.
     * @param node The node read from, one copy inside its token.
     * @param steps The steps of the nodes on the path, the node's added last, the nodes they reach in the order found.
     */
    void expand(std::size_t node, std::vector<Node_t>& steps);

    /**
     * @brief Returns the tokens a copy at a token end may begin beside a copy inside its token, before adjacency:
     *        in the live graph those one of whose spelling and the bytes the inside copy has still to read is a prefix
     *        of the other, deciding them once per position, and in the stopped graph those beginning with its next
     *        byte.
     * @param inside The position of the copy inside its token.
     * @return The tokens, ascending.
     */
    [[nodiscard]] std::span<const Token_t> choices(const Position& inside);

    /**
     * @brief Returns one copy's readings of a byte, the positions after it: inside its token the token's next byte, and
     *        at a token end the first byte of every choice that may follow the token just ended.
     * @param position The copy's position.
     * @param byte The byte read.
     * @param choices The tokens a copy at a token end may begin, ascending, each beginning with the byte.
     * @return The positions after the byte, none when the copy cannot read it.
     */
    [[nodiscard]] std::vector<Position> readings(
            const Position& position, unsigned char byte, std::span<const Token_t> choices);

    /**
     * @brief Returns whether the encoding of two canonical tokens' spellings together is the two tokens, read off their
     *        traces once per pair and kept in the adjacency tables when there are tables, and each time otherwise.
     * @param first The first token.
     * @param second The second token.
     * @return True when the second token may follow the first in an encoding.
     */
    [[nodiscard]] bool is_adjacent(Token_t first, Token_t second);

    /**
     * @brief Leaves a node whose last step is followed, finding it live when it ends both copies or a step of it
     *        reaches a live node, and keeping a live node with its steps to live nodes.
     *
     * Every node the node's steps reach has been left, and so decided, except a node still on the path, and a step to
     * such a node closes a cycle. No node of a cycle is live. Every step of a cycle is marked, since a step that is not
     * leaves the two copies at one offset in tokens of one length, from where they read on together until both tokens
     * end, at a leaf, or one cannot read. A live node of a cycle would therefore put the whole cycle in the marked
     * part, which is acyclic without an effective self-pair. So a step to a node on the path reaches no live node, and
     * a node none of whose steps reaches a node found live is not live.
     * @param node The node left.
     * @param steps The node's steps, the nodes they reach in the order found.
     */
    void leave(Node_t node, std::span<const Node_t> steps);

    /**
     * @brief The canonical tokens of the table.
     */
    Vocabulary vocabulary_{};

    /**
     * @brief The part of the overlap graph explored.
     */
    Overlap_graph graph_{};

    /**
     * @brief The pair each node reads as, by node, in blocks.
     */
    Pairs pairs_{};

    /**
     * @brief Whether each node ends both copies at a token end, by node.
     */
    std::vector<bool> accepting_{};

    /**
     * @brief Whether the exploration has entered each node, by node.
     */
    std::vector<bool> entered_{};

    /**
     * @brief Whether each node left so far leads to a node ending both copies, by node.
     */
    std::vector<bool> live_{};

    /**
     * @brief The interned pairs, a table of node numbers placed by the hash of each node's pair: a power of two of
     *        slots, at most half of them holding a node and every other no_node, a pair found by probing linearly from
     *        the slot of its hash to its node or to the first empty slot.
     */
    std::vector<Node_t> interned_{};

    /**
     * @brief The number of steps found so far, out of every node expanded.
     */
    std::size_t step_count_{};

    /**
     * @brief The live nodes, in the order left.
     */
    std::vector<Node_t> live_nodes_{};

    /**
     * @brief The steps of each live node to live nodes, by the node's place among the live nodes.
     */
    Edges live_steps_{};

    /**
     * @brief Whether the encoding of each pair of canonical tokens has been read off their traces, by the first token's
     *        place times the number of canonical tokens plus the second's, empty when the bits of the two tables would
     *        come to more than the budget.
     */
    std::vector<bool> asked_{};

    /**
     * @brief Whether the encoding of each pair of canonical tokens asked so far is the two tokens, placed as asked_ is.
     */
    std::vector<bool> adjacent_{};

    /**
     * @brief The live graph's choices beside each position inside a token asked so far.
     */
    std::unordered_map<Position, std::vector<Token_t>, Position_hash> comparable_{};
};

Exploration::Exploration(Vocabulary vocabulary, const Overlap_graph graph, const std::size_t budget)
    : vocabulary_{std::move(vocabulary)}, graph_{graph}
{
    const auto pair_count{vocabulary_.count * vocabulary_.count};

    // Two tables of a bit for every pair of canonical tokens, a quarter of a byte a pair.
    const auto table_bytes{(pair_count + 3) / 4};

    if (table_bytes > budget)
    {
        return;
    }

    asked_.assign(pair_count, false);
    adjacent_.assign(pair_count, false);
}

void Exploration::explore()
{
    for (const auto symbol : vocabulary_.named)
    {
        const auto& spelling{vocabulary_.spellings[symbol]};

        for (const auto token : beginning_with(vocabulary_.trie, spelling))
        {
            const auto prepended{position_of(token, spelling.size())};

            std::ignore = intern({.base = {}, .prepended = prepended});
        }
    }

    // No step reaches a source, whose base copy is at the start, so each is entered here.
    const auto source_count{static_cast<Node_t>(pairs_.size())};

    for (Node_t source{0}; source < source_count; ++source)
    {
        descend(source);
    }

    live_steps_.firsts.push_back(live_steps_.ends.size());
}

Node_t Exploration::intern(const Pair& pair)
{
    if (2 * (pairs_.size() + 1) > interned_.size())
    {
        grow_interned();
    }

    const auto slot{slot_of(pair)};

    const auto found{interned_[slot]};

    if (found != no_node)
    {
        return found;
    }

    if (pairs_.size() >= std::numeric_limits<Node_t>::max())
    {
        throw std::runtime_error{"ripple_radius: the overlap graph would grow past 2^32 - 1 nodes"};
    }

    const auto node{static_cast<Node_t>(pairs_.size())};

    const auto accepting{is_at_end(pair.base) && is_at_end(pair.prepended)};

    interned_[slot] = node;
    pairs_.push_back(pair);
    accepting_.push_back(accepting);
    entered_.push_back(false);
    live_.push_back(false);

    return node;
}

void Exploration::grow_interned()
{
    const auto slot_count{std::bit_ceil(2 * (pairs_.size() + 1))};

    interned_.assign(slot_count, no_node);

    for (Node_t node{0}; node < pairs_.size(); ++node)
    {
        const auto slot{slot_of(pairs_[node])};

        interned_[slot] = node;
    }
}

std::size_t Exploration::slot_of(const Pair& pair) const
{
    const auto mask{interned_.size() - 1};

    const auto hash{Pair_hash{}(pair)};

    auto slot{hash & mask};

    while (interned_[slot] != no_node && pairs_[interned_[slot]] != pair)
    {
        slot = (slot + 1) & mask;
    }

    return slot;
}

bool Exploration::is_at_end(const Position& position) const
{
    return position.token == no_token || position.read == vocabulary_.spellings[position.token].size();
}

void Exploration::descend(const Node_t source)
{
    std::vector<Visit> path{};
    std::vector<Node_t> steps{};

    const auto enter{[this, &path, &steps](const Node_t node) {
        entered_[node] = true;
        path.push_back({.node = node, .first = steps.size(), .followed = 0});

        // A node ending both copies is a common token boundary, past which the two encodings agree, so it is a leaf.
        if (!accepting_[node])
        {
            expand(node, steps);
        }
    }};

    enter(source);

    while (!path.empty())
    {
        auto& [node, first, followed]{path.back()};

        const auto next{first + followed};

        if (next == steps.size())
        {
            const std::span held{steps};

            leave(node, held.subspan(first));
            steps.resize(first);
            path.pop_back();

            continue;
        }

        const auto target{steps[next]};

        ++followed;

        if (!entered_[target])
        {
            enter(target);
        }
    }
}

void Exploration::expand(const std::size_t node, std::vector<Node_t>& steps)
{
    // The node's pair, read from a copy while interning grows the pairs.
    const auto [base, prepended]{pairs_[node]};

    // A copy inside its token reads that token's next byte, the one byte the node reads.
    const auto& inside{is_at_end(base) ? prepended : base};

    const auto& [token, read]{inside};

    const auto byte{static_cast<unsigned char>(vocabulary_.spellings[token][read])};

    const auto choices_beside{choices(inside)};

    const auto base_readings{readings(base, byte, choices_beside)};
    const auto prepended_readings{readings(prepended, byte, choices_beside)};

    step_count_ += base_readings.size() * prepended_readings.size();

    for (const auto& base_next : base_readings)
    {
        for (const auto& prepended_next : prepended_readings)
        {
            const auto target{intern({.base = base_next, .prepended = prepended_next})};

            steps.push_back(target);
        }
    }
}

std::span<const Token_t> Exploration::choices(const Position& inside)
{
    const auto& [token, read]{inside};

    const std::string_view spelling{vocabulary_.spellings[token]};

    const auto unread{spelling.substr(read)};

    if (graph_ == Overlap_graph::stopped)
    {
        return beginning_with(vocabulary_.trie, unread.substr(0, 1));
    }

    const auto [entry, inserted]{comparable_.try_emplace(inside)};

    auto& [position, tokens]{*entry};

    if (inserted)
    {
        tokens = comparable_to(vocabulary_.trie, unread);
    }

    return tokens;
}

std::vector<Position> Exploration::readings(
        const Position& position, const unsigned char byte, const std::span<const Token_t> choices)
{
    const auto& [token, read]{position};

    if (!is_at_end(position))
    {
        const auto& spelling{vocabulary_.spellings[token]};

        if (static_cast<unsigned char>(spelling[read]) != byte)
        {
            return {};
        }

        return {{.token = token, .read = read + 1}};
    }

    std::vector<Position> found{};

    for (const auto next : choices)
    {
        if (token != no_token && !is_adjacent(token, next))
        {
            continue;
        }

        found.push_back(position_of(next, 1));
    }

    return found;
}

bool Exploration::is_adjacent(const Token_t first, const Token_t second)
{
    const auto& traces{vocabulary_.traces};

    if (asked_.empty())
    {
        return encode_as_themselves(traces[first], traces[second], vocabulary_.ranks);
    }

    const auto& places{vocabulary_.places};

    const auto place{places[first] * vocabulary_.count + places[second]};

    if (asked_[place])
    {
        return adjacent_[place];
    }

    const auto adjacent{encode_as_themselves(traces[first], traces[second], vocabulary_.ranks)};

    asked_[place] = true;
    adjacent_[place] = adjacent;

    return adjacent;
}

void Exploration::leave(const Node_t node, const std::span<const Node_t> steps)
{
    const auto is_live{[this](const Node_t target) -> bool { return live_[target]; }};

    const auto live{accepting_[node] || std::ranges::any_of(steps, is_live)};

    if (!live)
    {
        return;
    }

    live_[node] = true;
    live_nodes_.push_back(node);
    live_steps_.firsts.push_back(live_steps_.ends.size());
    std::ranges::copy_if(steps, std::back_inserter(live_steps_.ends), is_live);
}

std::size_t Exploration::steps() const
{
    return step_count_;
}

Live_part Exploration::live_part() &&
{
    interned_ = decltype(interned_){};
    asked_ = decltype(asked_){};
    adjacent_ = decltype(adjacent_){};
    comparable_ = decltype(comparable_){};

    const auto live_count{live_nodes_.size()};

    // The place of each live node among the live nodes.
    std::vector places(pairs_.size(), no_node);

    for (Node_t place{0}; place < live_count; ++place)
    {
        places[live_nodes_[place]] = place;
    }

    // The live nodes in the order the search finds them, by place, and each one's number in that order, by place.
    std::vector<Node_t> order{};
    std::vector numbers(live_count, no_node);

    const auto number_of{[&order, &numbers](const Node_t place) {
        if (numbers[place] == no_node)
        {
            numbers[place] = static_cast<Node_t>(order.size());
            order.push_back(place);
        }

        return numbers[place];
    }};

    // The sources, the nodes whose base copy is at the start, begin the search.
    for (std::size_t node{0}; node < pairs_.size(); ++node)
    {
        if (live_[node] && pairs_[node].base.token == no_token)
        {
            std::ignore = number_of(places[node]);
        }
    }

    std::vector<Pair> pairs{};
    std::vector<bool> accepting{};
    Edges steps{};

    pairs.reserve(live_count);
    accepting.reserve(live_count);
    steps.firsts.reserve(live_count + 1);
    steps.ends.reserve(live_steps_.ends.size());

    for (std::size_t head{0}; head < order.size(); ++head)
    {
        const auto place{order[head]};

        const auto node{live_nodes_[place]};

        pairs.push_back(pairs_[node]);
        accepting.push_back(accepting_[node]);
        steps.firsts.push_back(steps.ends.size());

        for (const auto target : edges_of(live_steps_, place))
        {
            const auto number{number_of(places[target])};

            steps.ends.push_back(number);
        }
    }

    steps.firsts.push_back(steps.ends.size());

    return {std::move(vocabulary_.spellings), std::move(pairs), std::move(accepting), std::move(steps)};
}

/**
 * @brief Decides the origin radius of a merge table over an alphabet of symbols: the first effective self-pair when the
 *        merges taken in rank order meet one, and otherwise the radius and the mirrored constant the overlap graph
 *        gives, with the number of steps of the graph explored.
 * @param merges The merge table in rank order.
 * @param symbols The alphabet's symbols, each spelled by its bytes, numbered in order.
 * @param graph The part of the overlap graph explored.
 * @param budget The most bytes the bits of the two adjacency tables come to.
 * @return The radius with the mirrored constant when finite, otherwise the first effective self-pair, and the steps.
 * @throws std::invalid_argument If the alphabet holds a symbol twice, or a merge names a part the vocabulary so far
 *         does not carry, or a product it already carries.
 */
[[nodiscard]] Explored_radius radius_over(
        const std::span<const Merge> merges, const std::span<const std::string> symbols, const Overlap_graph graph,
        const std::size_t budget)
{
    const auto table{table_of(merges, symbols)};

    auto [useful, ranks, traces, self_pair]{stages_of(table)};

    if (self_pair)
    {
        return {.radius = Effective_self_pair{.rank = *self_pair}, .steps = 0};
    }

    auto spellings{spellings_of(merges, symbols)};

    auto vocabulary{vocabulary_of(table, merges, std::move(spellings), useful, std::move(ranks), std::move(traces))};

    Exploration exploration{std::move(vocabulary), graph, budget};

    exploration.explore();

    const auto steps{exploration.steps()};

    const auto live_part{std::move(exploration).live_part()};

    auto ripple{live_part.ripple()};

    return {.radius = std::move(ripple), .steps = steps};
}

} // namespace

Ripple_radius ripple_radius(const std::span<const Merge> merges)
{
    return ripple_radius_with_graph(merges, Overlap_graph::live);
}

Ripple_radius ripple_radius_with_graph(const std::span<const Merge> merges, const Overlap_graph graph)
{
    return ripple_radius_with_budget(merges, graph, ripple_radius_adjacency_budget);
}

Ripple_radius ripple_radius_with_budget(
        const std::span<const Merge> merges, const Overlap_graph graph, const std::size_t budget)
{
    const auto symbols{byte_alphabet()};

    return radius_over(merges, symbols, graph, budget).radius;
}

Ripple_radius ripple_radius(const std::span<const Merge> merges, const std::string_view alphabet)
{
    return ripple_radius_with_graph(merges, alphabet, Overlap_graph::live);
}

Ripple_radius ripple_radius_with_graph(
        const std::span<const Merge> merges, const std::string_view alphabet, const Overlap_graph graph)
{
    return ripple_radius_with_budget(merges, alphabet, graph, ripple_radius_adjacency_budget);
}

Ripple_radius ripple_radius_with_budget(
        const std::span<const Merge> merges, const std::string_view alphabet, const Overlap_graph graph,
        const std::size_t budget)
{
    const auto symbols{characters_of(alphabet)};

    return radius_over(merges, symbols, graph, budget).radius;
}

std::size_t overlap_graph_steps(const std::span<const Merge> merges, const Overlap_graph graph)
{
    const auto symbols{byte_alphabet()};

    return radius_over(merges, symbols, graph, ripple_radius_adjacency_budget).steps;
}

} // namespace munch::verifier
