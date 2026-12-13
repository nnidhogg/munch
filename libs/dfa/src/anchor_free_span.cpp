#include "munch/dfa/anchor_free_span.hpp"

#include <algorithm>
#include <array>
#include <concepts>
#include <cstddef>
#include <cstdint>
#include <deque>
#include <map>
#include <numeric>
#include <optional>
#include <ranges>
#include <set>
#include <span>
#include <stdexcept>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include "munch/dfa/split_window.hpp"

namespace munch::dfa
{
namespace
{
/**
 * @brief A state as the walk stores it: narrowed, since a node holds a set of them and the graph holds many nodes.
 */
using State_t = std::uint32_t;

/**
 * @brief Orders the vertices of a graph so that every edge leads forward, which a graph with a cycle does not admit.
 *
 * A vertex is placed once every vertex with an edge into it has been placed, so a vertex on a cycle, or past one, is
 * never placed and the order comes back short.
 * @param count The number of vertices, numbered from zero.
 * @param successors Returns the vertices the edges out of the given one lead to.
 * @return The vertices in an order every edge respects, or std::nullopt when the graph has a cycle.
 */
template <typename Successors>
    requires std::invocable<Successors, std::size_t>
[[nodiscard]] std::optional<std::vector<std::size_t>> forward_order(const std::size_t count, Successors successors)
{
    std::vector<std::size_t> incoming(count, 0);

    for (std::size_t vertex{0}; vertex < count; ++vertex)
    {
        for (const auto target : successors(vertex))
        {
            ++incoming[target];
        }
    }

    std::vector<std::size_t> order{};

    for (std::size_t vertex{0}; vertex < count; ++vertex)
    {
        if (incoming[vertex] == 0)
        {
            order.push_back(vertex);
        }
    }

    for (std::size_t at{0}; at < order.size(); ++at)
    {
        for (const auto target : successors(order[at]))
        {
            --incoming[target];

            if (incoming[target] == 0)
            {
                order.push_back(target);
            }
        }
    }

    if (order.size() < count)
    {
        return std::nullopt;
    }

    return order;
}

/**
 * @brief The walk behind anchor_free_span(): a guessed marking of the input read one byte at a time, beside a guessed
 *        stretch that no window may anchor.
 *
 * The marking is the two-part position the other decisions carry, the run of the segment being read and the runs of
 * segments already closed, kept so that a later accept on one refutes the guessed close. A window anchors a position
 * inside its occurrence, at the origin, rather than at the byte just read, so it is seen only once its last byte
 * arrives, as many bytes after the position it anchors as the window runs past its origin. So the walk guesses where
 * the stretch begins and ends and refuses any window that anchors a position inside it: it needs to know only how far
 * back the stretch began and ended, both capped at the most bytes any window runs past its origin, and which windows
 * can still complete, the longest suffix of the input that begins one. No byte is kept. The byte case is this with a
 * width of one.
 */
class Span_walk
{
public:
    /**
     * @brief Takes a certified inventory, checking it against the simulator it is for.
     *
     * The walk borrows the inventory, which outlives it within the one anchor_free_span() call, and keeps nothing else
     * of what it is handed: the simulator comes back with decide().
     * @param simulator The simulator the inventory was certified by.
     * @param inventory The certified windows and their origins.
     * @throws std::invalid_argument If a window is empty or uncertified at its stated origin.
     */
    Span_walk(const Simulator& simulator, std::span<const Certified_pair> inventory);

    /**
     * @brief Decides the anchor-free span.
     *
     * A token of unbounded length settles it alone: no certified origin falls inside a token, since the input's own
     * boundaries would contradict the certificate there, so such a token carries anchor-free runs as long as it is.
     * Otherwise every token is bounded and the product graph is built, where it stays bounded too. A node from which no
     * input can be completed is dropped first, since a stretch that never finishes is not a stretch of any input; a
     * cycle of anchor-free exits among the nodes that remain is exactly an unbounded answer; and otherwise the longest
     * run is a fixed point over an acyclic graph.
     * @param simulator The simulator whose tables the walk reads, the one the inventory was checked against.
     * @return The exact supremum, or std::nullopt when it is unbounded.
     */
    [[nodiscard]] std::optional<std::size_t> decide(const Simulator& simulator) const;

private:
    /**
     * @brief Where the input read so far stands to the guessed stretch.
     */
    enum class Phase : std::uint8_t
    {
        /**
         * @brief The stretch has not begun.
         */
        before,

        /**
         * @brief The byte read lies in the stretch.
         */
        inside,

        /**
         * @brief The stretch has ended, and a window completing later can still anchor inside it.
         */
        after,

        /**
         * @brief The stretch has ended and no window can reach back into it.
         */
        settled
    };

    /**
     * @brief A node of the product graph: the marking's state and the stretch's.
     */
    struct Node
    {
        /**
         * @brief Ordered member by member, so nodes key the map of nodes found.
         */
        auto operator<=>(const Node&) const = default;

        /**
         * @brief The state of the segment being read.
         */
        std::size_t reading{};

        /**
         * @brief The states of the closed segments still alive, sorted and distinct.
         */
        std::vector<State_t> closed{};

        /**
         * @brief The longest suffix of the input that begins some window, as an index into the walk's prefixes.
         */
        std::uint32_t prefix{};

        /**
         * @brief Where the stretch stands.
         */
        Phase phase{Phase::before};

        /**
         * @brief How far back the stretch began, capped at the reach; meaningful inside it and after it.
         */
        std::uint32_t since_start{};

        /**
         * @brief How far back the stretch ended, below the reach; meaningful after it.
         */
        std::uint32_t since_end{};
    };

    /**
     * @brief What the prefix tree does on a byte: the prefix it moves to, and how far back from the byte each window
     *        completed by it anchors, ascending.
     */
    struct Move
    {
        /**
         * @brief The prefix moved to, as an index into the walk's prefixes.
         */
        std::uint32_t prefix{};

        /**
         * @brief How far back each completed window anchors, ascending.
         */
        std::vector<std::size_t> ages{};
    };

    /**
     * @brief A node's index in the product graph, which the edges name nodes by.
     */
    using Index_t = std::uint32_t;

    /**
     * @brief An out-edge of the product graph, in 32 bits: the node entered in 31, whether the byte read lies in the
     *        stretch in the last, so a graph holds fewer than 2^31 nodes.
     */
    struct Edge
    {
        /**
         * @brief The node entered.
         */
        Index_t target : 31 {};

        /**
         * @brief Whether the byte read lies in the stretch.
         */
        Index_t inside : 1 {};
    };

    /**
     * @brief The product graph: the nodes in the order found, the start node first, and their out-edges, held in one
     *        array node after node.
     */
    struct Graph
    {
        /**
         * @brief Returns a node's out-edges.
         * @param at The node's index.
         * @return Its edges, in the order found.
         */
        [[nodiscard]] std::span<const Edge> out(Index_t at) const;

        /**
         * @brief The nodes, by index.
         */
        std::vector<Node> nodes{};

        /**
         * @brief Every node's out-edges, node after node in index order.
         */
        std::vector<Edge> edges{};

        /**
         * @brief Where each node's out-edges begin in edges, by index, and after the last node's, where they end.
         */
        std::vector<std::size_t> first{};
    };

    /**
     * @brief Returns whether some token is arbitrarily long: a cycle among the live states, every one of which the
     *        start reaches through live states alone.
     * @param simulator The simulator whose tables the walk reads.
     * @return True when such a cycle exists.
     */
    [[nodiscard]] static bool unbounded_token(const Simulator& simulator);

    /**
     * @brief Builds the product graph breadth first from the start node.
     * @param simulator The simulator whose tables the walk reads.
     * @return Every reachable node with its out-edges.
     */
    [[nodiscard]] Graph explore(const Simulator& simulator) const;

    /**
     * @brief Picks one byte per class of bytes the walk cannot tell apart: the same transition from every state and the
     *        same folded byte, so one edge stands for the class.
     * @param simulator The simulator whose tables the walk reads.
     * @return The representatives, ascending.
     */
    [[nodiscard]] std::vector<unsigned char> representatives(const Simulator& simulator) const;

    /**
     * @brief Returns the node every walk starts from: the initial state, nothing closed, the empty prefix, no stretch
     *        yet.
     * @param simulator The simulator whose tables the walk reads.
     * @return That node.
     */
    [[nodiscard]] static Node start(const Simulator& simulator);

    /**
     * @brief Advances the marking by one byte, optionally closing the segment being read first.
     *
     * Closing first is what puts a window's origin at the start of a token, which is what the certificate says about
     * it. A closed run that reaches acceptance refutes the guess and kills the node; one with no transition is simply
     * forgotten.
     * @param simulator The simulator whose tables the walk reads.
     * @param node The node advanced from.
     * @param mark Whether the segment being read closes before the byte.
     * @param byte The byte read.
     * @return The advanced node, or std::nullopt where the reading run has no transition or a guess is refuted.
     */
    [[nodiscard]] static std::optional<Node> read(const Simulator& simulator, Node node, bool mark, unsigned char byte);

    /**
     * @brief Returns the prefix tree's move from a prefix on a byte.
     * @param prefix The prefix's index.
     * @param byte The byte read.
     * @return The move.
     */
    [[nodiscard]] const Move& move(std::uint32_t prefix, unsigned char byte) const;

    /**
     * @brief Returns the stretch's next phases on a byte whose completed windows anchor the given ages back.
     *
     * Before the stretch, the byte may begin it unless a window anchors the byte itself. Inside, the byte may extend it
     * unless a window anchors a position from its start to the byte, or be the first byte after it unless one anchors a
     * position inside it. After it, the walk refuses any window that anchors inside it, until no window can reach back
     * that far.
     * @param node The node advanced from.
     * @param ages How far back from the byte the windows completed by it anchor, ascending.
     * @return Each next node's stretch fields, with whether the byte lies in the stretch.
     */
    [[nodiscard]] std::vector<std::pair<Node, bool>> stretch(
            const Node& node, const std::vector<std::size_t>& ages) const;

    /**
     * @brief Returns the nodes an input can be finished from: those that reach a node whose reading run accepts, found
     *        by walking the edges backwards from the accepting ones.
     * @param simulator The simulator whose tables the walk reads.
     * @param graph The product graph.
     * @return One flag per node, by index.
     */
    [[nodiscard]] static std::vector<bool> endable(const Simulator& simulator, const Graph& graph);

    /**
     * @brief Returns the longest stretch: the most edges inside it along a path among the endable nodes, or nothing
     *        when those edges carry a cycle of bytes inside the stretch, which is a stretch with no end.
     * @param graph The product graph.
     * @param finishing The endable nodes.
     * @return The supremum, or std::nullopt when it is unbounded.
     */
    [[nodiscard]] static std::optional<std::size_t> longest_stretch(
            const Graph& graph, const std::vector<bool>& finishing);

    /**
     * @brief The certified windows and their origins, borrowed; every byte of a window folds to itself, so the windows
     *        read as the folded bytes do.
     */
    std::span<const Certified_pair> inventory_{};

    /**
     * @brief The most bytes any window runs past its origin, its width less one less the origin: how far back from its
     *        last byte a window can anchor.
     */
    std::size_t reach_{0};

    /**
     * @brief Each byte as the prefix tree reads it: itself when some window contains it, else one stand-in from outside
     *        the windows' alphabet, so the walk does not multiply its nodes by bytes no window can see.
     */
    std::array<char, Simulator::symbol_count> fold_{};

    /**
     * @brief Every prefix of every window, the empty one first, which the nodes name by index, each a view of the
     *        window it begins.
     */
    std::vector<std::string_view> prefixes_{};

    /**
     * @brief The prefix tree's move from each prefix on each folded byte, computed as the walk first needs it.
     */
    mutable std::map<std::pair<std::uint32_t, char>, Move> moves_{};
};

Span_walk::Span_walk(const Simulator& simulator, const std::span<const Certified_pair> inventory)
    : inventory_{inventory}
{
    std::set<char> present{};

    for (const auto& [window, origin] : inventory)
    {
        if (window.empty() || origin >= window.size())
        {
            throw std::invalid_argument{"anchor_free_span: a window is empty or its origin lies outside it"};
        }

        if (is_split_window(simulator, window) != std::optional<std::size_t>{origin})
        {
            throw std::invalid_argument{"anchor_free_span: a window is not certified at the stated origin"};
        }

        const auto age{window.size() - 1 - origin};

        reach_ = std::max(reach_, age);

        present.insert(window.begin(), window.end());
    }

    const auto absent{[&present](const std::size_t value) { return !present.contains(static_cast<char>(value)); }};

    const auto values{std::views::iota(std::size_t{0}, Simulator::symbol_count)};

    const auto first_absent{std::ranges::find_if(values, absent)};

    const auto stand_in{first_absent == values.end() ? std::nullopt : std::optional{static_cast<char>(*first_absent)}};

    for (std::size_t value{0}; value < Simulator::symbol_count; ++value)
    {
        const auto byte{static_cast<char>(value)};

        fold_[value] = stand_in && !present.contains(byte) ? *stand_in : byte;
    }

    std::set<std::string_view> prefixes{std::string_view{}};

    for (const auto& [window, origin] : inventory)
    {
        for (std::size_t length{1}; length <= window.size(); ++length)
        {
            prefixes.insert(window.substr(0, length));
        }
    }

    prefixes_.assign(prefixes.begin(), prefixes.end());
}

std::optional<std::size_t> Span_walk::decide(const Simulator& simulator) const
{
    // With no window every position is anchor-free, so the span is as long as inputs can be: unbounded when some token
    // matches, since a match repeats, and zero when none does. The compiled start state never accepts, so it is live
    // exactly when some token matches.
    if (inventory_.empty())
    {
        if (simulator.is_live(simulator.init_state()))
        {
            return std::nullopt;
        }

        return 0;
    }

    if (unbounded_token(simulator))
    {
        return std::nullopt;
    }

    const auto graph{explore(simulator)};

    const auto finishing{endable(simulator, graph)};

    // No input is tokenizable at all, so no stretch exists.
    if (!finishing.front())
    {
        return 0;
    }

    return longest_stretch(graph, finishing);
}

bool Span_walk::unbounded_token(const Simulator& simulator)
{
    const auto live_successors{[&simulator](const std::size_t state) {
        std::vector<std::size_t> targets{};

        if (!simulator.is_live(state))
        {
            return targets;
        }

        for (std::size_t value{0}; value < Simulator::symbol_count; ++value)
        {
            const auto next{simulator.step(state, static_cast<unsigned char>(value))};

            if (next && simulator.is_live(*next))
            {
                targets.push_back(*next);
            }
        }

        return targets;
    }};

    const auto order{forward_order(simulator.state_count(), live_successors)};

    return !order;
}

Span_walk::Graph Span_walk::explore(const Simulator& simulator) const
{
    Graph graph{.nodes = {start(simulator)}, .edges = {}, .first = {}};

    std::map<Node, Index_t> index{{start(simulator), 0}};

    const auto add_edge{[&graph, &index](Node target, const bool inside) {
        const auto number{static_cast<Index_t>(graph.nodes.size())};

        const auto [entry, added]{index.try_emplace(std::move(target), number)};

        const auto& [node, entered]{*entry};

        if (added)
        {
            graph.nodes.push_back(node);
        }

        // Every edge is added while its source is expanded, so a node's edges follow those of the nodes before it.
        graph.edges.push_back(Edge{.target = entered, .inside = inside});
    }};

    const auto follow{[&](const Node& node, const unsigned char byte, const bool mark) {
        if (mark && !simulator.is_accepting(node.reading))
        {
            return;
        }

        auto next{read(simulator, node, mark, byte)};

        if (!next)
        {
            return;
        }

        const auto& [prefix, ages]{move(node.prefix, byte)};

        next->prefix = prefix;

        for (auto [target, inside] : stretch(*next, ages))
        {
            add_edge(std::move(target), inside);
        }
    }};

    const auto bytes{representatives(simulator)};

    for (Index_t at{0}; at < graph.nodes.size(); ++at)
    {
        const auto node{graph.nodes[at]};

        graph.first.push_back(graph.edges.size());

        for (const auto byte : bytes)
        {
            for (const auto mark : {false, true})
            {
                follow(node, byte, mark);
            }
        }
    }

    graph.first.push_back(graph.edges.size());

    return graph;
}

std::span<const Span_walk::Edge> Span_walk::Graph::out(const Index_t at) const
{
    const auto begin{first[at]};

    const auto count{first[at + 1] - begin};

    return std::span{edges}.subspan(begin, count);
}

std::vector<unsigned char> Span_walk::representatives(const Simulator& simulator) const
{
    std::vector<unsigned char> bytes{};

    for (const auto& symbol_class : simulator.symbol_classes())
    {
        std::set<char> folds{};

        for (const auto byte : symbol_class)
        {
            const auto [position, inserted]{folds.insert(fold_[byte])};

            if (inserted)
            {
                bytes.push_back(byte);
            }
        }
    }

    std::ranges::sort(bytes);

    return bytes;
}

Span_walk::Node Span_walk::start(const Simulator& simulator)
{
    return {.reading = simulator.init_state(), .closed = {}};
}

std::optional<Span_walk::Node> Span_walk::read(
        const Simulator& simulator, Node node, const bool mark, const unsigned char byte)
{
    if (mark)
    {
        node.closed.push_back(static_cast<State_t>(node.reading));

        node.reading = simulator.init_state();
    }

    const auto next{simulator.step(node.reading, byte)};

    if (!next)
    {
        return std::nullopt;
    }

    node.reading = *next;

    std::vector<State_t> survived{};

    for (const auto state : node.closed)
    {
        const auto moved{simulator.step(state, byte)};

        if (!moved)
        {
            continue;
        }

        if (simulator.is_accepting(*moved))
        {
            return std::nullopt;
        }

        survived.push_back(static_cast<State_t>(*moved));
    }

    std::ranges::sort(survived);

    const auto duplicates{std::ranges::unique(survived)};

    survived.erase(duplicates.begin(), duplicates.end());

    node.closed = std::move(survived);

    return node;
}

const Span_walk::Move& Span_walk::move(const std::uint32_t prefix, const unsigned char byte) const
{
    const auto key{std::pair{prefix, fold_[byte]}};

    if (const auto found{moves_.find(key)}; found != moves_.end())
    {
        const auto& [found_key, found_move]{*found};

        return found_move;
    }

    std::string seen{prefixes_[prefix]};

    seen += fold_[byte];

    Move result{};

    for (const auto& [window, origin] : inventory_)
    {
        if (seen.ends_with(window))
        {
            const auto age{window.size() - 1 - origin};

            result.ages.push_back(age);
        }
    }

    std::ranges::sort(result.ages);

    // The longest suffix of what was read that begins a window: every window ending later passes through it.
    for (std::size_t drop{0}; drop <= seen.size(); ++drop)
    {
        const auto suffix{std::string_view{seen}.substr(drop)};

        const auto at{std::ranges::lower_bound(prefixes_, suffix)};

        if (at == prefixes_.end() || *at != suffix)
        {
            continue;
        }

        const auto position{std::ranges::distance(prefixes_.begin(), at)};

        result.prefix = static_cast<std::uint32_t>(position);

        break;
    }

    const auto [entry, added]{moves_.emplace(key, std::move(result))};

    const auto& [entry_key, entry_move]{*entry};

    return entry_move;
}

std::vector<std::pair<Span_walk::Node, bool>> Span_walk::stretch(
        const Node& node, const std::vector<std::size_t>& ages) const
{
    const auto cap{static_cast<std::uint32_t>(reach_)};

    const auto anchors{[&ages](const std::size_t low, const std::size_t high) {
        const auto in_range{[low, high](const std::size_t age) { return low <= age && age <= high; }};

        return std::ranges::any_of(ages, in_range);
    }};

    const auto with{[&node](const Phase phase, const std::uint32_t since_start, const std::uint32_t since_end) {
        auto next{node};

        next.phase = phase;

        next.since_start = since_start;

        next.since_end = since_end;

        return next;
    }};

    std::vector<std::pair<Node, bool>> out{};

    switch (node.phase)
    {
    case Phase::before:
        out.emplace_back(with(Phase::before, 0, 0), false);

        if (!anchors(0, 0))
        {
            out.emplace_back(with(Phase::inside, 0, 0), true);
        }

        break;

    case Phase::inside:
    {
        const auto since_start{std::min(node.since_start + 1, cap)};

        if (!anchors(0, since_start))
        {
            out.emplace_back(with(Phase::inside, since_start, 0), true);
        }

        if (!anchors(1, since_start))
        {
            const auto ended{cap > 0 ? with(Phase::after, since_start, 0) : with(Phase::settled, 0, 0)};

            out.emplace_back(ended, false);
        }

        break;
    }

    case Phase::after:
    {
        const auto since_start{std::min(node.since_start + 1, cap)};

        const auto since_end{node.since_end + 1};

        if (!anchors(since_end + 1, since_start))
        {
            const auto later{since_end < cap ? with(Phase::after, since_start, since_end) : with(Phase::settled, 0, 0)};

            out.emplace_back(later, false);
        }

        break;
    }

    case Phase::settled:
        out.emplace_back(with(Phase::settled, 0, 0), false);

        break;
    }

    return out;
}

std::vector<bool> Span_walk::endable(const Simulator& simulator, const Graph& graph)
{
    const auto count{graph.nodes.size()};

    // The edges reversed into one array: the sources of the edges into each node, in index order, from where its own
    // begin, which a count of each node's incoming edges places.
    std::vector<std::size_t> first_into(count + 1, 0);

    for (const auto edge : graph.edges)
    {
        ++first_into[edge.target + 1];
    }

    std::partial_sum(first_into.cbegin(), first_into.cend(), first_into.begin());

    std::vector<Index_t> into(graph.edges.size());

    auto next_into{first_into};

    for (Index_t at{0}; at < count; ++at)
    {
        for (const auto edge : graph.out(at))
        {
            into[next_into[edge.target]] = at;

            ++next_into[edge.target];
        }
    }

    std::vector<bool> finishing(graph.nodes.size(), false);

    std::deque<Index_t> pending{};

    for (Index_t at{0}; at < graph.nodes.size(); ++at)
    {
        if (simulator.is_accepting(graph.nodes[at].reading))
        {
            finishing[at] = true;

            pending.push_back(at);
        }
    }

    while (!pending.empty())
    {
        const auto at{pending.front()};

        pending.pop_front();

        const auto sources{std::span{into}.subspan(first_into[at], first_into[at + 1] - first_into[at])};

        for (const auto source : sources)
        {
            if (finishing[source])
            {
                continue;
            }

            finishing[source] = true;

            pending.push_back(source);
        }
    }

    return finishing;
}

std::optional<std::size_t> Span_walk::longest_stretch(const Graph& graph, const std::vector<bool>& finishing)
{
    const auto inside_endable{[&finishing](const Edge& edge) { return edge.inside && finishing[edge.target]; }};

    const auto stretch_successors{[&graph, &finishing, &inside_endable](const std::size_t at) {
        std::vector<std::size_t> targets{};

        if (!finishing[at])
        {
            return targets;
        }

        for (const auto& edge : graph.out(static_cast<Index_t>(at)) | std::views::filter(inside_endable))
        {
            targets.push_back(edge.target);
        }

        return targets;
    }};

    const auto order{forward_order(graph.nodes.size(), stretch_successors)};

    if (!order)
    {
        return std::nullopt;
    }

    std::vector<std::size_t> run(graph.nodes.size(), 0);

    for (const auto at : *order)
    {
        for (const auto target : stretch_successors(at))
        {
            run[target] = std::max(run[target], run[at] + 1);
        }
    }

    return std::ranges::max(run);
}

} // namespace

std::optional<std::size_t> anchor_free_span(const Simulator& simulator)
{
    // The certified bytes as width-one windows at origin zero, which is what the general walk reduces to.
    std::vector<std::string> bytes{};

    for (std::size_t value{0}; value < Simulator::symbol_count; ++value)
    {
        const auto byte{static_cast<char>(value)};

        if (simulator.is_split_point(byte))
        {
            bytes.emplace_back(1, byte);
        }
    }

    std::vector<Certified_pair> inventory{};

    inventory.reserve(bytes.size());

    for (const auto& window : bytes)
    {
        inventory.push_back({.window = window, .origin = 0});
    }

    const Span_walk walk{simulator, inventory};

    return walk.decide(simulator);
}

std::optional<std::size_t> anchor_free_span(const Simulator& simulator, const std::span<const Certified_pair> inventory)
{
    const Span_walk walk{simulator, inventory};

    return walk.decide(simulator);
}

} // namespace munch::dfa
