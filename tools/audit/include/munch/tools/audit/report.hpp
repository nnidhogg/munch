#ifndef MUNCH_TOOLS_AUDIT_INCLUDE_MUNCH_TOOLS_AUDIT_REPORT_HPP
#define MUNCH_TOOLS_AUDIT_INCLUDE_MUNCH_TOOLS_AUDIT_REPORT_HPP

#include <cstddef>
#include <functional>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

#include "munch/core/lexer.hpp"
#include "munch/dfa/boundary_search.hpp"
#include "munch/tools/audit/price.hpp"
#include "munch/tools/audit/token_set.hpp"

/**
 * @brief What the library decides about one token set, Report, gathered by audit(), with the blame() it holds and the
 *        sentence it opens with, verdict(); and the report rendered as text, render(), and as JSON, json(), with a
 *        scanner's options as the report's own row, options_row() and options_json(), text as a JSON string,
 *        json_string(), the ending a noun takes for a count, plural(), the window limit tried unless told otherwise,
 *        default_window_limit, and the most windows the window span is decided over, span_window_cap.
 *
 * Two units implement it: report.cpp decides, over the lexer's tables, and report_render.cpp writes what was decided.
 */
namespace munch::tools::audit
{
/**
 * @brief The longest window audit() tries unless told otherwise; four is the planners' own limit.
 */
constexpr std::size_t default_window_limit{3};

/**
 * @brief The most certified windows the window span is decided over once each class is expanded to its bytes; beyond it
 *        the span is left undecided and the report says so, since the walk's node count can grow with every window when
 *        every token is bounded.
 */
constexpr std::size_t span_window_cap{1U << 17U};

/**
 * @brief One certified split window, over the class representatives the report enumerates.
 */
struct Certified_window
{
    /**
     * @brief The window's bytes, each the representative of its byte class.
     */
    std::string window{};

    /**
     * @brief The origin the window certifies.
     */
    std::size_t origin{};
};

/**
 * @brief Why a candidate byte does not certify: a token consumes it mid-token.
 *
 * The byte is a candidate because the initial state consumes it, so it can begin a token; it fails because some live
 * state consumes it too, on the way to the token named here, after the input given, which is a shortest one reaching
 * that state. What is exempt is the entry into the initial state before any input, not the state: where a nonempty
 * input returns to it, the scan stands in it mid-token, and the input given is then a shortest one that returns.
 */
struct Blame
{
    /**
     * @brief The byte that does not certify.
     */
    unsigned char byte{};

    /**
     * @brief The token whose match path consumes it mid-token.
     */
    std::size_t token{};

    /**
     * @brief The least in byte order of the shortest inputs after which that path consumes the byte.
     */
    std::string after{};
};

/**
 * @brief What the library decides about one token set, gathered for a reader who did not write it.
 *
 * Bytes are the certificates a planner cuts at; windows the ones it falls back to, enumerated over one representative
 * per byte class so the count is of distinct behaviors rather than of byte strings; the core is what every window must
 * contain; the spans price the plan; lag and rescue-freeness are the recovery figures; and the blame says, for every
 * byte that could have certified, which token stopped it and how.
 */
struct Report
{
    /**
     * @brief Whether some token matches the empty string, in which case the set was decided through its positive-width
     *        equivalent.
     */
    bool nullable{};

    /**
     * @brief The bytes certified exactly: every occurrence begins a token.
     */
    std::vector<unsigned char> exact{};

    /**
     * @brief The bytes certified once the discarded tokens are deleted from both streams.
     */
    std::vector<unsigned char> modulo{};

    /**
     * @brief The tokens the modulo certificate deletes, by id: the rules read as returning nothing. Filled only when
     *        the set was given as patterns, and shown so that a misread action is visible.
     */
    std::vector<std::size_t> discarded{};

    /**
     * @brief The byte classes the windows were enumerated over, bytes every state moves alike on, each ascending and
     *        the classes in order of their lowest byte; every byte is in one of them.
     */
    std::vector<std::vector<unsigned char>> classes{};

    /**
     * @brief The width the window enumeration went up to.
     */
    std::size_t window_limit{};

    /**
     * @brief The certified windows over class representatives, shortest first.
     */
    std::vector<Certified_window> windows{};

    /**
     * @brief The number of certified windows once each representative stands for every byte of its class, the windows
     *        an input can actually show; std::nullopt when they are more than a count can hold, where the report says
     *        so with the bound rather than printing the number a wrap left behind.
     */
    std::optional<std::size_t> window_count{};

    /**
     * @brief The proved mandatory core, empty when none is.
     */
    std::string mandatory_core{};

    /**
     * @brief The anchor-free span over the certified bytes, std::nullopt when unbounded.
     */
    std::optional<std::size_t> byte_span{};

    /**
     * @brief The anchor-free span over the certified windows, std::nullopt when unbounded; absent when the windows were
     *        too many to decide over.
     */
    std::optional<std::optional<std::size_t>> window_span{};

    /**
     * @brief The lag, std::nullopt when unbounded.
     */
    std::optional<std::size_t> lag{};

    /**
     * @brief The rescue search: a shortest completely tokenizable input on which the scan rolls back, empty when none
     *        exists or the search stopped at its cap, and which of the two.
     */
    dfa::Rescue rescue{};

    /**
     * @brief Why each candidate byte that does not certify exactly fails, one entry per byte and token.
     */
    std::vector<Blame> blame{};

    /**
     * @brief What it would cost to make the bytes worth asking about certify: the newline, and every byte certified
     *        modulo discarded tokens but not exactly. Filled only when the set was given as patterns.
     */
    std::vector<Pricing> prices{};
};

/**
 * @brief Audits a token set given as patterns, which is what lets the report price its edits as well.
 * @param set The token set.
 * @param window_limit The longest window tried.
 * @return The report, prices included.
 */
[[nodiscard]] Report audit(const Token_set& set, std::size_t window_limit = default_window_limit);

/**
 * @brief Audits a token set given as patterns along with its compiled form, which the report reads in place of
 *        compiling the set, the prices still compiling the sets they edit.
 * @param set The token set.
 * @param lexer The token set compiled, as compile() returns it.
 * @param window_limit The longest window tried.
 * @return The report, prices included.
 */
[[nodiscard]] Report audit(
        const Token_set& set, const core::Lexer& lexer, std::size_t window_limit = default_window_limit);

/**
 * @brief Audits a compiled token set.
 *
 * Every figure is the library's own decision over the lexer's tables; nothing here is estimated. The window enumeration
 * is the one cost that grows with the grammar: it tries every string of class representatives up to the limit, and the
 * limit is a parameter for that reason.
 * @param lexer The token set.
 * @param window_limit The longest window tried.
 * @return The report.
 */
[[nodiscard]] Report audit(const core::Lexer& lexer, std::size_t window_limit = default_window_limit);

/**
 * @brief Returns why each candidate byte that does not certify exactly fails: for every byte the start state consumes
 *        live, each token consuming it mid-token, with a shortest input reaching the consuming state.
 *
 * Every token whose match path holds the byte is named, not only the shortest of them: the state a shorter token
 * accepts in is where a longer token's scan stands after the same bytes, so a longer token's accepting state lying
 * beyond a shorter one's makes both consume the byte mid-token, and an author who narrows only the shorter one has not
 * freed the byte.
 *
 * A re-entrant start state blames itself, after a shortest nonempty input that returns to it: the exemption belongs to
 * the entry before any input, where a byte begins a token, and a start state an input reaches again stands mid-token
 * there like any other. The library's byte certificate withdraws that exemption on the same condition,
 * Simulator::init_reentrant(), so the blame names a consumer for every candidate the certificate refuses.
 * @param lexer The token set.
 * @return The blame, by byte then token.
 */
[[nodiscard]] std::vector<Blame> blame(const core::Lexer& lexer);

/**
 * @brief Renders a report as text, the verdict first and then one section per question.
 * @param report The report.
 * @param name The name to print for a token id, the rule's returned expression or its pattern for a flex file.
 * @return The text.
 */
[[nodiscard]] std::string render(const Report& report, const std::function<std::string(std::size_t)>& name);

/**
 * @brief Returns the report's answer in one sentence: whether a cut has a certificate, of what kind, and where to read
 *        on. A certificate found is a certificate; none found among the windows is the conservative model's finding up
 *        to the width tried, which the sentence says, since the exact decision may certify a window the model refuses.
 * @param report The report.
 * @return The sentence.
 */
[[nodiscard]] std::string verdict(const Report& report);

/**
 * @brief Renders a report as JSON, one object with a member per figure, token ids paired with their names.
 *
 * Byte strings, the windows, the core and the blame's inputs, are JSON strings holding each byte as the code point of
 * its value, so a reader recovers the bytes exactly; spans are numbers, or the string "unbounded", or for the window
 * span the string "undecided" when the windows were too many.
 * @param report The report.
 * @param name The name to print for a token id.
 * @return The JSON text, no trailing newline.
 */
[[nodiscard]] std::string json(const Report& report, const std::function<std::string(std::size_t)>& name);

/**
 * @brief Renders a scanner's options as the report's own row, the one that says what the reading was governed by.
 *
 * The options are the file's: flex's `%option` words, re2c's configurations, the `#[logos]` keys, and what a reader
 * notes of its own, the Unicode version a logos scanner's classes were taken from among them. Several of them change
 * the language a rule matches, `case-insensitive` and `encoding:utf8` among them, so the report names them beside the
 * figures they governed.
 * @param options The scanner's options, in the order the reader recorded them.
 * @return The row, its newline included; empty when the scanner declared none.
 */
[[nodiscard]] std::string options_row(const std::vector<std::string>& options);

/**
 * @brief Renders a scanner's options as the JSON array of its account, each option one string.
 * @param options The scanner's options, in the order the reader recorded them.
 * @return The JSON text, `[]` when the scanner declared none.
 */
[[nodiscard]] std::string options_json(const std::vector<std::string>& options);

/**
 * @brief Returns text as a JSON string, the quote, the backslash and the controls escaped; a byte beyond ASCII stands
 *        as it is where it is part of a well-formed UTF-8 sequence, the text being UTF-8, and is escaped as the code
 *        point of its value where it is not, so that the document is JSON whatever bytes a path or a name holds; a byte
 *        string's rendering in the report escapes every such byte as the code point of its value.
 * @param text The text.
 * @return The JSON text, quotes included.
 */
[[nodiscard]] std::string json_string(std::string_view text);

/**
 * @brief Returns the ending a noun takes for a count.
 * @param count The count.
 * @return Nothing for one, `s` for any other.
 */
[[nodiscard]] constexpr std::string_view plural(const std::size_t count) noexcept
{
    return count == 1 ? "" : "s";
}

} // namespace munch::tools::audit

#endif // MUNCH_TOOLS_AUDIT_INCLUDE_MUNCH_TOOLS_AUDIT_REPORT_HPP
