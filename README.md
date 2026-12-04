# **Munch**

<p align="center">
  <img src="https://img.shields.io/badge/C%2B%2B-23-blue.svg" alt="C++23">
  <img src="https://github.com/nnidhogg/munch/actions/workflows/ci.yml/badge.svg" alt="CI">
  <img src="https://github.com/nnidhogg/munch/actions/workflows/codeql.yml/badge.svg" alt="CodeQL">
  <img src="https://codecov.io/gh/nnidhogg/munch/branch/master/graph/badge.svg" alt="Coverage">
  <img src="https://img.shields.io/github/license/nnidhogg/munch" alt="License">
  <img src="https://img.shields.io/github/v/release/nnidhogg/munch?include_prereleases&sort=semver" alt="Release">
  <a href="https://doi.org/10.5281/zenodo.21752996">
    <img src="https://zenodo.org/badge/915800531.svg" alt="DOI">
  </a>
</p>

`munch` is a **modern C++23 library** for building lexical analyzers. It scans serially, and splits a large input
across threads wherever the token set proves that splitting cannot change the token stream, so the parallel scan is
certified rather than speculated and needs no fixup pass. Not every token set proves it, and the library says which do.
Tokens are defined with a small regex-like combinator DSL, compiled through Thompson construction, subset construction,
and DFA minimization by Moore partition refinement, then executed by a cache-optimized table simulator. There are no
predefined tokens or grammars. You describe the language, and the library builds the automaton.

It is also fast. On the [engine comparison](docs/benchmarks.md#comparison-with-other-engines) it measures as the
quickest of the run-time-built lexers there, C++ and Rust alike, on both benchmark corpora, and is the only one of them
with a threaded row at all; compile-time code generation measures ahead of it, and the one generator threaded there
leans on a hand analysis of the single token set it was given. Splitting at certified boundaries scales strongly and
reproduces the serial token stream exactly on completely tokenizable input, with a serial-prefix guarantee on malformed
input. Where a token set certifies nothing, which several conventional grammars do, the library says so and scans
serially rather than speculating.

The tables the scanner runs on also answer a few questions about the token set, worked out once and then queried in
constant time: which bytes are safe to split an input at, which short byte windows are safe when no single byte is,
where a scan can resume after an error on a proved boundary rather than a guessed one, and whether two token sets ever
cut the same input differently. The first two make parallel chunking safe without speculation; the last makes a
tokenizer change checkable against every input instead of against a test corpus.

The name is pronounced /mʌntʃ/, like the English *munch*, after the maximal munch rule every lexer lives by.

## **Features**

- **Fully User-Defined Tokens**

  No built-in keyword or literal set. Every token is a pattern plus a priority you register yourself, so the library
  adapts to any language or custom syntax without forking it.

- **Regex-like Combinators, Not a Regex String**

  Token patterns are built from composable, typed combinator functions (`concat`, `choice`, `plus`, `kleene`,
  `optional`, `exact`, `at_least`, `range`, `any_of`, `text`) instead of a parsed regex string. Patterns are checked by
  the compiler and can be built, stored, and reused as ordinary C++ values. `utf8::range` matches Unicode code point
  ranges by expanding them into byte sequences, so the engine itself stays byte-oriented.

- **A Real Automata Pipeline, Not a Backtracking Matcher**

  Each pattern becomes an NFA (Thompson construction, a choice of literals a trie), is determinized (subset
  construction) and minimized on its own, then all patterns are recombined and the whole lexer is determinized and
  minimized once more. Matching follows one transition per byte examined and never backtracks among alternatives; after
  a failed longer match, longest match resumes at the last accepting position and re-reads what lies past it, as
  [docs/limits.md](docs/limits.md) describes.

- **A Simulator Built for Throughput**

  The minimized DFA is compiled into flat transition tables with input symbols grouped into equivalence classes, so
  advancing the automaton on a character is one table read rather than a hash lookup or a graph walk. See
  [docs/benchmarks.md](docs/benchmarks.md).

- **Two Tokenization Layers**

  A low-level `core::Lexer` for single-shot, longest-match tokenization over an iterator range or container, and a
  `tools::tokenizer::Tokenizer` on top of it that streams a whole input into a sequence of tokens with position tracking
  and structured errors, plus a `Mode_tokenizer` for context-dependent languages that holds several lexers as modes over
  one input. Both carry a seek escape hatch for hand-scanned tokens and a scanner for C++ raw string literals; only the
  flat one reaches the parallel path, through `lexer()`.

- **An Auditor for Other Generators' Scanners**

  `munch-audit` reads a flex, re2c, ANTLR 4 or logos file and reports what the library decides about its token set,
  per start condition: the certified bytes and windows, the anchor-free span, which rule blocks each candidate byte,
  what it would cost to certify one, and, given an input, how often the certificates cut it. See
  [docs/audit.md](docs/audit.md).

- **Graphviz Export for Debugging**

  Any NFA or DFA the library builds can be dumped to Graphviz DOT and rendered to SVG, which is how the diagrams in
  [docs/debugging.md](docs/debugging.md) were produced.

- **Lightweight to Integrate**

  Builds as static libraries by default (`BUILD_SHARED_LIBS` is honored) with `FetchContent`-managed dependencies. Add
  it with `add_subdirectory`, or install it and `find_package(munch)`; either way, link `munch::munch`. The installed
  package is self-contained, with no third-party dependencies in its public headers.

## **Getting Started**

### **Requirements**

- A C++23 compiler; GCC and Clang on Linux are the toolchains built and tested (GCC 13.3 and Clang 19 in CI). Clang 18
  and older cannot compile the tokenizer: libstdc++'s `<expected>` requires `__cpp_concepts >= 202002L`, which Clang
  first reports in 19. GCC 13 has no native `<mdspan>`, which `external/mdspan` (the Kokkos reference implementation)
  supplies via `FetchContent`.
- CMake 3.20.6+.
- python3 at test time only: three tests invoke it, the two recovery cross-checks under `tools/probes` and the
  repair-profile generator under `paper/panic-mode/checks`. Without it CTest cannot run the three, skips the four
  comparisons that depend on the generator's setup, and lists all seven as failed in its summary; the library and every
  other target build and test without python.
- Everything else (`boost.config`/`describe`/`mp11`/`container_hash`, `mdspan`, `googletest`) is fetched by CMake at
  configure time; there is nothing to install manually. Pass `-DUSE_SYSTEM_BOOST=ON` / `-DUSE_SYSTEM_GTEST=ON` to use
  system packages instead.

### **Building the Project**

```bash
cmake -S . -B build
cmake --build build -j 8
```

Build in `Release` for anything performance-sensitive. The default `CMAKE_BUILD_TYPE` is `Release` when unset, but an
existing `build/` directory keeps whatever type it was first configured with.

## **A First Lexer**

A complete program, from token kinds to a match. The identifier pattern shares its prefix with the two keywords, and the
lower priority value wins where several patterns accept the same input:

```cpp
#include <cstdint>
#include <iostream>
#include <string>

#include <munch/core/builder.hpp>
#include <munch/regex/regex.hpp>

using namespace munch;
using namespace munch::core;
using namespace munch::regex;

int main()
{
    enum class Token_kind : uint8_t
    {
        Boolean,
        Char,
        Identifier,
        Integer_literal,
        Whitespace,
    };

    Builder builder;

    // Define tokens
    builder.add_token(text("boolean"), Token_kind::Boolean, 1);
    builder.add_token(text("char"), Token_kind::Char, 1);

    const auto identifier{concat(any_of(Set::alpha() + '_'), kleene(any_of(Set::alphanum() + '_')))};
    builder.add_token(identifier, Token_kind::Identifier, 4);

    builder.add_token(plus(any_of(Set::digits())), Token_kind::Integer_literal, 2);
    builder.add_token(plus(any_of(Set::whitespace())), Token_kind::Whitespace, 1);

    const auto lexer{builder.build()};

    // Tokenize input
    const std::string input = "boolean";
    const auto [token, consumed] = lexer.tokenize<Token_kind>(input);

    std::cout << "Token: " << (token ? std::to_string(static_cast<int>(*token)) : "None") << ", Consumed: "
              << consumed << '\n';

    return 0;
}
```

It prints `Token: 0, Consumed: 7`. Both `text("boolean")` and the identifier pattern match all seven bytes, and the
keyword wins the tie by its lower priority value; the same program with the input `booleans` reports the identifier.

## **Documentation**

The library is documented in `docs/`, one page per subject; the README is the entry.

- [docs/usage.md](docs/usage.md): consuming munch from CMake; token kinds, the combinators and `Set`, the `Builder`; the
  one-shot, batch and parallel entry points of `core::Lexer` with the certificates their planners rest on; the resumable
  `Tokenizer`; error recovery; the mode layer for context-dependent languages.
- [docs/limits.md](docs/limits.md): the library's scope, what every call guarantees, and the escape hatches.
- [docs/how_it_works.md](docs/how_it_works.md): the pipeline from combinators to a flat table, the modules that carry
  it, and where each lives in the tree.
- [docs/benchmarks.md](docs/benchmarks.md): the measured numbers, how the runs are collected and archived, the parallel
  scan at certified bytes and at certified windows, and the comparison with other engines;
  [docs/performance.md](docs/performance.md) explains why a library this small outruns engines orders of magnitude
  larger, and [docs/design.md](docs/design.md) collects the architectural decisions behind it.
- [docs/audit.md](docs/audit.md): `munch-audit`, which reads a flex, re2c, ANTLR 4 or logos file and reports what the
  library decides about its token set, per start condition, with the price of certifying a byte it does not certify.
- [docs/debugging.md](docs/debugging.md): dumping any NFA or DFA to Graphviz DOT, with the rendered automata of a
  keyword alternation, a floating-point literal and a minimization.
- [docs/research.md](docs/research.md): munch as a laboratory bench for studying tokenization, and the probe methodology
  that ships with the code.
- [docs/split_points.md](docs/split_points.md), [docs/split_windows.md](docs/split_windows.md),
  [docs/panic_mode.md](docs/panic_mode.md), [docs/certified_splitting.md](docs/certified_splitting.md),
  [docs/finitely_verifiable.md](docs/finitely_verifiable.md) and [docs/bpe_left_ripple.md](docs/bpe_left_ripple.md): the
  six technical reports, whose theorems the certificates, the window planner, the recovery layer and the verifier
  implement. Each mirrors its posted version word for word, [arXiv:2608.03473](https://arxiv.org/abs/2608.03473),
  [arXiv:2608.09761](https://arxiv.org/abs/2608.09761), [arXiv:2609.10600](https://arxiv.org/abs/2609.10600),
  [arXiv:2610.08854](https://arxiv.org/abs/2610.08854), [arXiv:2610.30168](https://arxiv.org/abs/2610.30168) and
  [arXiv:2611.13061](https://arxiv.org/abs/2611.13061), after a preface of its own, and the split-windows mirror adds
  the two parts its preface names as its own.

## **Testing**

Each automaton and scanner library under `libs/` has a GoogleTest suite in a `tests/` subdirectory, and the probes
under `tools/probes/` are self-checking executables; everything is registered with CTest, while the fuzz harnesses run
as their own CI job instead. To run the registered tests:

```bash
cd build
ctest --output-on-failure
```

Tests, the benchmark tool, and warnings-as-errors are enabled by default only when munch is the top-level project; a
build consuming munch through `add_subdirectory` gets none of them unless it opts in with `-DMUNCH_BUILD_TESTS=ON`,
`-DMUNCH_BUILD_BENCHMARK=ON`, or `-DMUNCH_WERROR=ON`.

Beyond the per-layer unit tests, the `dfa` and `core` suites include fixed-seed property tests: random DFAs check the
compiled simulator against the definition maps and minimization against the original language, and random pattern sets
check the whole pipeline against direct NFA simulation.

## **Versioning and Stability**

munch follows semantic versioning. The stable surface is what this README and [docs/usage.md](docs/usage.md) document:
the regex combinators with `Set`, `pattern::parse()` reading a generator's pattern into them, `utf8::range`,
`utf8::ranges`, and the `unicode` XID classes, `core::Builder` with `add_token()`, `build()`, `diagnose()`,
`set_state_limit()`, and `set_ignored_tokens()`, `core::determinize()`, `core::Lexer` with `Match`, `tokenize()`,
`tokenize_all()`, `is_split_point()`, `is_split_point_ignoring()`, `chunk_boundaries()`, and `tokenize_all_parallel()`,
and the `tools::tokenizer` layer. Breaking any of it bumps the major version; additions arrive in minor versions.

The mode layer joined that surface in 1.3.0: `core::Mode_builder`, `core::Mode_lexer`, `core::Mode_stack`,
`Mode_action` with its four kinds, the moded tokenizer's constructors taking a `Mode_lexer`, and `depth()`. So did
`Builder::set_token_payload()` and the three-argument `tokenize_all()` sink that delivers what it attaches. A sink
accepting both arities is called with two.

The window layer joined that surface in 1.4.0: `is_split_window()` and `chunk_boundaries_with_windows()`. The release
the split-windows paper evaluates, v1.3.3, ships no window-planning API.

The recovery layer joined that surface in 1.6.0: `next_certified_start()`, `next_certified_evidence()`,
`next_anchored_start()`, `minimal_repair()`, `lag()`, and `rescue_free()`, each under the contract its own documentation
states, evidence-order answers under preserved evidence and complete-repair invariance, the guarantee described under
[Error Recovery](docs/usage.md#error-recovery) that every completely tokenizable repair of the text before the evidence
places a token boundary at the answer.

Six decisions joined that surface in 2.0.0: `rescue()`, the exact rescue decision with its witness, which
`rescue_free()` answers as one bit, false also when the search stopped at its cap, the two cases `rescue()` tells apart;
`anchor_free_span()`, the exact supremum of the stretch no certified byte reaches or, given an inventory of windows, no
window of that inventory; `boundary_difference()`, whether two token sets cut any shared input differently, with the
shortest witness under its cap; `window_occurrence()`, whether a window occurs in some nonempty completely tokenizable
input, with the shortest such input under its cap, which tells a certified window from one certified vacuously;
`window_counterexample()`, whether some completely tokenizable input fails a window certificate, with the shortest such
input under its cap, which proves a certificate exact where `is_split_window()` answers for its model; and
`segmentation_difference()`, whether two token sets are the same segmentation function, domains and cuts alike, with the
shortest input they segment differently under its cap and the half it falls in. The five that search are declared
together in `munch/dfa/boundary_search.hpp`, one search over guessed token boundaries answering all of them. So did
`pattern::parse()` and the `munch-audit` command with the readers under it for flex, re2c, ANTLR 4 and logos files,
whose report is those decisions applied to another generator's token set; the readers accept what a token language can
say and refuse the rest by name. Decisions over a nullable token set are made on its positive-width equivalent, and
`rescue_free()` answers exactly where 1.6.0 documented it as sufficient only.

2.0.0 is a major version for one move and one weakened bound. The moded tokenizer is `Mode_tokenizer`, with the
constructors from a `Mode_lexer` or a list of lexers and the `set_mode()`, `depth()` and `mode()` that `Tokenizer`
carried before, and `Tokenizer` reads one `Lexer`: the pure lexer has its tokenizer and the moded lexer its own. A moded
user renames the type, includes `mode_tokenizer.hpp`, and changes nothing else: a caller-driven mode still survives
`reset()` and `load()`, and a grammar-driven one still rewinds with them. The bound: `set_state_limit()` promised a
transition table within the cap times the classes times four bytes, and it now allows one column more for a nullable
token set, whose positive-width equivalent adds a state determinization never discovers.

Three decisions joined that surface in 2.1.0, each forwarded by `core::Lexer`: `boundary_counterexample()`, whether a
gap of a window is a token boundary at every occurrence of the window in every completely tokenizable input, with the
shortest input holding an occurrence a token crosses there under its cap; `crossing_counterexample()`, whether a token
crosses the gap at every occurrence, with the shortest input holding an occurrence cut there under its cap, the two
together stating the window certificate exactly; and `boundary_profile()`, every gap of a window decided both ways,
before each byte and after the last, `absent` being a verdict on the window, proved by `window_occurrence()` under the
cap or by any gap whose two searches both exhaust without a witness, and given at every gap or at none, `must`, `never`
and `may` given only for a window some search has shown to occur, and `undetermined` where the cap stopped a search.
They are declared beside the others in `munch/dfa/boundary_search.hpp`, the two that search answered by the same search
over guessed token boundaries and the profile asking both at every gap. So did two options of `munch-audit`,
`--require-certified` and `--require-certified-modulo`, which require every audited scanner and condition to certify a
byte exactly or once the discarded tokens are deleted, and its exit status 3, when every one audited and one did not
certify a byte required of it.

`shortest_split_window()`, forwarded by `core::Lexer`, joined that surface in 2.2.0, and so did the verifier, at the
library level and forwarded by nothing: `verifier::Verifier`, a deterministic trim automaton over marked symbols
accepting exactly the marked strings of a policy, built from any transition table or by `verifier::armed_run()` from a
token set's DFA as the maximal-munch scan; and the four decisions over it, `miscovering()`, the window certificate
decided exactly with the shortest miscovering marked string, `boundary_gap()`, whether the distance between boundaries
is bounded, with the supremum or the lasso, `realizable()`, whether completion-preserving generation never strands, with
each state's admitted steps, and `divergence()`, whether two functional verifiers accept the same marked strings, with
the shortest diverging input of the first half that has one, the boundaries searched before the domain. Every witness
replays through `Verifier::step()`.

Two more decisions over the verifier joined that surface in 2.3.0, and two constructions of it: `dependence()`, whether
every cut a certified window places lets the prefix and the suffix each scan alone as the whole string segments them,
with the shortest marked string whose cut does not and the side or sides that fail; `chunk_dependence()`, whether every
chunk between the anchors of an inventory of certified pairs scans alone, with the shortest such string, its anchors and
the failing chunks; `verifier::merge_tower()`, the verifier of canonical byte-pair encoding over a merge table; and
`verifier::trie_chain()`, the verifier of two-mode WordPiece segmentation over its initial and continuation tokens.

Eight more decisions over the verifier joined that surface in 3.0.0, with a scanner over it, and a decision and a
construction over a merge table: `pinned_cut()`, the cut a byte of a window pins, the offset at which the token covering
the byte begins at every occurrence, a marked string with an occurrence where it begins elsewhere, or the window's
absence; `right_context()`, how far past a certified cut a worker must read for its tokens before the cut to be the
whole string's, with every context that fails, finite with a marked string at each, or unbounded with the threshold and
the period from which they repeat, a marked string at each below the threshold and a stem, a loop and a suffix pumping
each residue that fails; `fanout()`, the rank of a pair, how many configurations of the verifier's minimal automaton the
cut at its origin can carry, with each configuration; `smallest_fanout()`, the degree, the fewest configurations a cut
that recurs can carry, with the window that attains it and a stem, a loop and a suffix that pump it;
`shortest_fanout_windows()`, the shortest window of every rank bound; `relative_fanout()`, the classes of a pair's
configurations that the window's remaining bytes do not tell apart; `modulo_dependence()`, whether the cut at an offset
of a window, certified or not, keeps every token of a kind not discarded with its kind at its position when the prefix
and the suffix scan alone, with the shortest marked string whose cut does not, the sides that fail and the kept tokens
of the string and of the chunks, read off the kinds of the segments a verifier records, which `armed_run()` takes from
the DFA's tokens; `modulo_cuts()`, the same decision for every window over an alphabet up to a width at once, listing
the cuts that hold; `verifier::k_copy_scan()`, which cuts an input at the anchors of any inventory of pairs, runs one
copy of the scan per configuration each cut can carry and stitches the copies into the input's segmentation, a chunk
resolved at its own end where the policy's delay allows and at a later cut or the input's end otherwise;
`verifier::ripple_radius()`, how far a byte prepended to an input can change the tokens canonical byte-pair encoding
gives it, finite with the mirrored constant and, for each that is positive, an input attaining it, or infinite with the
first effective self-pair, the live overlap graph up to the token boundaries the two encodings share, in O(n^2) expected
time, n the table's size, while the bits of its two adjacency tables, a quarter byte for each pair of canonical tokens,
come to at most `verifier::ripple_radius_adjacency_budget`, 2^32 bytes, as on GPT-2's and cl100k_base's tables without
their merges of equal parts and the merges built on them, and past the budget, as on o200k_base's, in O(n + L S^2), S
the canonical tokens' total length and L the longest one's, quadratic in n over tokens of bounded length; and
`verifier::token_automaton()`, the token automaton of canonical byte-pair encoding over a merge table, built once, on
which an overload of `miscovering()` decides a window certificate without building the merge tower. An overload of each
of `merge_tower()`, `token_automaton()` and `ripple_radius()` over an alphabet of characters, read as their UTF-8 bytes,
joined it too, so that a character-level merge table such as SentencePiece's has the tower, the automaton and the
radius, counted in bytes. A third overload of `token_automaton()`, over an encoder's canonical tokens and pairs, joined
it with `verifier::encoder_divergence()`, so that a window certificate is decided for an encoder no merge table
reproduces, such as SentencePiece's loop where products share a score, and two encoders are compared, with a string of
at most 2L - 1 bytes they segment apart when they differ. `verifier::piece_set()` joined it with
`verifier::piece_cut()`, so that the cuts of every segmenter whose tokens are pieces of a finite set, Unigram's Viterbi
pass among them, are read off the vocabulary alone: a position that no occurrence of a piece straddles is a boundary of
every segmentation, found in one pass over an input, and a window decides its cut for every string it occurs in. Three
functions over a merge table joined it beside them: `verifier::rule_ceilings()`, the ceilings on the table's radii read
off its merges and its two right radii found exactly by chains of rules; `verifier::chunk_plan()`, which plans an
input's chunks for workers that each scan, encode or segment their chunk alone, each cut with the evidence that licenses
it, a supplied boundary, a certified window, the uniform window of the pinned-byte theorem or, over a piece set, a
position no piece straddles; and `verifier::window_density()`, whether the table's last-byte windows are dense, with the
density bound or a loop whose powers avoid every certified window. So did the `--repairs` option of `munch-audit`,
which, where a condition certifies no byte, tries every byte as a visible token of its own and, unless it already
certifies once the discarded tokens are deleted, as a discarded one, and reports each that certifies once added; the
`--window-pattern` option of `munch-audit`, which decides whether every window a pattern of bytes and wildcards stands
for certifies at one origin; the `--windows-modulo` option of `munch-audit`, which, where a condition certifies no byte
once the discarded tokens are deleted, reports the windows that certify a cut that way and not exactly; and the
`--obstruction` option of `munch-audit`, an experimental diagnostic which, where a condition certifies no byte, names
the degree and group of the verifier's relation monoid and the phase the group counts, the parity of a run of a's under
maximal munch over aa and a, the lack of a relation of rank one being the obstruction proved for prefix codes and
conjectured beyond them. 3.0.0 also bundles a Lean 4 grammar, `tools/audit/grammars/lean4.g4`, the core of Lean's
lexical structure with its nested comments and interpolated strings as modes, audited in [docs/audit.md](docs/audit.md)
and benchmarked on Mathlib in [docs/benchmarks.md](docs/benchmarks.md).

3.0.0 is a major version for two moves, which change include paths and namespaces, and for one change outside them, the
type of the inventory `anchor_free_span()` takes, and nothing else. Two of the verifier's names take the dfa library's
form as they move. The verifier, its decisions and its constructions are a library of their own, `munch_verifier`, built
on `munch_dfa`, with their headers under `munch/verifier/` and their names in namespace `munch::verifier`:
`verifier.hpp`, `verifier_decisions.hpp`, `merge_tower.hpp`, `trie_chain.hpp`, `k_copy_scan.hpp`, `ripple_radius.hpp`,
`token_automaton.hpp`, `piece_set.hpp`, `rule_ceilings.hpp`, `chunk_plan.hpp` and `window_density.hpp`. So
`munch/dfa/verifier.hpp` becomes `munch/verifier/verifier.hpp`, `dfa::Verifier` becomes `verifier::Verifier`,
`dfa::merge_tower()` becomes `verifier::merge_tower()`, and so on for every name those headers declare, while `libs/dfa`
keeps the lexing automata. The pattern parser is a library of its own too, `munch_pattern`, built on `munch_regex`, with
`parse.hpp` under `munch/pattern/` and `parse()`, `Parse_options`, `Syntax_error` and `Definitions_t` in namespace
`munch::pattern`, so `munch/regex/parse.hpp` becomes `munch/pattern/parse.hpp` and `regex::parse()` becomes
`pattern::parse()`, which leaves the regex library the combinators, the lowering to NFAs and the UTF-8 encoder the
scanner needs. For the moves a user changes the includes and the qualifications, and for those two names the uses the
next paragraph gives. `munch::munch` links both libraries, so a consumer of the umbrella target changes no link line,
and one that links the libraries one by one adds `munch::munch_verifier` or `munch::munch_pattern`. The release the
finitely-verifiable-segmentation report, [arXiv:2610.30168](https://arxiv.org/abs/2610.30168), cites, v2.3.0, has the
verifier and its constructions under `munch/dfa/` in namespace `munch::dfa`, as that report names them, and 3.0.0 moved
them to `munch/verifier/`.

The two names that take the dfa library's form give one concept one name and one order. The half a diverging input falls
in is `verifier::Separation_half`, with `domain` before `boundary` as `dfa::Separation_half` has them, where 2.3.0 named
it `dfa::Half` with `boundary` first, and `verifier::Divergence` holds `witness` before `half`, as `dfa::Separation`
does, so a binding of `divergence()` reads `const auto& [witness, half]` where it read `[half, witness]`. The change
outside the moves is the inventory that `dfa::anchor_free_span()` and `Lexer::anchor_free_span()` take, a span of
`dfa::Certified_pair`, a window and its origin as `verifier::Certified_pair` has them, in place of
`std::pair<std::string_view, std::size_t>`, so its entries name `.window` and `.origin` where they named `.first` and
`.second`.

Two decisions over a finite vocabulary joined that surface in 3.3.0, each with an overload over an alphabet of
characters: `verifier::vocabulary_window()`, whether a vocabulary scanned by maximal munch whose scanner never fails has
a certified split window that some completely tokenizable input contains, decided in polynomial time with a window of
polynomial length or two token prefixes that no word brings together, or, for an empty vocabulary, which has no window,
two empty prefixes; and `verifier::shortest_vocabulary_window()`, a shortest such window for every finite vocabulary, or
the proof that none exists, by an exact search exponential in the longest token's length alone under a budget of search
nodes, whose exhaustion it reports, where `shortest_split_window()` answers for the cloud model.

The supported platform is 64-bit Linux with GCC 13 or Clang 19 and newer, which is exactly what CI builds and tests on
x86-64 and ARM64, so both signednesses of plain `char` are exercised, and sanitizes and fuzzes on x86-64. Other
platforms, 32-bit ones included, may work but carry no promise; macOS specifically is known not to build, because
Apple's libc++ ships no `std::jthread` on any Xcode through 26 and the parallel scan keeps `jthread`, so that door opens
when Apple ships P0660. Semantic versioning covers source compatibility only. Taking the address of a library function,
or naming one of its template specializations, is outside that promise, since a minor version may add overloads to a
name. munch builds as static libraries by default and honors `BUILD_SHARED_LIBS`; either way the result is meant to be
compiled by the consumer, so no ABI stability is promised between any two versions.

The automata layers underneath (`munch::nfa`, `munch::dfa`) remain public for inspection, debugging, property testing,
and Graphviz export, but they exist to serve the pipeline and may evolve in minor releases: depend on them for tooling,
not for stability. The regex node types are likewise inspectable, but constructing them directly rather than through the
combinators is outside the stable surface. The result types of the decisions `core::Lexer` forwards, declared in
`munch/dfa/boundary_search.hpp`, `munch/dfa/separator.hpp` and `munch/dfa/split_window.hpp`, are on the stable surface,
as are `dfa::Certified_pair`, the entry of the inventory `anchor_free_span()` takes, declared in
`munch/dfa/anchor_free_span.hpp`, and `dfa::Dfa` as the argument of `verifier::armed_run()`, and the rest of
`munch::dfa` is not. The benchmark tools, the grammars bundled under `tools/audit/grammars/`, which are examples for the
audit tool, and the prose in `docs/` carry no compatibility promise, and performance numbers are measurements, not
contracts. Additions like the Unicode XID identifier classes arrive as new combinators without changing what exists (see
[docs/limits.md](docs/limits.md)).

## **License**

The source code is licensed under the terms of the MIT License. See the [LICENSE](LICENSE) file for details. The
generated Unicode identifier tables derive from the Unicode Character Database and are used under the Unicode License
v3; the complete notice is in [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md), installed alongside the package.

The technical reports and their figures, `paper/split-points/split-points.tex`, `paper/split-windows/split-windows.tex`,
`paper/panic-mode/panic-mode.tex`, `paper/certified-splitting/certified-splitting.tex`,
`paper/finitely-verifiable/finitely-verifiable.tex`, `paper/bpe-left-ripple/bpe-left-ripple.tex` and
`paper/figures/*.pdf`, are licensed under
[Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/) (CC BY 4.0), matching the
license they carry on arXiv as [arXiv:2608.03473](https://arxiv.org/abs/2608.03473),
[arXiv:2608.09761](https://arxiv.org/abs/2608.09761), [arXiv:2609.10600](https://arxiv.org/abs/2609.10600),
[arXiv:2610.08854](https://arxiv.org/abs/2610.08854), [arXiv:2610.30168](https://arxiv.org/abs/2610.30168) and
[arXiv:2611.13061](https://arxiv.org/abs/2611.13061). The benchmark archives under `paper/data/` are released under
[CC0 1.0](https://creativecommons.org/publicdomain/zero/1.0/): they are measurements rather than authorship, and
attribution on a throughput table serves no one. The programs that generate the figures are source code and are MIT like
the rest of the tree.

## **Author**

Developed and maintained by **Nicklas Nidhögg**, [nnidhogg](https://github.com/nnidhogg) on GitHub.
