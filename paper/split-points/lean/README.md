# The split-points paper in Lean 4

A Lean 4 formalization of "Certified Split Points for Parallel Lexing: Exact and Modulo Discarded Tokens"
(arXiv:2608.03473v5): the scanner and the certificate of Sections 3 and 4 with every numbered statement and example;
certification modulo discarded tokens, the coalesced test and safety modulo `I` of Section 5, with Theorems 3 and 4,
Propositions 2 to 4 and their token sets; the automata of the exact decision, Lemmas 4 to 8, and the equivalence of
safety with three products that Theorem 5 rests on; the reduction of Theorem 6 over six symbols and coded over three,
with one kept and one discarded kind and with a single kind; the families of Propositions 5 and 6 with their state
counts, and the upper bounds that follow them; the buffer scanner of Theorem 7; the sweeps and the planner of
Section 6; and the rule on tokens behind
Section 7. It proves the paper's mathematics, not munch's C++ implementation, which it neither compiles nor calls, and
it proves no complexity class and no running time: `COVERAGE.md` maps each formalized paper item to its declaration
and lists what is out of scope and why, `FAITHFULNESS.md` checks each Lean statement against the paper's, and
`NOTES.md` records what the formalization shows about the paper's statements.

## Versions

| Tool    | Version                                                               |
| ------- | --------------------------------------------------------------------- |
| elan    | 4.5.0                                                                 |
| Lean    | 4.36.0 (`leanprover/lean4:v4.36.0`, the stable release on 2026-11-25) |
| mathlib | `v4.36.0`, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`        |

The sources use the Lean module system. Mathlib supplies lemmas, tactics and some structures, such as its
nondeterministic automata and free groups, and is never compiled here: `lake exe cache get` downloads its build.

## Build and verify

    lake exe cache get      # once, about 7 GB under .lake
    sh scripts/verify.sh

`scripts/verify.sh` hashes the inputs into `checks/inputs.sha256`, which is committed so that the split-windows
formalization can record it beside its own inputs, scans the sources, comments included, for `sorry`, `axiom`,
`native_decide` and the other words that would let a proof bypass the kernel, checks that `COVERAGE.md` and `Audit.lean`
are the files `scripts/coverage.py` generates from the labels in `SplitPoints/Manuscript.lean`, builds with every
warning an error and with mathlib's syntax linters on, runs `Lint.lean`, which applies Batteries' environment linters to
every declaration and mathlib's text linters to every module, runs `Audit.lean`, which prints the axioms of every
manuscript theorem and sweeps every declaration of the development, and writes `checks/statements.txt`, the elaborated
statement of every manuscript theorem and of every definition it reaches, committed so that a change to a statement
shows in its diff. The build fails on any warning, and verification fails on any linter finding or axiom other than
`propext`, `Classical.choice` and `Quot.sound`. The build uses four threads unless `LEAN_NUM_THREADS` says otherwise.

The mathlib build under `.lake` is large and read often, so where the checkout lives on a slow file system, `.lake` can
be a symbolic link to a directory on a faster one, made before fetching the cache.

## Layout

| Module                                | Content                                                                               |
| ------------------------------------- | ------------------------------------------------------------------------------------- |
| `SplitPoints/Automaton.lean`          | The token automaton, its run as an `Option`-valued fold, `Q⁺` and runs in `A⁺`        |
| `SplitPoints/Match.lean`              | Matches and the longest match, declaratively, and their behavior under prefixes       |
| `SplitPoints/Scanner.lean`            | The executable scanner `tok`, its specification `tok_cases`, the relation `Tokenizes` |
| `SplitPoints/Boundary.lean`           | `con`, boundaries, complete tokenization, token cover, prefix stability (Lemma 2)     |
| `SplitPoints/Certificate.lean`        | Definitions 1 and 2, Lemmas 1 and 3, Proposition 1, Corollary 2                       |
| `SplitPoints/Split.lean`              | Theorem 1 and Corollary 1, over chunks and then over offsets                          |
| `SplitPoints/Characterization.lean`   | Theorem 2 with its counterexample                                                     |
| `SplitPoints/Check.lean`              | Closure arguments that reduce liveness and certification to finite checks             |
| `SplitPoints/Examples.lean`           | The four automata of Sections 4.1 and 4.2                                             |
| `SplitPoints/Utf8.lean`               | The UTF-8 instance of Section 4                                                       |
| `SplitPoints/Derive.lean`             | The two sweeps that compute `Q⁺` and the certificate sweep, over a finite automaton   |
| `SplitPoints/Minimization.lean`       | The scanner's state equivalence against Myhill-Nerode equivalence                     |
| `SplitPoints/Modulo.lean`             | `π_I`, `T(q)`, Definitions 3, 4 and 5                                                 |
| `SplitPoints/ModuloSound.lean`        | A cut inside a token, Theorems 3 and 4, Propositions 2 and 3                          |
| `SplitPoints/ModuloCheck.lean`        | Finite checks for the notions of Section 5 on a concrete automaton                    |
| `SplitPoints/ModuloExamples.lean`     | The token sets of Section 5 and of Section 6.1                                        |
| `SplitPoints/ModuloDerive.lean`       | The sweeps that decide Definitions 3 and 4 and the equivalence `≡_I`                  |
| `SplitPoints/CompleteScans.lean`      | The automaton `S` of Lemma 4                                                          |
| `SplitPoints/FailedScans.lean`        | The automaton `F` of Lemma 5                                                          |
| `SplitPoints/KeptOutput.lean`         | The code of kept streams and the automaton `S_out` of Lemma 7                         |
| `SplitPoints/Decision.lean`           | The products `P_L`, `P_R`, `P_O`, Lemma 6 and the equivalence behind Theorem 5        |
| `SplitPoints/OutputEquality.lean`     | Lemma 8, with delays in the free group                                                |
| `SplitPoints/Reduction.lean`          | The reduction of Theorem 6 over six symbols                                           |
| `SplitPoints/Coding.lean`             | Its coding over three symbols                                                         |
| `SplitPoints/Exponential.lean`        | The family of Proposition 5 and the fooling-set bound for nondeterministic automata   |
| `SplitPoints/FiveSymbols.lean`        | The family of Proposition 6                                                           |
| `SplitPoints/ScanBounds.lean`         | The reachable states of `S` and `F` and their counts                                  |
| `SplitPoints/SmallerScans.lean`       | The smaller automaton for the complete scans                                          |
| `SplitPoints/SmallerFailedScans.lean` | The smaller automaton for the failed scans, and the bounds at `f = 1`                 |
| `SplitPoints/Literal.lean`            | The buffer scanner of Theorem 7 and listed vocabularies                               |
| `SplitPoints/Planner.lean`            | The planner of Section 6                                                              |
| `SplitPoints/Applicability.lean`      | The certificate as a rule on tokens, and the severed block comment                    |
| `SplitPoints/Manuscript.lean`         | Every statement under the paper's label                                               |

`SplitPoints.lean` imports the layer of Sections 3 and 4 only, which is what a development that builds on this one
needs; the later layers import more of mathlib, and `SplitPoints/Manuscript.lean` imports them all. The library is
built from every module under `SplitPoints/`.

## Conventions

The alphabet, the state set and the token set are arbitrary types. Each notion has one definition for proofs and, where
an example needs to compute, one executable definition joined to it by a single lemma: the scanner is the function
`tok`, specified by `tok_cases` and equal to the relation `Tokenizes` by `tokenizes_iff`. No general theorem rests on an
executable definition; only the closed examples evaluate one, in the kernel. The examples are closed statements about
small automata, proved by case analysis on their states and symbols and by kernel evaluation of the scans. Finiteness
is assumed only where an item needs it: the sweeps, the counts and the bound of Lemma 8. The nondeterministic automata
of Section 5.2 are step relations with explicit runs, and their sets of obligations are sets of states, so Lemmas 4 to
7 hold for arbitrary state types.

The sources follow mathlib's style guide and naming conventions: lines of at most 100 columns, a titled module docstring
in every file and a docstring on every definition, theorem, instance and structure field, `UpperCamelCase` for types and
predicates, `lowerCamelCase` for other definitions and `snake_case` for theorems. Names that transcribe the paper's
notation keep its capitals, such as the states `P` and `D` of a construction or the words `S` and `U`; the manuscript
statements keep the paper's labels.
