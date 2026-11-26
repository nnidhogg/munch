# The split-windows paper in Lean 4

A Lean 4 formalization of "Certified Split Windows for Parallel Lexing: Recovering Boundaries Where No Byte Certifies"
(arXiv:2608.09761v4). It covers the definitions, the model and its soundness, the quotients and the chosen-origin
automaton, the two reductions with their families, the specializations, the factorization semantics, the exact class,
the armed-run automaton with the witnessed synthesis and the decision of global completeness, the boundary profile with
its decidability, the questions about a given window with their short contexts, reductions and extremal families, the
existence reductions with the length bound of Theorem 14 and Appendix A, and the examples, remarks and table rows that
are statements. It proves the paper's mathematics, not munch's C++ implementation, which it neither compiles nor calls.
No complexity class, running time or space bound is proved: where the paper proves a problem hard or easy, the
formalization proves the correctness of the construction, the length bounds and the state counts. `COVERAGE.md` maps
each formalized paper item to its declaration and lists what is out of scope; `FAITHFULNESS.md` checks each Lean
statement against the paper's; and `NOTES.md` records what the formalization shows about the paper's statements.

## Versions and the dependency on the split-points formalization

The toolchain and mathlib are those of the split-points formalization in `../../split-points/lean` (Lean 4.36.0, mathlib
`v4.36.0`), which formalizes Sections 3 and 4 of "Certified Split Points for Parallel Lexing: Exact and Modulo Discarded
Tokens" (arXiv:2608.03473v5). This project depends on it by path (`[[require]] name = "SplitPoints", path =
"../../split-points/lean"` in `lakefile.toml`) and imports its modules as they are. Because the dependency is a path to
the split-points tree, that development is built exactly as it is verified: its own `verify.sh` keeps working unchanged,
and this project's verification hashes the split-points input record, `../../split-points/lean/checks/inputs.sha256`,
beside its own inputs.

## Build and verify

    lake exe cache get      # once, unless .lake/packages is shared with the split-points project as below
    sh scripts/verify.sh

`scripts/verify.sh` hashes the inputs into `checks/inputs.sha256`, scans the sources, comments included, for `sorry`,
`axiom`, `native_decide` and the other words that would let a proof bypass the kernel, checks that `COVERAGE.md` and
`Audit.lean` are the files `scripts/coverage.py` generates from the labels in `SplitWindows/Manuscript.lean` and from
`scripts/out-of-scope.md`, builds with every warning an error and with mathlib's syntax linters on, runs `Lint.lean`,
which applies Batteries' environment linters to every declaration and mathlib's text linters to every module, runs
`Audit.lean`, which prints the axioms of every manuscript theorem and sweeps every declaration of this development and
of the split-points modules it imports, and writes `checks/statements.txt`, the elaborated statement of every manuscript
theorem and of every definition it reaches, committed so that a change to a statement shows in its diff. The build fails
on any warning, and verification fails on any linter finding or axiom other than `propext`, `Classical.choice` and
`Quot.sound`. The build uses four threads unless `LEAN_NUM_THREADS` says otherwise.

As in the split-points formalization, `.lake` can be a symbolic link to a directory on a faster file system. To avoid a
second copy of mathlib, `.lake/packages` can itself be a symbolic link to the split-points project's `.lake/packages`;
the two manifests pin the same revisions.

## Layout

| Module                               | Content                                                                                    |
| ------------------------------------ | ------------------------------------------------------------------------------------------ |
| `SplitWindows/Tokens.lean`           | The token covering an offset, words of `X`, the tokens of an input as a factorization      |
| `SplitWindows/Window.lean`           | Definitions 1 and 2                                                                        |
| `SplitWindows/Cloud.lean`            | The model of Section 3 and its closed form `mem_cloud`                                     |
| `SplitWindows/Factorization.lean`    | `C_k = F(W)`, Lemma 2 and Theorem 1                                                        |
| `SplitWindows/Semantics.lean`        | Theorem 8's third claim, Corollaries 4 and 5, Theorem 11's characterization                |
| `SplitWindows/Bounds.lean`           | Theorem 8's length bounds, with the shortest-run lemmas                                    |
| `SplitWindows/Quotient.lean`         | Invariant 1, Lemma 3, Theorems 2 and 3                                                     |
| `SplitWindows/Chosen.lean`           | Theorem 4 and Corollary 1                                                                  |
| `SplitWindows/Reduction.lean`        | The token set of Section 6.3, Lemmas 4 and 5, Corollary 2, the cycle family                |
| `SplitWindows/Specialization.lean`   | Theorem 7 and Corollary 3                                                                  |
| `SplitWindows/Exact.lean`            | Theorem 9 and Corollary 6                                                                  |
| `SplitWindows/Codes.lean`            | Proposition 1                                                                              |
| `SplitWindows/Profile.lean`          | Definition 3, Remark 2, Proposition 2, Lemma 8, Corollary 8                                |
| `SplitWindows/Unroll.lean`           | Lemma 1                                                                                    |
| `SplitWindows/Remarks.lean`          | The state `U(∅)`, Remark 1, the unnumbered remarks of Sections 7.1 and 11                  |
| `SplitWindows/Counts.lean`           | The state counts of Theorems 5 and 6, the rows of Table 2                                  |
| `SplitWindows/Scan.lean`             | General lemmas on the scan: greedy factorizations, cutting an input to whole tokens        |
| `SplitWindows/Coding.lean`           | Symbols coded by codewords read through tries; restriction to a closed set of states       |
| `SplitWindows/SharedTable.lean`      | Theorem 6's family over one shared transition table                                        |
| `SplitWindows/Dense.lean`            | The density of the sizes of the cycle family                                               |
| `SplitWindows/Restart.lean`          | The restarting variant of Section 3                                                        |
| `SplitWindows/ExactBound.lean`       | Theorem 9's bound on the returned words                                                    |
| `SplitWindows/MarkedGraph.lean`      | Graphs with marked edges: paths, trim, factors, products, shortest paths                   |
| `SplitWindows/Armed.lean`            | The armed-run automaton and Lemma 6                                                        |
| `SplitWindows/Synthesis.lean`        | Theorem 10 and the upper bounds of Theorem 6                                               |
| `SplitWindows/FactorGraph.lean`      | The graph `Φ` of Section 9.4                                                               |
| `SplitWindows/Observer.lean`         | Theorem 11: the characterization through the graphs, the observer, the decision            |
| `SplitWindows/ProfileDecision.lean`  | The configurations of Theorem 12's membership proof, the profile's decision                |
| `SplitWindows/Reach.lean`            | Reach and its limits, Section 11                                                           |
| `SplitWindows/GapReduction.lean`     | Theorem 12's reduction and Corollary 7                                                     |
| `SplitWindows/GapFamilies.lean`      | Corollary 7's cycle family and shared table                                                |
| `SplitWindows/Contexts.lean`         | Lemma 7 and the length bounds of Theorem 13                                                |
| `SplitWindows/GivenWindow.lean`      | Theorem 13's reductions from reachability over two symbols                                 |
| `SplitWindows/GivenWindowLive.lean`  | The reduction over seven symbols with every state live                                     |
| `SplitWindows/GivenWindowCoded.lean` | Its codings over three and two symbols                                                     |
| `SplitWindows/TwoBytes.lean`         | Windows of one and two bytes, the bound `2n + 1` and its family                            |
| `SplitWindows/Quadratic.lean`        | The quadratic family of Theorem 13                                                         |
| `SplitWindows/QuadraticCoded.lean`   | Its codings over three and two symbols                                                     |
| `SplitWindows/Existence.lean`        | Proposition 3's reduction from words of rank one                                           |
| `SplitWindows/Labels.lean`           | Theorem 14: the maps of a gap, the labels and the pumping                                  |
| `SplitWindows/SemanticLength.lean`   | Theorem 14: the count of the labels and the bound                                          |
| `SplitWindows/Plain.lean`            | Appendix A: the token set over six symbols and the words that occur                        |
| `SplitWindows/PlainCoded.lean`       | Appendix A: the block code, the lower bound and the witnessed window                       |
| `SplitWindows/Examples.lean`         | The executable cloud, literal token sets as tries, the examples of Sections 2, 3, 5, 8, 11 |
| `SplitWindows/ExactExamples.lean`    | The examples of Section 9.2                                                                |
| `SplitWindows/SmallExamples.lean`    | The examples of Lemma 3, Corollary 5, Theorems 9 and 11, Table 4, Section 13               |
| `SplitWindows/Manuscript.lean`       | Every statement under the paper's label                                                    |

## Conventions

As in the split-points formalization, the alphabet, the states and the tokens are arbitrary types, and finiteness
appears as a hypothesis only on the statements that count states. The general theory lives in the namespace
`SplitPoints.Automaton`, beside the split-points layer, so that it reads `A.cloud W`; the examples and the manuscript
statements live in `SplitWindows`. A cloud is a set of pairs of a state and an `Option ℕ`, with `none` for the origin
`before`. An occurrence of a window `W` at offset `t` is written `u ++ W ++ v` with `|u| = t`.

The model is defined by its two step rules, as the paper defines it. Every proof about the cloud of a window then goes
through one lemma, `mem_cloud`, which reads a cloud in closed form: a pair carries `before` when its state is reached
through the whole window by a live run from a live state, which is `q₀` only if `q₀` is re-entrant, and it carries the
origin `o` when its state is reached from `q₀` through the window from offset `o` on and the gate was open when the byte
at `o` was read. Soundness is not proved on its own: the cloud is first shown to be the set of histories of all
factorizations (Theorem 8), and Lemma 2 and Theorem 1 are the case of the factorization the scan computes.

Each notion has one definition for proofs and, where an example needs to compute, one executable definition joined to it
by a single lemma (`mem_cloudList`). No general theorem rests on an executable definition. Only the examples evaluate
one: they are closed statements proved by kernel evaluation on small objects and ordinary reasoning.

The sources follow mathlib's style guide and naming conventions: lines of at most 100 columns, a titled module docstring
in every file and a docstring on every definition, theorem, instance and structure field, `UpperCamelCase` for types and
predicates, `lowerCamelCase` for other definitions and `snake_case` for theorems. Names that transcribe the paper's
notation keep its capitals, such as the states `P` and `D` of a construction or the words `S` and `U`; the manuscript
statements keep the paper's labels.
