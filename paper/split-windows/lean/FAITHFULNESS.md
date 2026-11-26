# Faithfulness of the Lean statements to the paper

A check that each of the 212 statements in `SplitWindows/Manuscript.lean` says what arXiv:2608.09761v4 says. The paper's
statements and numbering are those of `paper/split-windows/split-windows.tex` at the munch tag
`paper/split-windows-arxiv-v4`, with page numbers from the PDF built from it; its numbering of Definitions 1 to 3,
Lemmas 1 to 8, Theorems 1 to 15, Corollaries 1 to 8, Propositions 1 to 3, Remarks 1 and 2, Invariant 1, Tables 1 to 4
and Appendix A agrees with the labels in the Lean. The definitions the statements depend on, in `Tokens`, `Window`,
`Cloud`, `Factorization`, `Semantics`, `Exact`, `Codes`, `Specialization`, `Profile`, `Quotient`, `Chosen`, `Reduction`,
`Unroll`, `Bounds`, `Examples`, `ExactExamples`, `Scan`, `Coding`, `Restart`, `MarkedGraph`, `Armed`, `Synthesis`,
`FactorGraph`, `Observer`, `ProfileDecision`, `GapReduction`, `GapFamilies`, `SharedTable`, `Contexts`, `GivenWindow`,
`GivenWindowLive`, `GivenWindowCoded`, `TwoBytes`, `Quadratic`, `QuadraticCoded`, `Existence`, `Labels`,
`SemanticLength`, `Plain`, `PlainCoded`, `Reach`, `Counts`, `ExactBound` and `SmallExamples`, are unfolded below;
`Dense` and `Remarks` define nothing of their own. Those of the split-points formalization are checked in
`../../split-points/lean/FAITHFULNESS.md`. `sh scripts/verify.sh` passes (212 manuscript theorems, only `propext`,
`Classical.choice` and `Quot.sound`).

Of the 212 items, 173 are faithful as stated, 30 are strictly more general in a way that implies the paper's statement
as written, and 9 are instances with no sentence of their own in the paper: the items whose label ends with ", an
instance", each of which instantiates the statements before it where the paper gives no example. No item departs from
the paper's statement, and none adds a hypothesis the paper's text does not supply, except in the two degenerate corners
that `NOTES.md` records, where the sentence of the paper fails and the Lean states the true version
(`theorem_11_phi_factors` and `proposition_3_token_set`, counted as faithful, since nothing in the paper rests on the
corner). Every paper item that is not formalized is listed in the second half of `COVERAGE.md`.

## The definitions, unfolded

**The split-points layer.** `run`, `tok`, `offs`, `con`, `Boundary`, `Complete`, `Live`, `LiveRun`, `ReEntrant`,
`Certified`, `LongestMatch`, `IsPartition` and `slices` are those of the split-points formalization, whose record checks
them: `tok` is the maximal-munch scan with positive-length tokens, `Boundary x i` is `0` or a cumulative sum of the
emitted lengths, `Complete x` is `con x = |x|`, `Live` is reachable and co-accessible, `ReEntrant` is a non-empty live
run from `q₀` back to `q₀`, which is the paper's "some live transition of `A⁺` targets `q₀`" (`reEntrant_iff_incoming`
in the split-points formalization).

**Words and the covering token.** `Word f` is `f ≠ []` with `f` accepted from `q₀`, the paper's token language `X` of
non-empty accepted words. `Covers x s p` says that some token number `k` begins at `offs x k = s`, that `s ≤ p`, and
that `p < offs x (k + 1)`: the token of the scan that contains offset `p` begins at `s`. Such an `s` exists for every `p
< con x` and is unique (`exists_covers`, `Covers.unique`), so an existential over `s` with `Covers` names the covering
token's start. An occurrence of `W` at offset `t` in `x` is a decomposition `x = u ++ W ++ v` with `|u| = t`;
quantifying over all `u` and `v` quantifies over every occurrence in every input.

**Definitions 1 and 2.** `CertifiedWindow W o` is `o < |W|` together with `Covers (u ++ W ++ v) (|u| + o) (|u| + |W| -
1)` for every completely tokenizable `u ++ W ++ v`. The conjunct `o < |W|` is the paper's `o ∈ {0, …, k - 1}` and forces
`k ≥ 1`, so the natural-number subtraction `|W| - 1` is exact wherever it matters; the empty window is never certified.
`Occurs W` is that some completely tokenizable `u ++ W ++ v` exists, and `Witnessed W o` is `CertifiedWindow W o ∧
Occurs W`, word for word Definition 2.

**The positive-width equivalent.** `unroll` has states `Option σ`, start `none`, `step none a = δ(q₀, a)` and `step
(some q) a = δ(q, a)` (both wrapped in `some`), `accept none = none` and `accept (some q) = accept q`. This is Lemma 1's
`A'`: a fresh non-accepting start carrying `q₀`'s outgoing transitions, `q₀` retained as `some q₀`.

**The model.** `cloud₀` is every live state paired with `none`, which stands for `before`. `cloudStep C b j` holds `(q',
ω')` exactly when (direct step) some `(q, ω) ∈ C` has `δ(q, b) = q'` with `q'` live, and `ω'` is `j` when `Renames q`
and `ω` otherwise; or (seed) `Gate C`, `δ(q₀, b) = q'` with `q'` live, and `ω' = j`. `Renames q` is `q = q₀ ∧ ¬
ReEntrant`, the rename the paper attaches to the direct step where `q₀` is not re-entrant. `Gate C` is that some pair of
`C` has an accepting state; every state of a cloud is live (`live_of_mem_cloud`), so this is the paper's "some pair in
`C_j` is accepting". A pair whose state cannot move into a live state contributes nothing, never restarted. The cloud is
a `Set`, so the seed and the rename proposing the same pair `(δ(q₀, b), j)` yield one element, the set semantics the
paper calls load-bearing. `cloud W` steps `cloud₀` byte by byte with `j` the offset of the byte in `W` (`cloud_snoc`),
which is the paper's `C_k`. `ModelCertifies W o` is `C_k` non-empty, `o < |W|`, and every pair carrying `some o`: the
paper's certificate at origin `o`, empty cloud excluded.

**Factorizations.** `Factors fs` is that every member of `fs` is a word of `X`, `InStar x` that `x` is the flatten of
such an `fs` (`x ∈ X*`), `FactorOfStar W` that `W` is a factor of a word of `X*`, and `FactorAt fs s p` that the factor
of `fs` containing offset `p` begins at `s`. No greedy choice is imposed, as the paper's factorizations require.

**`F(W)`.** `InF W p` holds when some `x = u ++ W ++ v` has a factorization `pre ++ f :: post` into words of `X` in
which `f` begins at `s = |pre.flatten|`, `s ≤ |u| + |W| - 1 < s + |f|` (so `f` covers the window's last byte), the state
`δ*(q₀, (u ++ W).drop s)`, which is `δ*(q₀, x[s .. |u| + k))`, is `p.1`, and `p.2` is `before` when `s < |u|` and
`s - |u|` otherwise. This is the paper's definition of `F(W)` in Section 9.1 clause by clause.

**Keys.** `beforeSet C` is the set `B` of states carrying `before`, `count C q` is `min 2` of the number of in-window
origins at `q`, and `key C = (beforeSet C, count C)` is the six-status `κ(C) = (B, m)`. `singleSet C` holds `q` when
exactly one pair occupies `q` and it carries an in-window origin (`∃ o, ∀ ω, (q, ω) ∈ C ↔ ω = some o`), `blockedSet C`
is `B` together with the states carrying two distinct in-window origins, and `key₃ C = (singleSet C, blockedSet C)` is
`κ₃(C) = (S, B)`. Both are the paper's notions. The values of `count` are at most `2` (`count_le`), so with `σ` finite
the range of `key` is finite, and the `ncard` bound of Theorem 2 is not satisfied vacuously by an infinite set. The
range of `key₃` lies in a finite type when `σ` is finite.

**The chosen-origin automaton.** `ChosenState σ` has `U S` and `V S q` for every `S : Set σ` and `q : σ`, a type larger
than the paper's state set; `chosenStates` is the paper's set (`U S` with `S ⊆ Q⁺`, `V S q` with `q ∈ Q⁺` and `S ⊆ Q⁺ \
{q}`), and every state a run from `chosenInit = U(Q⁺)` reaches lies in it (`ChosenRun.mem_chosenStates`). At `U S`,
`liveImage S b` is the live image of `S` with the contribution of a state where the rename is in force set aside, which
is the paper's `T` with the contribution of `q₀` set aside when the rename fires. `birth S b` is `{δ(q₀, b)}` when that
state is live and either `q₀ ∈ S` with `q₀` not re-entrant (the rename fires) or `S` holds an accepting state (the
gate), and empty otherwise: the paper's birth rule. `ChosenStep (U S) b (U S')` holds when there is no birth, `T` is
non-empty and `S' = T`, or when there is a birth at `r` and `S' = T ∪ {r}` (declining); `ChosenStep (U S) b (V S' q')`
holds when `q'` is the birth, `q' ∉ T` and `S' = T` (choosing). At `V S q`, `plainImage S b` is the live image of `S`
with nothing set aside, `seed (insert q S) b` is `{δ(q₀, b)}` when that state is live and `S ∪ {q}` holds an accepting
state, and `ChosenStep (V S q) b (V S' q')` holds when `δ(q, b) = q'` is live, `q'` is outside `T = plainImage S b ∪
seed (insert q S) b`, and `S' = T`; there is no step from `V` to `U`. This is the paragraph before Theorem 4 sentence by
sentence, including both stop conditions; the absence of a rename in `V` states is the paper's own remark. `ChosenRun s
W ts t` is a run over `W` from `s` to `t` with `ts` the list of the states entered, one per byte, so `ts[i]` is the
state after the byte at offset `i`, and `ts` determines the run.

**The reduction's automaton.** `Sources m` is `m` complete deterministic automata over `Bool` (`false` for `a`, `true`
for `b`), each with an arbitrary state type, a total `δ i`, a start and an accepting set; `Acc i w` is acceptance of
`w`, and `Trim` says every source state is reachable, which the paper obtains by keeping only reachable states. The
sources are numbered from 0 and source `i` sits behind header `H i`, where the paper numbers from 1 and places source
`i` behind `H_{i-1}`; the two are the same construction under the shift. `Sym` has the five symbols `x false`, `x true`,
`r`, `t`, `hash`. `St S` has the root, `E`, `G`, `Y`, `T j` and `H j` for `j ≤ m`, and `C i q`, which is `Σ |Q_i| + 2m +
6` states. Against Table 1 and the sentence before it, cell by cell: the root has `r → H 0` and `# → Y` and no `t` or
letter transition. `E` has `r → T m`, `t → E`, `# → E`, letters `→ E`. `G` has `r → T m`, `t → E`, `#` undefined,
letters `→ G`. `Y` has `r → T m`, `t → E`, `# → E`, letters `→ E`. `T j` has `r → T (j - 1)`, truncated so that `T 0`
loops, `t → G` at `j = 0` and `t → E` otherwise, `# → E`, letters `→ E`, which is the rows `T_j, j > 0` and `T_0`. `H j`
has `r → H (min (j + 1) m)`, so `H j → H (j + 1)` below `m` and `H m` loops, `t → C j (s j)` for `j < m` and `t → G` at
`j = m`, `# → E`, letters `→ E`, which is the rows `H_{i-1}, i ≤ m` and `H_m` under the shift. `C i q` has `r → T m`, `t
→ E`, `#` undefined when `q ∈ F i` and `→ E` otherwise, and letter `c → C i (δ i q c)`. Every cell agrees. `aut S`
accepts every state but the root, with the one token kind `Unit`. Other bytes are absent from the alphabet, which is the
paper's "on the remaining bytes no state has a transition". `block L w` is `r^L t w #`. The `cycle m` sources have `Fin
(i + 1)` states, start `0`, both letters adding one modulo `i + 1`, and accept at `i` alone, the paper's cycle of `i +
1` states under the shift; `Nat.lcmUpto m` is mathlib's `lcm(1, …, m)`.

**The exact class and codes.** `IsScan fs` is that the scan of `fs.flatten` emits one token per factor, of the factor's
length, which makes the scan succeed and its boundaries the factorization's. `ScanExact` is condition (1) of Theorem 9,
`UniqueFactorization` and `StarComplete` (`X* ⊆ G`, the other inclusion being automatic) are condition (2), and
`NoOverlap` is condition (3): no `u ∈ X` and non-empty `r` with `ur ∈ X` and `rz ∈ X*`. `PrefixCode` is that no word of
`X` is a proper prefix of another. The synchronizing split and pair are spelled out in the statements of Proposition 1
and are checked there.

**The published predicate.** `IsSplitPoint b` is `δ⁺(q₀, b)` defined, every live `q` with `δ⁺(q, b)` defined being `q₀`,
and `q₀` not re-entrant, the three clauses of Section 7.1.

**The profile and the cut rule.** `Forced W g`, `Crossed W g` and `Open W g` say that `|u| + g` is a boundary at every,
at no, and at some but not every occurrence `u ++ W ++ v` in a completely tokenizable input. The split-points `Boundary`
at a complete `x` is "a token begins there or the input ends there" (`boundary_iff_begins`), so these are Definition 3's
verdicts. The gap `g` ranges over all of `ℕ`, which only adds meaningless instances beyond `g = k`. `MaxTokenLength L`
says every word of `X` has at most `L` bytes, an upper bound rather than the maximum. `CutPositions R x` is the set of
`|u| + g` with `(W, g) ∈ R` and `x = u ++ W ++ v`, the positions where the rule cuts. Proposition 2's soundness
quantifies over the lists `cs` that are strictly increasing from `0` to `|x|` with interior points exactly the cut
positions strictly inside `x`; strictly increasing makes that list unique, so the quantifier picks the one partition the
paper describes, and `slices x cs` scans each piece from `q₀` on its own. `Anchor A L W g c` is the chain of Lemma 8:
`g`, and from `c` with `c + L ≤ |W|` the end `c + n` of the longest token prefixing `W[c ..)`.

**The example automata.** `trie L` is the automaton of a literal set `L`: its live states are exactly the prefixes of
words of `L`, a byte extends the prefix while it stays one, and a word of `L` is accepted as itself, so its scan is
maximal munch over the literal set. The examples read over the six symbols `a, b, c, x, 0, 1`; a symbol in no token
occurs in no completely tokenizable input and empties every cloud, so each closed statement says the same over the token
set's own letters. `plus` and `plusB` are `a⁺` and `{a⁺, b}` (`q₀ →a q₁`, `q₁ →a q₁`, and in `plusB` also `q₀ →b q₂`,
with `q₁` and `q₂` accepting); `abStar` is `q₀ →a q₁`, `q₁ →b q₁` with `q₁` accepting.

**The scan lemmas.** `SplitWindows/Scan.lean` proves general facts about the maximal-munch scan and defines one notion,
`Greedy fs`: every factor is a word of `X`, and no `Match` of the rest of the input from the factor's start, a
positive-length prefix accepted from `q₀`, is longer than the factor. `greedy_iff_isScan` makes a greedy factorization
the scan's own, and `complete_iff_exists_greedy` makes the completely tokenizable inputs exactly the flattens of greedy
factorizations, which is the segmentation of Section 9.3; `lemma_6_segmentation` states it with the condition written
out, so that its statement rests on no definition of this module. The other lemmas (the boundaries of the rest of an
input after a boundary, of a prefix that ends at one, a range of whole tokens cut out, a prefix replaced by another word
that leads to the same state) are the restart of the scan at every boundary, which the paper takes from the splitting
companion, and the cut-down argument of Lemma 7's proof; they enter the statements through their proofs only.

**Restriction and coding.** `restrict S` is the automaton on the states that satisfy a predicate `S` holding at `q₀` and
closed under `δ`, with the same transitions and acceptance, so runs, scans and liveness are unchanged. A decoding map
`dec : List β → Option Γ` is a code, `IsCode dec`, when the empty word decodes to nothing and a codeword that is a
prefix of a codeword is that codeword; a symbol may have several codewords. `Coded dec x y` says that `x` is a
concatenation of codewords that decode, in order, to the symbols of `y`, and `codePos dec x j` is the offset in `x` of
the end of its first `j` codewords. The coded automaton `coded` has the states `(q, p)`, a state `q` and the bytes `p`
of a codeword read so far. `(q, [])` accepts as `q` does and no other state accepts. A byte `c` such that `p ++ [c]`
decodes to `g` leads to `(δ(q, g), [])`, undefined when `δ(q, g)` is; any other byte extends `p` when `p ++ [c]` is
still a prefix of a codeword of a symbol that `q` reads (`ReadsPrefix`); nothing else is defined. `Inner q p` says that
`p` is a non-empty proper prefix of such a codeword, `Used` that `p` is empty or `Inner q p` holds, and `codedTrie` is
`coded` restricted to the used states (`used_init`, `used_step`), so its states are those of the automaton with a trie
of fresh non-accepting states under each: the paper's "every state reads the codewords of its symbols through a trie of
fresh states that do not accept". A count of the coded automaton's states is `Nat.card {t // Used t}`, its state type.
`decOfEnc enc` decodes a word `enc g` to a symbol with that codeword, which is `g` when `enc` is injective, and decodes
nothing else, and `encode enc` is `flatMap enc`, the coding `c(y)`; the statements that use them have prefix-free codes
(`enc3_prefix`, `enc2_prefix`, and for Proposition 3 `number_injective` with the codewords `1^i 0`), so that `decOfEnc
enc` is a code there. `CodeAligned Wc` says that what precedes every occurrence of `Wc` in a completely tokenizable
input of the coded automaton is a coding, the step of the paper's argument that a coded window occurs only as the coding
of an occurrence.

**The restarting variant.** `restartStep C b j` holds `p` when (direct step) some `(q, ω) ∈ C` has `δ(q, b) = p.1` live,
with `p.2 = j` when `Renames q` and `ω` otherwise, the model's direct step with its rename; or (restart) some pair of
`C` has a state with no live `b`-successor (`¬ LiveDefined q b`), `δ(q₀, b) = p.1` is live and `p.2 = j`. There is no
acceptance-gated seed. `restartCloud W` steps the model's `cloud₀` byte by byte at the byte's offset, and
`RestartCertifies W o` is the model's criterion read on that cloud. The paper describes the variant in one sentence, a
variant that "restarts a trajectory that cannot consume the byte, treating the failure point as a token boundary, in
place of the acceptance-gated seed", and this is that sentence with the rest of the model kept: the failing pair is
dropped, as every pair without a live successor is, and a pair beginning a token at the failure offset takes its place.
The cloud is a set, so several failing pairs give one restarted pair. The rule is fixed in
`section_3_restarting_variant_rules`, and the paragraph's example is computed from it.

**Marked graphs.** A `MarkedGraph α μ ι` is an edge relation `Edge s b m t`, an edge from `s` to `t` that reads the byte
`b` and carries the mark `m`, with predicates `Init` and `Final` on the states; there are no silent moves. `Path s W ms
t` is defined by recursion on `W` and `ms` together: empty word and marks with `s = t`, or an edge on the first byte
with the first mark followed by a path, and false when the lengths differ, so a path carries one mark per byte. `Accepts
W ms` is a path from an initial to a final state, and `AcceptsWord W` is `∃ ms, Accepts W ms`. `Reach s` and `CoReach s`
say that a path leads to `s` from an initial state and from `s` to a final one, `Retained` is both, `trim` keeps the
retained states with the edges between them, and `fact` is `trim` with every retained state initial and final, the
paper's `Fact(·)`. `Spelled W ms` is a path between retained states. For Boolean marks, `HasOrigin ms o` is `ms[o]? =
some true` with no later `true`, the paper's "has origin `o`", which a path with no marked edge does not have. `Occ W o`
is `o < |W|` with some spelled path, and `Bad W o` is `o < |W|` with a spelled path that does not have origin `o`; these
are `Occ_J` and `Bad_J` of Section 9.4 over the trimmed graph, the conjunct `o < |W|` making the origin of a candidate
an offset of its window. `prod G H` reads one byte in both graphs, pairs the marks, and pairs the initial and the final
predicates. Every notion is the usual one, and none is vacuous: the accepting paths of the armed-run automaton are the
completely tokenizable inputs (`lemma_6_recognizes`).

**The armed-run automaton.** The paper describes this automaton in prose, as the byte projection of the splitting
companion's armed-run automaton, and the transition rule is fixed in `lemma_6_automaton`. Its states `ArmedState σ` are
pairs of an `Option σ`, with `none` the fresh boundary `⊥`, and a set of armed states. `armed.Edge (c, S) b m t` holds
when no state of `armedRun S [b]`, the live `b`-successors of the states of `S`, accepts; the current component, read
from `q₀` when `c = ⊥` (`c.getD A.init`), has a live `b`-successor `q'`; `m = c.isNone`; and `t` is `(some q', armedRun
S [b])` or, when `q'` accepts, `(none, insert q' (armedRun S [b]))`. Both successors are allowed at an accepting `q'`,
which is the paper's guess of the boundaries; an armed run that leaves the live states is dropped, which loses nothing,
since it reaches no accepting state; and the edge is forbidden when an armed run accepts again, the paper's rejection.
`Init` is `(⊥, ∅)` and `Final` is `c = ⊥`. The rule is not taken on trust: `lemma_6_recognizes` proves, against the
split-points `Complete` and `Boundary`, that the accepting paths spell exactly the completely tokenizable inputs with
their token starts marked, and `lemma_6_state_count` proves the count. `armedStates` is the set of pairs of a live state
or `⊥` with a set of live states.

**The product of Theorem 10.** `chosenGraph` is the chosen-origin automaton read as a marked graph with the unit mark:
its edges are the steps `ChosenStep`, its initial state is `chosenInit = U(Q⁺)` and its final states are the `V(∅, q)`;
its paths are the runs `ChosenRun` (`chosenGraph_path_iff`). `synth` is `chosenGraph.prod armed.fact`, the product of
the theorem.

**The graph `Φ` and the observer.** `phi` has the states `Option σ`, and `phi.Edge s b m t` holds when `t = some q` with
`q` live and either `m = false` and `s = some p` with `p` live and `δ(p, b) = q`, or `m = true`, `δ(q₀, b) = q` and `s`
is `⊥` or an accepting live state (`PhiStart`). Its initial state is `⊥` and its final states are the accepting live
states. This is the paper's sentence word for word; the states that are not live are in the type, but no edge enters
them and none is retained. The observer of two Boolean-marked graphs `G` and `H` has the states `ObsState ι κ`: a pair
of sets before the mark (`inl`), and a right and a wrong set for each graph after it (`inr`). `obsInit` is the pair of
the sets of retained states. `obsStep` on an unmarked byte before the mark moves each set along every edge of the
trimmed graph that reads the byte (`stepAll`); on the marked byte it splits each set into the ends of its marked edges,
the right set, and of its unmarked edges, the wrong set (`markSplit`); after the mark it takes `(R, B)` to the ends of
the unmarked edges from `R` and the ends of all edges from `B` together with those of the marked edges from `R`
(`stepSplit`). `observe G H W o` runs it over `W` with byte `o` marked, and with no byte marked when `o ≥ |W|`, and
`ObsAccepts` holds past the mark with the right set of the first graph non-empty, its wrong set empty and the wrong set
of the second graph non-empty. This is the observer of the proof of Theorem 11 sentence by sentence, for two arbitrary
graphs, of which the proof's is the instance `Z`, `Φ`.

**The configurations of Theorem 12's membership proof.** `GapBit` has `unset`, `set` and `clear`, and `ofMark m` is
`set` when `m` holds and `clear` otherwise. `counter W g` is a marked graph on `ℕ × GapBit`: from counter `0` it may
stay, no occurrence being chosen; from `c` with `W[c] = b` it moves to `c + 1` and writes `ofMark m` when `c = g`; at
`|W|` it stays, and when `g = |W|` and the bit is unset the first edge after the window writes `ofMark m`. Its initial
state is `(0, unset)` and its final states have counter `|W|`. `config W g want` is the product of the untrimmed `armed`
with `counter W g` on the same byte and mark, initial at `(⊥, ∅)` and `(0, unset)`, final when the armed state is at
`⊥`, the counter is `|W|` and the bit, read as `set` when `g = |W|` and the bit is still unset, the input ending at the
gap, is `ofMark want`. This is the paper's machine: the run's state in the armed-run automaton as it stands before the
trim, a counter from `0` to `k`, and a bit that is unset, set or clear.

**The second reduction's automaton.** `GapReduction.Sym` has the five symbols `b false` and `b true` (the letters `0`
and `1`), `x`, `hash` and `dollar`. `St S` has the root, `V j` for `j ≤ m`, `U`, `D` and `C i q`. The paper numbers the
level states and the sources from 1; here `V j` is the paper's `V_(j+1)`, reached from the root on `x^(j+1)`, and source
`i` is the paper's `A_(i+1)`. Against the paragraph that defines the automaton, cell by cell: the root has `x → V 0` and
no other transition, which is `q₀ →x V_1`. `V j` has `x → V (j + 1)` for `j < m` and no `x` transition at `V m`, which
is `V_i →x V_(i+1)` for `i = 1, …, m`; `V 0` has `# → U`, which is `V_1 →# U`; `V (i + 1)` has `# → C i (s i)`, which is
`V_(i+2) →# (i + 1, s_(i+1))` under the shift, the paper's `V_(i+1) →# (i, s_i)`; level states read no letter and no
`$`. `U` keeps itself on both letters, has `$ → D`, and reads no `x` and no `#`. `D` reads nothing. `C i q` has `c → C i
(δ i q c)` on both letters, `$ → D` exactly when `q ∉ F i`, and no `x` or `#`. The accepting states are `V 0`, the
paper's `V_1`, and `D`, with the one token kind `Unit`. Every cell agrees. `tester d y` is `x^d # y $` and `window m` is
`x^(m+1) #`. `Tests d y` is `d = 1` or `d = i + 2` with `y` rejected by source `i`, and `lam S y` is the largest `d ≤
m + 1` with `Tests d y` (`Nat.findGreatest`, with `Tests 1 y` always true), the paper's `λ(y)` under the shift.
`onlyEmpty`, `noWord` and `everyWord` are single sources on `Bool` or `Unit` accepting the empty word alone, no word and
every word.

**The shared tables.** `Reduction.shared δ s r` is the family of `m` sources `(Q, δ, s_i, {r})`. For Theorem 6, `TSt Q
m` has the root, `E`, `G`, `Y`, `T j`, `H j` and a state `N q` for every `q ∈ Q`, and `tstep` is Table 1 with the rows
of the copies `C i q` replaced by one row for each `q`: `r → T m`, `t → E`, `#` undefined at `f` alone and `→ E`
elsewhere, and letter `c → N (δ q c)`; the headers have `t → N (s j)` for `j < m` and `t → G` at `m`, the other rows
being those of Table 1 unfolded above. `taut` accepts every state but the root. This is the paper's "the rows of the
states `(i, q)` in Table 1 become one row for each state `q` of `Q`, with `#` undefined at `f` alone, and `t` leads from
`H_(i-1)` to `s_i`", and `tmerge` sends `C i q` to `N q`. For Corollary 7, `SSt Q m` has the root, `V j`, `U`, `D` and
`N q`, and `sstep` is the second reduction's table with `V (i + 1) # → N (s i)`, `N q` following `δ` on both letters and
`N q $ → D` exactly when `q ≠ r`: the paper's states `q₀`, `V_1, …, V_(m+1)`, `U`, `D` and those of `Q`, with `V_(i+1)
→# s_i` and `q →$ D` for every `q ≠ r`. `saut` accepts `V 0` and `D`, and `merge` sends `C i q` to `N q`.

**Lemma 7's lists.** `runOpt b w` is the run from `b`, a state or `⊥`, with `δ(⊥, w) = ⊥`, and `AcceptsFrom b w` says it
ends in an accepting state. `Entry q u` is a non-empty word from `q₀` to `q`, and `IsShortestEntry q u` a shortest one,
a possible `u_q`. `Exit p b v` is a non-empty `v` with `δ(p, v)` accepting and `δ(b, v')` accepting for no non-empty
prefix `v'` of `v`, and `IsShortestExit p b v` a shortest one, a possible `v_{p,b}`. `ShortContexts` is a choice of
`entry q` and `exit p b` with those properties wherever a word of the kind exists, which is the lemma's "fix a shortest
such word", and `ShortContexts.U`, `.V` and `.Vbot` are `𝒰`, `𝒱` and the part of `𝒱` with `b = ⊥`, each holding the
empty word and only the chosen words that exist. Each list is the image of a finite type plus the empty word when `σ` is
finite, so its counts are real ones.

**The automata of Theorem 13.** `GivenWindow.St N` has the root, `Z`, `D` and `P v j` for a vertex `v : Fin N` and a
counter `j ≤ N`. The paper numbers the vertices from 1, so its `(v, j)` is `P (v - 1) j` here, the counter `j ≥ 1`
naming the vertex `j - 1`. `step occ` has root `0 → Z` and, without `occ`, root `1 → D`; `Z 0 → P s 0`; `P v j 0 → P v
(j + 1)` for `j < N`; `P v 0 1 → D` exactly when `v = t`; `P v (k + 1) 1 → P k 0` exactly when the graph has the edge
from `v` to `k`; and nothing else. `gen occ` accepts `D`, and `Z` as well with `occ`; `aut` and `autOcc` are the two
automata of the hardness paragraph, and `OneEdge` is the graph on two vertices with the single edge from `0` to `1`. The
paper's construction agrees cell by cell under the shift. `GivenWindowLive.St N` has the root, `D`, `A`, `R`, `R'`, `Ev
v` and `P v j` for vertices `v` and `j`, the paper's `E_v` being `Ev (v - 1)` and its `(v, j)` being `P (v - 1) (j -
1)`. `step` has root `a → A`, root `c → P s 0`, root `e → Ev 0`; `A c → R`; `R` keeping itself on `0` and `1` with `R !
→ D` and `R # → R'`; `R' ! → D`; `Ev v 0 → Ev (v + 1)` below the last vertex and `Ev v 1 → P v 0`; `P v j 0 → P v (j +
1)` below the last counter, `P v j 1 → P j 0` on an edge from `v` to `j`, `P v j # → D` exactly at `P t 0`, and `P v j !
→ D`; and nothing else. `A` and `D` accept. Every transition of the paper's live construction is there under the shift.
`GivenWindowCoded.enc3` writes `a`, `c` and `0`, `1`, `e`, `#`, `!` as `2`, `1` and `0 1^i 0` for `i = 0, …, 4`, and
`enc2` as `1`, `01` and `00 1^i 00`, the paper's codewords; `aut3` and `aut2` are the `codedTrie` of the seven-symbol
automaton with these codes. `TwoBytes.Refutes W o u v` is a completely tokenizable `u W v` whose token containing the
last byte of the occurrence does not begin at gap `o`, `Criterion x y` is the paper's condition word for word, and
`TwoBytes.cycle x y m` has the states `Fin (m + 2)`, reads `x` from `0` alone into `1` and `y` from every other `q` into
`q + 1` modulo `m + 2`, and accepts at `1` alone: the paper's cycle reading `x y^(n-1)` from the root `0`, with `n = m +
2`. `skipping` and `joining` are the tries of `{0, 11}` and `{0, 01, 1}`. `Quadratic.Letter` has `x`, `y`, `a` and `b`,
`St r s` has the root, `A`, `D`, `P i` for `i < s` and `C j` for `j < r`, and `pst i` and `cst j` are `P i` and `C j`
below `s` and `r` and `D` beyond. `aut r s` has root `x → A`, root `y → P_0`, `A y → C_0`, `P_i a → P_i`, `P_i b →
P_(i+1)`, `C_j a → C_(j+1)`, `C_j b → D` when `j + 1 < r` and `C_(r-1) b → C_0`, and nothing else, with `A` and `D`
accepting, the paper's transitions with `P_s` and `C_r` standing for `D`; `pump r k` is `(a^(r-1) b)^k`. The codes
`QuadraticCoded.enc3` and `enc2` write `x`, `y`, `a`, `b` as `2`, `1`, `00`, `010` and as `1`, `01`, `0000`, `00100`,
the paper's codewords, and `aut3` and `aut2` are the coded automata.

**Proposition 3's construction.** A `PartialAutomaton P Λ` is a partial transition function `γ`, with no initial or
accepting states, `run` is `γ(p, w)`, undefined as soon as a transition is, and `RankOneTo w r` is that `γ(p, w)` is
defined for some `p` and equals `r` wherever it is defined, the paper's rank one. `Existence.Sym` has a `letter a` for
every letter and a `marker p` for every state, and `letters y` is `π(y)`. `symAut` has the states `Option P`, the root
`none`: from the root `m_p` leads to `p` and no letter is read; from `p` a letter `a` leads to `γ(p, a)` when that is
defined, a marker `m_r` with `r ≠ p` leads back to `p`, and `m_p` is not read; every state of `P` accepts and the root
does not. `codeword i` is `1^i 0` with `true` for `1`, `enc num c` is the codeword of the number of `c`, and `number`
numbers the symbols of `Fin n` states and `Fin k` letters from `1` with the letters first, letter `a` as `a + 1` and
marker `p` as `k + p + 1`. `tokAut` is the `codedTrie` of `symAut` under that code, so under every state a chain of
non-accepting states reads the bytes `1` of a codeword: the paper's token automaton over `0` and `1`.

**Theorem 14's maps and labels.** `Silent b v` is the condition on a completion that `δ(b, v')` accepts for no non-empty
prefix `v'` of `v`; `Completes p` is the paper's `H(p)`, some word, possibly empty, leading `p` to an accepting state,
and `GuardedCompletes b p` is `G(p)`, such a word that is silent for `b`. `lastAcc q T` is the last gap after the start
of `T`, its end included, at which the run from `q` accepts, `stepMap a Φ y` is the recursion of the proof (`x` when
`δ(q, a) = ⊥`, `Φ(r, x)` when `r = δ(q, a)` does not accept, `Φ(r, y)` when it does), and `tower base y₀ S` computes
from the right a map together with the answer of a token beginning at its gap, the value of the map at `(q₀, false)`.
`occT S` is the map `F` with the answer `O`, built on `baseOf` of every completion; `grdT b S` is `G` with the answer
`R` to guarded refutation, built on the silent completions; `amap b S` is `A`, built on the identity with the answers of
`grdT`; and `refT P S`, for the gap before `P ++ S` with the origin before `S`, is `B` with the answer `D`, whose base
at the origin is `F` with the answer `A(q₀, false)` for `b = δ(q₀, S)`. `OccVerdict` and `RefVerdict` are "`O₀` or some
`F₀(q, false)`" and "`R₀` or some `B₀(q, false)`" for states `q` entered by a non-empty word. `rightLabel W o c` is the
three maps of every state with the state of the run from the origin at `c`, and `leftLabel W o c` the maps `F` and `B`
of every state: the proof's labels. `seven` and `four` are the seven triples and the four pairs of the proof, and
`liveAut` is the automaton with the states that are not live removed, defined when `q₀` is live, a step into a state
that is not live becoming undefined. These are the definitions of the proof term by term; that they mean what the proof
says they mean is proved, not assumed (`theorem_14_closed_forms`, `theorem_14_answers`).

**Appendix A's automaton and block code.** `Plain.Sym` has `H`, `t`, `j`, `a`, `b` and `E`, `letter` writes the letters
of `B` as `a` and `b`, and `St Q m` has the root, `h i` for `i ≤ m`, `g`, `c i` for `i < m` (the paper's `c_(i+1)`), `q
p` for `p ∈ Q`, `T` and `Z`. `aut δ s f` has root `H → h_0`, root `t → c_1` when `m ≥ 1`, root `j`, `a`, `b → T`; `h_i t
→ h_(i+1)` below `m`; `h_m j → g`; every other symbol but `H` leading the `h_i` to `Z`; `g` keeping itself on `a` and
`b`, `g t`, `g j → Z`, and no `E`; `c_i j → s_i` and `c_i t → c_(i+1)` below the last; `q p` reading the letters by `δ`
and `E → Z` unless `p = f`; `Z` keeping itself on every symbol but `H`; `T` reading nothing; and nothing else. `h_0`,
`c_1`, `T` and `Z` accept. This is the appendix's automaton transition by transition. `badWord m w` is `H t^m j w E`,
`Bad X` is that `X` is a bad word for some `w` with `δ_B(S, w) = {f}` (`Sends`, `∀ i, w.foldl δ (s i) = f`), and `NoBad
x` that `x` has no bad factor. `PlainCoded.sym x y z` is the symbol of a block, `dec` decodes the three-bit blocks and
nothing else, `decode` reads a word block by block, dropping a last partial block, `enc` writes `E` as `111`, and `caut`
is the `codedTrie` of `aut` under `dec`, so every state reads the blocks of its symbols through a trie of at most six
fresh states. `swap` is the automaton on `Fin 2` whose letters exchange the states.

**Reach.** `IsSpacing S n d` says that `d > 0` is the distance of two consecutive marks, the marks being `0`, `n` and
the members of `S`. `AnchorAt H x p` is `0 < p < |x|` with `x = u W v`, `|W| ≤ H`, `g ≤ |W|` and gap `g` of `W` forced,
`p = |u| + g`; `AnchorAll x p` is an anchor at some finite width. `reach H x` and `reachAll x` are the suprema of the
spacings of these anchors in `x`, which for a non-empty `x` are attained, `tokenFloor x` is the longest token of the
scan, and `firstAnchor x` is the least all-width anchor, or `|x|` when there is none. These are the paper's anchors,
`R_H(x)`, `R_∞(x)`, `F(x)` and `a₁`. `commaOne comma one true H` is the prefix of length `H` of `,1,1,1…`, and
`Reach.aut` is the automaton of a comma, the digit `1` and the string literals, a quote, bytes other than a quote, and a
quote.

**The state counts, `Pref₊(X*)` and the small examples.** `Counts.stEquiv` sorts the states of the first reduction into
`Fin 4`, two copies of `Fin (m + 1)` and the disjoint union of the sources' states, which gives
`Nat.card (St S) = Σ |Q_i| + 2m + 6`; the other reductions are counted through equivalences of the same kind
(`GapReduction.stEquiv`, `GivenWindow.stEquiv`, `Quadratic.stEquiv`, `Plain.stEquiv`), each listing every constructor
once. `table2` lists the rows of Table 2. `PPath p r p'` is a path of the automaton `P` of Theorem 9's proof: each byte
follows `δ` into a live state or, from an accepting state, is read from `q₀` in its place, into a live state, which is
the paper's "starts at `q₀`, follows `δ`, optionally resets to `q₀` before any byte read from an accepting state" over
the live states, its acceptance after at least one byte being the `r ≠ []` of the statements. In `SmallExamples`,
`Missed W o` is a witnessed certificate the model refuses and `GloballyComplete` the absence of one; `single` and
`letters` are the tries of `{a}` and `{a, b}`; `kinds k` is the trie of the binary words of length `k`, which accepts
each as its own kind, and `counter k` the Boolean recognizer of those words, a counter from `0` to `k`; `aStar` is one
accepting state looping on `a`; and `bStarA` has `q₀` looping on `b` and moving to the accepting `q₁` on `a`.

**The standing assumptions.** The paper reads every token set through its positive-width equivalent, so that `q₀` does
not accept, and Section 7.1 assumes `q₀` live. Neither is a global hypothesis of the development. One item keeps the
first: `theorem_9_returned_words` assumes a start state that does not accept for its bound `n² + 2n - 2`, which fails
for one accepting state looping on `a`, and `theorem_9_returned_words_parts` gives the bounds without it. Every other
item holds for every automaton. Instantiated at `A.unroll` this gives the paper's version, and nothing is lost even
where the paper would apply the statement to `A` itself: Lemma 1 gives equal scans and equal words, so Definitions 1 to
3 agree on `A` and `A.unroll`, and Corollary 5 then gives equal model certificates. The alphabet, the states and the
token kinds are arbitrary types, and finiteness is a hypothesis only on the statements that count states; this
generality is the same for every item and is not repeated below. Likewise the reductions and families are stated for
every `m`, `m = 0` included where the paper takes `m ≥ 1`, and for sources over arbitrary state types; the shared tables
and the automaton of Appendix A are stated for every complete automaton `B` over two letters and every list
`s_1, …, s_m` of its states, distinct or not, with strong connectivity, a second state and `m ≥ 1` assumed where the
paper uses them; and the graphs of Theorem 13 are arbitrary relations on `Fin N`. This generality, too, is not counted
below.

## Per item

1. **Lemma 1** (`lemma_1`). More general and implies the paper's. It states equal scans of `A.unroll` and `A` on every
   input, that `A.unroll` accepts `f` as token `t` exactly when `f ≠ []` and `A` accepts `f` as `t`, and that no
   transition of `A.unroll` enters its start. The paper's hypothesis that `q₀` accepts is absent, so the statement holds
   for every automaton and implies the paper's case.

2. **Definition 1** (`definition_1`). Faithful, by `Iff.rfl` to `Covers` unfolded: `∃ k` with `offs k = |u| + o ≤ |u| +
   |W| - 1 < offs (k + 1)`. The bound `o < |W|` is the paper's range of `o` and makes `|W| - 1` exact.

3. **Definition 2** (`definition_2`). Faithful, by `Iff.rfl`.

4. **Section 2, the vacuous window** (`section_2_vacuous_window`). Faithful. Over the trie of `{0, 00, 01}` the model
   certifies `1001` at origin 2, the window does not occur, `01 | 0 | 01` is a factorization of `01001` into words of
   `X`, `01001` holds the window at offset 1, and `01001` is not completely tokenizable. That Definition 1 then holds
   vacuously is immediate from `¬ Occurs`. Every claim of the paragraph is there; the artifact's bounded search is not a
   mathematical claim.

5. **Section 2, three guarantees** (`section_2_three_guarantees`). Faithful. Over `{a, ab, b}`, `(ab, 0)` is certified
   and the model refuses `ab` at every origin. Over `{a, abx, b, x}`, every completely tokenizable `u ab v` has a
   boundary at `|u|`; `ab` and `abx` are completely tokenizable with the last `b` covered from offset 1 and offset 0
   respectively; and no origin certifies `ab`. The forward implications of the paragraph are Theorem 1 and Remark 2.

6. **Section 3, the model** (`section_3_model`). Faithful: the initial cloud and the two rules with the rename, restated
   through `cloud_snoc`, as unfolded above.

7. **Section 3, certified at an origin** (`section_3_certified`). Faithful: the certificate as defined, and the empty
   cloud absorbing.

8. **Section 3, the discarded predecessor** (`section_3_discarded_predecessor`). Faithful. The scan of `abx` over `{a,
   abc, bx, x}` is `a`, `bx`, it is complete, the last byte is covered from offset 1, `(abx, 2)` is not certified, and
   the repaired model certifies `abx` at 1. That the restarting variant certifies `(abx, 2)` is item 10, after the
   variant's rules in item 9.

9. **Section 3, the restarting variant, its rules** (`section_3_restarting_variant_rules`). Faithful. The statement
   fixes the variant as unfolded above: a pair is in `restartStep` by the model's direct step with its rename or, when
   some pair of the cloud has no live successor on `b`, as `(δ(q₀, b), j)` with that target live; the initial cloud is
   the model's, the cloud is stepped byte by byte at the byte's offset, and the certificate is the model's criterion.
   The paper describes the variant in one sentence, and this is that sentence with the rest of the model kept.

10. **Section 3, the restarting variant** (`section_3_restarting_variant`). Faithful. Over `{a, abc, bx, x}` the
    variant's cloud after `ab` is the single pair `(ab, 0)` toward `abc`, whose state has no live successor on `x`; its
    cloud after `abx` is `{(x, 2)}`, and it certifies `(abx, 2)`, which is not a certified split window although `abx`
    is completely tokenizable, while the model certifies `abx` at 1, its cloud after `ab` holding `(b, 1)` beside `(ab,
    0)`. Every sentence of the paragraph is there.

11. **Section 3, the restarting variant, an instance** (`section_3_restarting_variant_agreement`). An instance: the
    paper has no example here. On the window `a` over `{a, abc, bx, x}`, and on `abc` over the prefix code `{ab, c}`,
    the variant's cloud is the model's, a single pair, and both certify the window at the same origin: the rules of item
    9 where they agree with the model.

12. **Lemma 2** (`lemma_2`). Faithful. For complete `u ++ W ++ v` and `1 ≤ j ≤ |W|` it gives `s` with `Covers` at `|u| +
    j - 1`, so `s = σ_j` by uniqueness, the state `ρ = δ*(q₀, x[s .. |u| + j))`, and `(ρ, ω_j)` in the cloud of `W.take
    j`, which is `C_j`, with `ω_j` as the paper defines it.

13. **Theorem 1** (`theorem_1`). Faithful. The hypothesis `o < |W|` beside "non-empty and every pair carries `some o`"
    is redundant, since every in-window origin of `C_k` is below `k` (`origin_lt_of_mem_cloud`), so it hides nothing.

14. **Section 5, the two illustrations** (`section_5_illustrations`). Faithful. Over `a⁺`, `(q₁, o)` is in the cloud of
    `aⁿ` exactly when `o < n`, so origins accumulate without bound. Over `{a⁺, b}`, the cloud of `aa` is `{(q₁, before),
    (q₁, 0), (q₁, 1)}` and the model certifies `aab` at 2.

15. **Invariant 1** (`invariant_1`). Faithful: two pairs of a reachable cloud with the same in-window origin have the
    same state. "Reachable" is `A.cloud W` for some `W`.

16. **Lemma 3** (`lemma_3`). Faithful. With equal keys after `u` and `v`, the successors after `b`, which are the clouds
    stepped at the depths `|u|` and `|v|` by `cloud_snoc`, are both empty or both non-empty, their keys agree
    (unconditionally, which includes the non-empty case), and the existence of a certified origin agrees. The first
    conjunct unfolds the key as `(B, m)`.

17. **Lemma 3, the key predicate** (`lemma_3_verdict`). Faithful. "`B = ∅` with total count exactly one" is one state of
    count one and all others zero, since counts are natural numbers.

18. **Lemma 3, fresh offsets suffice** (`lemma_3_fresh`). More general and implies the paper's. The paper's sentence
    concerns the clouds of the lemma, reached by the search, stepped at fresh offsets in place of `|u|` and `|v|`. The
    Lean proves successor-key equality for any two clouds with single occupancy whose in-window origins lie below the
    offsets used. Reached clouds have single occupancy by Invariant 1, so the paper's reading follows. The single
    occupancy hypothesis is needed (an origin on two states that merge on `b` counts once where two distinct origins
    count twice) and is part of the paper's setting, so it is not a hidden hypothesis.

19. **Lemma 3, freshness is not decorative** (`lemma_3_freshness_example`). Faithful. Over `{a⁺, b}` the cloud after `a`
    is `{(q₁, before), (q₁, 0)}`; stepped on `a` at offset 0 it is the same set, at offset 1 it gains `(q₁, 1)`, and the
    two keys differ. One cloud, so one key, with two successors under two offsets is the paper's "the same key would
    have two different successors".

20. **Lemma 3, the rename example** (`lemma_3_rename_example`). Faithful. Over `{a}` the cloud after `a` is `{(a, 0)}`,
    so the support of `before` is empty, while a state of `C₀` carrying `before` moves on `a` into the live state `a`:
    the image of `B` with nothing excluded would keep `δ(q₀, a)`.

21. **Theorem 2** (`theorem_2`). Faithful to its combinatorial content. Equal keys give equal keys and the same verdict
    after every common suffix, which is what the paper's breadth-first argument uses, and the range of `key` over all
    windows has at most `6^n` elements, `n` the live states, with `σ` finite. The range is finite, as the keys above
    show, so the bound is a real count. The search as a procedure, the minimum length it returns and its cost are out of
    scope, as declared.

22. **Theorem 3** (`theorem_3`). Faithful: `κ₃` as defined, the one-byte congruence with emptiness, the congruence after
    every common suffix with the verdict, the verdict `B = ∅ ∧ S = {q}` for every reachable cloud, which is `|S| = 1`,
    and at most `3^n` keys. The search and its bounds are out of scope, as declared.

23. **Section 6.2, the state U(∅)** (`section_6_2_empty_support`). Faithful. No run leads from `U(∅)` to an accepting
    `V(∅, q)`, `U(∅)` has no successor, no transition enters it, and a run from `U(Q⁺)` ends at `U(∅)` exactly when the
    word is empty and no state is live: the paper's "reached only as the initial state of a token set with no live
    state".

24. **Theorem 4** (`theorem_4`). Faithful. The automaton accepts `W` exactly when the model certifies `W` at some
    origin; a certified window has exactly one accepting run (the list `ts` of entered states is unique, and it fixes
    the final state); along it `ts[i]` is a `U` state exactly when `i < o`, so the run leaves `U` on the byte at offset
    `o`, where `δ(q₀, w_o)` receives the origin's birth; the states reachable from `U(Q⁺)` number at most `2^n + n
    2^(n-1)`, which is `K` (the paper's `(n + 2) 2^(n-1)` for `n ≥ 1`); and every state has at most two successors per
    byte. The count is over the reachable states, a subset of the declared state set `chosenStates`, whose bound
    `ncard_chosenStates_le` is in the development; the paper's state set has the stated size by definition, and the
    reachable bound is the content every later use needs.

25. **Corollary 1** (`corollary_1`). Faithful to its length claim: a certified window of length at most `K - 1` exists
    when one exists (`K ≥ 1`, so the subtraction is exact). That the origin is where the returned path leaves `U` is in
    item 24. The search, its cost and PSPACE membership are out of scope, as declared.

26. **Remark 1** (`remark_1`). Faithful. For a non-empty cloud with three-status key `(S, B)` the set of states the
    chosen-origin automaton reaches equals `U(S ∪ B)` together with the `V((S ∪ B) \ {q}, q)` for `q ∈ S`, and a
    non-empty word that empties the cloud leaves no run. The equality makes the reached subset a function of `κ₃`, which
    is the remark's conclusion about the subset construction.

27. **Theorem 5, the token set** (`theorem_5_token_set`). Faithful to the structural claims of the theorem: nothing
    enters the root, so it is not re-entrant; exactly the root does not accept; one token kind (`Unit`) over five
    symbols (`Sym`); and every state is live when every source state is reachable, which the paper arranges by keeping
    only reachable states.

28. **Theorem 5, the state count** (`theorem_5_state_count`). Faithful. With every source finite, `Nat.card (St S) = Σ
    |Q_i| + 2m + 6`, through the sorting of the states unfolded above.

29. **Lemma 4** (`lemma_4`). Faithful. If every source accepts `w`, `block (m + 1) w` is `r^(m+1) t w #`, the model
    certifies it at `|W| - 1` (exact, `|W| ≥ m + 3`), it is completely tokenizable, and its scan is one token of `|W| -
    1` bytes followed by the final byte alone.

30. **Lemma 5** (`lemma_5`). Faithful: a certified window has a prefix `P r^L t w #` certified at its last byte, with `L
    ≥ m + 1` and `w` accepted by every source.

31. **Theorem 5, the reduction** (`theorem_5_reduction`). Faithful to the correctness of the reduction: a model
    certificate exists exactly when a common word exists, and so does one whose window occurs, which is a witnessed
    model certificate. Hardness, polynomiality and Kozen's theorem are out of scope, as declared.

32. **Corollary 2** (`corollary_2`). Faithful: given that `ℓ` is the least length of a common word, `ℓ + m + 3` is the
    least length of a model-certified window and of a witnessed one.

33. **Theorem 6, the cycle family** (`theorem_6_cycle_family`). Faithful. The item states that cycle source `i` accepts
    exactly the words of length `-1` modulo its size, that the common words have length `-1` modulo `L_m`, that `L_m +
    m + 2` is the least length of a certified window, plain and witnessed, and that `2^m ≤ (m + 1) L_m`; the last two
    give `R_m ≥ 2^m / (m + 1) + m + 2`. It also states that in the token automaton of the family `E` and `Y` are
    distinct states with the same acceptance and the same transitions, as their rows in Table 1 show. Two such states
    recognize the same language, so this is the theorem's (p. 13) "is not minimal". The state count `n_m` with every
    state live is item 34, the shortest windows item 35, the family over a shared table item 38 and the upper bounds
    item 39; the asymptotic forms and Vorel's theorem are out of scope, as declared.

34. **Theorem 6, the state count** (`theorem_6_state_count`). Faithful. `2 n_m = m² + 5m + 12` for the constructed
    automaton of the cycle family, every state live, and the live states finitely many and `n_m` of them: the theorem's
    "`n_m` live states in its constructed automaton".

35. **Theorem 6, the shortest windows** (`theorem_6_shortest_windows`). Faithful. The window `r^(m+1) t a^(L_m - 1) #`,
    `a` the letter `false`, has `L_m + m + 2` bytes, is model-certified at its last byte, is completely tokenizable, and
    scans as a token of all but its last byte followed by that byte: the sentence before Theorem 6. Every
    model-certified window of that length is `r^(m+1) t w #` for a common word `w` of `L_m - 1` letters, certified at
    its last byte and at no other origin, completely tokenizable and scanned as the same two tokens: the caption of
    Table 2, for every `m`.

36. **Table 2** (`table_2`). Faithful. On each of the nine rows `(m, n_m, L_m, R_m)` the constructed automaton has `n_m`
    states, `lcm(1, …, m)` is `L_m`, and `R_m` is the least length of a model-certified window and of a witnessed one;
    with item 34 the states are live, as the column says. The nodes column and the caption's count of the minimal
    automaton are out of scope, as declared.

37. **Table 2, the density of the family** (`table_2_density`). Faithful. `2 n_m = m² + 5m + 12`, `n_(m+1) - n_m = m +
    3` (no truncation, the sizes increasing), `m + 3 ≤ n_m`, and for every `n ≥ 9` the member with the largest `n_m ≤ n`
    has `m ≥ 1`, `n < n_(m+1)` and `n < 2 n_m`: the remark after Table 2. The asymptotic conclusion drawn from it is out
    of scope, as declared.

38. **Theorem 6, the shared table** (`theorem_6_shared_table`). Faithful. The automaton `taut` holding `Q` once,
    compared with Table 1 above, accepts the words of Table 1's automaton over `(Q, δ, s_i, {f})`, so the model has the
    same certificates; Lemmas 4 and 5 hold for it with `δ(s_i, w) = f` for acceptance; a model certificate, plain or
    witnessed, exists exactly when a word sends every `s_i` to `f`; the least length is `ℓ + m + 3`; and it has `|Q| +
    2m + 6` states, all live when `B` is strongly connected and `m ≥ 1`. The inequality `N ≤ 3 |Q| + 6`, for distinct
    `s_i`, serves only the asymptotic form, out of scope with Vorel's theorem.

39. **Theorem 6, the upper bounds** (`theorem_6_upper_bounds`). Faithful. Over `n` live states a model-certified window
    of fewer than `K` bytes exists when one exists, and a witnessed one of fewer than `K (n + 1) 2^n` bytes when one
    exists: the theorem's "no larger order is possible".

40. **Theorem 7** (`theorem_7`). More general and implies the paper's. The equivalence of the model's `(b, 0)` with the
    predicate's three clauses holds with no standing assumption, where Section 7.1 assumes a non-empty token set and
    `q₀` live.

41. **Theorem 7, the published certificate** (`theorem_7_predicate`). Faithful to the paragraph's "the shipped
    predicate, the one that withholds vacuously certified bytes": the model's `(b, 0)` is the split-points certificate
    together with `δ⁺(q₀, b)` defined; for a certified `b` that conjunct is exactly non-vacuity, by Corollary 2 of the
    split-points paper (item 17 of its record).

42. **Section 7.1, the two quantifier readings** (`section_7_1_quantifier_readings`). Faithful. A state reachable from
    `q₀` with a `b`-transition into a live state is live with one, and conversely, so the two readings of the quantifier
    name the same states.

43. **Proposition 1, part 1** (`proposition_1_part_1`). Faithful. Over a prefix code, for `W` occurring in a word of
    `X*` and `o < |W|`, `(W, o)` is certified exactly when every factorization of every `u W v ∈ X*` has a factor
    boundary at `|u| + o` (the synchronizing split) and `W[o ..)` extends to a codeword.

44. **Proposition 1, part 2** (`proposition_1_part_2`). More general and implies the paper's. Forward: the Lean asks of
    `(y, z)` with `z = c₁ ⋯ c_m` only the implication `u y z v ∈ X* → u y ∈ X* ∧ z v ∈ X*`, without `y ∈ X*`, which the
    paper's synchronizing pair includes; the conclusion is `(y z, |y| + |c₁ ⋯ c_{m-1}|)` certified, as stated. Converse:
    the Lean derives the same implication for `(W[0, o), W[o ..))` from the certificate alone, without the paper's
    hypotheses `W<o ∈ X*` and `W≥o ∈ X`; under them the pair also lies in `X* × X*`, which is the rest of "is a
    synchronizing pair".

45. **Section 8, example one** (`section_8_example_one`). Faithful. The item states that `(ab, 0)` is witnessed over
    `{a, ab, b}`, that the model refuses `ab` at every origin, that the cloud after `a` is the single pair carrying
    origin 0, and that the cloud of `ab` is `{(ab, 0), (b, 1)}` (states named by trie prefixes). This is the paragraph
    (p. 17), "After `a`, the cloud is the single pair carrying origin 0", with the competing origin 1 seeded on the next
    byte because `a` is a token. The oracle counts of the paragraph are measurements.

46. **Section 8, example two** (`section_8_example_two`). Faithful: `(abc, 0)` witnessed over `{ab, abc, c}`, refused,
    and the cloud `{(abc, 0), (c, 2)}`, the competing origin arriving two bytes in from the accepting prefix `ab`.

47. **Corollary 3** (`corollary_3`). Faithful: an occurring `b` that the model refuses is not certified.

48. **Corollary 3, the occurrence hypothesis is necessary** (`corollary_3_vacuous`). Faithful: a non-occurring byte is
    certified and refused.

49. **Theorem 8, first claim** (`theorem_8`). Faithful: for `W ≠ []`, `C_k` is `F(W)` as unfolded above.

50. **Theorem 8, second claim** (`theorem_8_bounds`). Faithful: with finitely many live states, `n` of them, every pair
    of `C_k` is realized with `|u| ≤ n` and `|v| ≤ n - 1` (`n ≥ 1` when the cloud is non-empty).

51. **Theorem 8, third claim** (`theorem_8_nonempty`). Faithful.

52. **Corollary 4** (`corollary_4`). Faithful. For `W` a factor of a word of `X*`, the model certifies `(W, o)` exactly
    when `o < |W|` and in every factorization of every `u W v ∈ X*` the factor covering the last byte of the window
    begins at `|u| + o`.

53. **Corollary 5** (`corollary_5`). Faithful. With the same words of `X`, the two automata have the same origins on
    every non-empty window and the same certificates at every origin, from which the same shortest certified length
    follows. The paper's windows have `k ≥ 1`. Erasing kinds, taking the positive-width equivalent and minimizing the
    Boolean recognizer are instances, each preserving `X` (for the second, `lemma_1`).

54. **Corollary 5, the example** (`corollary_5_example`). Faithful. `kinds k`, which gives every binary word of length
    `k` its own kind, and `counter k` have the same words, `2^(k+1) - 1` and `k + 1` live states, finitely many in both,
    and the same certificates; `kinds k` accepts every word of length `k` as itself, some word tells any two of its live
    states apart, and every automaton over `Bool` with finitely many states that gives every word the kind `kinds k`
    gives it has at least `2^(k+1) - 1` live states: the paper's minimality of the kind-preserving automaton.

55. **Corollary 6** (`corollary_6`). Faithful. Under unique factorization and `X* ⊆ G`, the origins of `C_k` for `W ≠
    []` are exactly the covering origins of the completely tokenizable occurrences, `before` for those outside the
    window; every witnessed certificate is model-certified; and on an occurring window the model certifies exactly the
    witnessed certificates.

56. **Corollary 6, prefix codes** (`corollary_6_prefix_codes`). Faithful.

57. **Corollary 6, the two examples** (`corollary_6_examples`). Faithful: `{a, ab}` and `ab*` satisfy both hypotheses
    and are not prefix codes, with `abStar`'s words shown to be `a b^n`.

58. **Section 9.2, unique factorization alone is not enough** (`section_9_2_unique_not_enough`). Faithful. Over `{a, ab,
    bb}`: unique factorization, `(ab, 0)` witnessed, the factorization `a | bb` of `abb` holding the window at offset 0
    with the last window byte covered from offset 1, `abb` not completely tokenizable, the model refusing `ab`, `X* ⊄
    G`; and `{a, ab, b}` without unique factorization.

59. **Theorem 9, the equivalence** (`theorem_9`). Faithful: (1) iff (2) and (1) iff (3), each condition as unfolded. The
    automaton for `Pref₊(X*)` and the bound on the returned words are items 61 to 64; the decision and its time bound
    are out of scope, as declared.

60. **Theorem 9, the obstruction** (`theorem_9_obstruction`). Faithful: when (3) fails at `u`, `r`, `z` with a
    factorization `gs` of `r z`, then `u :: gs` factors `u r z` and is not its scan.

61. **Theorem 9, the automaton for `Pref₊(X*)`** (`theorem_9_prefix_automaton`). Faithful. A word is a non-empty prefix
    of a word of `X*` exactly when it is non-empty and spelled from `q₀` by a path of the automaton `P` of the proof,
    `PPath` as unfolded above.

62. **Theorem 9, the path steps of `P`** (`theorem_9_prefix_automaton_steps`). Faithful. The two constructors of `PPath`
    written out: an empty path stays where it is, and a path on `b :: r` begins with a `δ`-step into a live state or, at
    an accepting state, with a `δ`-step from `q₀` into a live state.

63. **Theorem 9, the returned words** (`theorem_9_returned_words`). Faithful. With `n` live states and a start state
    that does not accept, the paper's standing assumption, which the proof's `|u| ≤ n - 1` uses, a failure of (3) has
    witnesses `u`, `r`, `z` of total length at most `n² + 2n - 2`; a failure gives a word, so `n ≥ 1` and the
    subtraction is exact.

64. **Theorem 9, the returned words one by one** (`theorem_9_returned_words_parts`). More general and implies the
    paper's. The three words can be chosen with `|u| ≤ n`, `|u| ≤ n - 1` when the start state does not accept, `|r| ≤
    n²` and `|z| ≤ n - 1` at once, the standing assumption not being needed for `r` and `z`; summed under it, this is
    item 63's bound.

65. **Theorem 9, the obstructions of the examples** (`theorem_9_examples`). Faithful. For `{a, ab, bb}` the words `a`
    and `ab` of `X` with the factorization `bb` of `r z`, for `{a, ab, b}` the words `a`, `ab` with `b`, and for `{0,
    00, 01}` the words `0`, `00` with `0`, together with the factorization `0`, `0` of `00` that the scan does not take;
    and each set outside the class. These are the paper's three obstructions `abb`, `ab` and `00`.

66. **Theorem 9, the comment obstruction** (`theorem_9_comment_obstruction`). More general and implies the paper's.
    Every token set with `s s` and `s s t` in `X` and a word of `X*` beginning with `t` is outside the class, the
    factorization beginning with `s s` not being the scan; the paper's C-like row is the instance with `s` the slash and
    `t` the tab, its token set being out of scope, as declared.

67. **Lemma 6, the segmentations** (`lemma_6_segmentation`). Faithful. An input is completely tokenizable exactly when
    it is the flatten of non-empty accepted words none of which extends, within the rest of the input, to a longer
    accepted word from its start: the sentence of Section 9.3 that the armed-run automaton implements.

68. **Lemma 6, the armed-run automaton** (`lemma_6_automaton`). Faithful. The transition rule, the initial state and the
    final states of `armed` written out, as unfolded above: the armed set moves to its live image and the edge is
    forbidden when that image accepts, the current component is read from `q₀` at `⊥`, the mark is set exactly when the
    edge leaves `⊥`, and an accepting `q'` may be committed and armed. This is the paper's prose with the rule fixed.

69. **Lemma 6, the automaton recognizes `𝒢`** (`lemma_6_recognizes`). Faithful. A path from `(⊥, ∅)` to a state at `⊥`
    spells `x` with the marks `ms` exactly when `x` is completely tokenizable and `ms` marks exactly its token
    boundaries below `|x|`; so the accepted words are `𝒢`, and the marks of an accepting path are determined by its
    word: "it recognizes exactly `𝒢`", with the marks of Section 9.4.

70. **Lemma 6, the states** (`lemma_6_state_count`). Faithful. The pairs of a live state or `⊥` with a set of live
    states are finitely many and exactly `(n + 1) 2^n`; every edge enters one; and the states reached and the states
    retained are finitely many and at most that many: "at most `(n + 1) 2^n` of them", for the automaton and for `Z`.

71. **Lemma 6** (`lemma_6`). Faithful. `Fact(Z)` accepts `W`, with some marks, exactly when `W` is a factor of a
    completely tokenizable input, and its accepting paths are the paths of `Z` between retained states.

72. **Lemma 6, with the marks** (`lemma_6_marks`). Faithful. A path between retained states spells `W` with `ms`, from
    and to states at `⊥` or not as `e₀` and `e₁` say, exactly when some completely tokenizable `u W v` has its
    boundaries at the gaps below `|W|` where `ms` marks them, a boundary at gap 0 as `e₀` says and one at gap `|W|` as
    `e₁` says: Section 9.4's "the trimmed `Z`, whose paths are the greedy histories", the end of the window included.

73. **Lemma 6, the last marked edge** (`lemma_6_origin`). Faithful. On an accepting path that spells `u W v`, `W`
    non-empty, the sub-path over `W` has origin `o` exactly when the token covering the last byte of the occurrence
    begins at gap `o`: the paper's "the last marked edge of a path locates the start of the token covering the last byte
    it spells".

74. **Lemma 6, the general form** (`lemma_6_general`). More general and implies the paper's. For every marked graph, a
    path between retained states spells `W` with `ms` exactly when `W` and `ms` are the middle of an accepting path, and
    the trim accepts what the graph accepts: the proof's stem-and-suffix argument, of which Lemma 6 is the case of `Z`
    and the paths of `Φ` another.

75. **Theorem 10, the two components** (`theorem_10_product`). Faithful. `chosenGraph` has the steps `ChosenStep` as
    edges, `U(Q⁺)` as initial and the `V(∅, q)` as final states, and its paths are the runs; `Fact(Z)` is the trimmed
    `armed` with every retained state initial and final; and `synth` is their product, which reads one byte in both.

76. **Theorem 10** (`theorem_10`). Faithful. The product accepts exactly the windows the model certifies that occur; an
    accepted window has one certified origin and a completely tokenizable `u W v` whose token covering the last byte
    begins at it; the reached states are finitely many and at most `K (n + 1) 2^n`; a shortest witnessed model
    certificate exists when one does, with its origin and an input, below that length; and exhaustion below that length
    is exhaustion at every length. The search as a procedure and PSPACE are out of scope, as declared.

77. **Theorem 10, the origin** (`theorem_10_origin`). Faithful. On an accepting product path over a window certified at
    `o`, the chosen-origin component is a `U` state after the byte at `i` exactly when `i < o`: "the chosen-origin
    component gives its origin".

78. **Theorem 10, an instance** (`theorem_10_example`). An instance: the paper has no example here. Over `{0, 00, 01}`,
    the token set of the vacuous window of Section 2, the product accepts `10`, and the chosen-origin automaton accepts
    `1001`, which the model certifies, while the product rejects it, the window occurring nowhere: item 76 on both
    sides.

79. **Theorem 11, the characterization** (`theorem_11_characterization`). Faithful to the semantic content of the first
    sentence. `Occ_Z` is "W occurs in a completely tokenizable input", "outside `Bad_Z`" is "every such occurrence has
    origin `o`" (with `o < |W|`, since a path has no origin `o ≥ k`), together `Occurs W ∧ CertifiedWindow W o`, and
    `Bad_Φ` is "some factorization of a word of `X*` covers the last byte of an occurrence from an origin other than
    `o`", which is `∃ p, InF W p ∧ p.2 ≠ some o` by Theorem 8. The graphs and the observer are items 80 to 90, and the
    length bound and the shortest missed window items 91 to 93; decidability as a procedure and the EXPSPACE bound are
    out of scope, as declared.

80. **Theorem 11, the candidates of `Z`** (`theorem_11_occ_bad_Z`). Faithful. A candidate is in `Occ_Z` and outside
    `Bad_Z`, both written out over the paths of `Z` between retained states, exactly when it is a witnessed certificate:
    the first sentence of the proof.

81. **Theorem 11, the graph `Φ`** (`theorem_11_phi`). Faithful. The edges, the initial state and the final states of
    `phi` as unfolded above, by `Iff.rfl`.

82. **Theorem 11, the accepting paths of `Φ`** (`theorem_11_phi_accepting`). Faithful. An accepting path spells `x` with
    `ms` exactly when `x` is non-empty and some factorization of `x` into words of `X` has a factor beginning at byte
    `g` exactly where `ms` marks `g`: "its accepting paths are exactly the factorizations of non-empty words of `X*`".

83. **Theorem 11, the paths of the trimmed `Φ`** (`theorem_11_phi_factors`). Faithful. A path between retained states
    spells `W` with `ms` exactly when some non-empty factorization of some `u W v` has its factor starts in the
    occurrence where `ms` marks them. The paper says "factors of words of `X*`", which differs only for the empty window
    over an empty `X`, the corner `NOTES.md` records; for non-empty windows the two agree, and the Lean states the true
    version.

84. **Theorem 11, the state count of `Φ`** (`theorem_11_state_counts`). Faithful. The retained states of `Φ` and of `Z`
    are finitely many, `f ≤ n + 1` and `N ≤ (n + 1) 2^n`.

85. **Theorem 11, the candidates of `Φ`** (`theorem_11_bad_phi`). Faithful. `Bad_Φ` as defined, then as a factorization
    of a word of `X*` containing `W` whose factor covering the last byte does not begin at gap `o`, then as the cloud
    carrying an origin other than `o`: the proof's use of Theorem 8.

86. **Theorem 11, the characterization through the graphs** (`theorem_11_missed`). Faithful. The model misses `(W, o)`
    exactly when `(W, o) ∈ Occ_Z ∩ Bad_Φ \ Bad_Z`, the first sentence of the theorem.

87. **Theorem 11, the observer** (`theorem_11_observer`). More general and implies the paper's. The initial state and
    the steps before, at and after the mark are the proof's, restated by `rfl` for any two Boolean-marked graphs, and so
    is the run, with the mark at byte `o` and with none when `o ≥ |W|`; the proof's observer is the instance `Z`, `Φ`.

88. **Theorem 11, the observer's sets** (`theorem_11_observer_invariant`). More general and implies the paper's. For any
    two graphs, before the mark the observer holds the ends of the paths between retained states that spell the prefix
    read, and after it the ends of those that have origin `o` and of those that do not: the proof's right and wrong
    sets.

89. **Theorem 11, the observer's acceptance** (`theorem_11_observer_accepts`). Faithful. At the end of the window, `R_Z
    ≠ ∅`, `B_Z = ∅` and `B_Φ ≠ ∅` past the mark exactly when `(W, o)` is missed.

90. **Theorem 11, the observer's states** (`theorem_11_observer_states`). Faithful. The states of the observer, one or
    two subsets of the retained states of each graph, are finitely many and exactly `2^(N + f) + 4^(N + f)`, the
    observer stays among them, and the states it reaches are finitely many and at most that many, and at most the bound
    with `(n + 1) 2^n` for `N` and `n + 1` for `f`.

91. **Theorem 11, the decision** (`theorem_11_decision`). Faithful. Every missed window has a missed window of fewer
    than `2^(N + f) + 4^(N + f)` bytes, so global completeness is the absence of missed windows below that length, and
    below the bound in `n`: the length bound the decision rests on. Decidability as a procedure, the EXPSPACE bound and
    the running time are out of scope, as declared.

92. **Theorem 11, the shortest missed window** (`theorem_11_shortest`). Faithful. When the model is not globally
    complete, some missed `(W, o)` is of least length, has at least two bytes and fewer than `2^(N + f) + 4^(N + f)`,
    has `o < |W|`, a completely tokenizable input with the covering token at `o`, and a factorization of a word of `X*`
    covering the last byte from another start: the theorem's shortest missed window with its origin and its two inputs.

93. **Theorem 11, the data of a missed window** (`theorem_11_data`). Faithful. Every missed window has an origin that is
    an offset of it and the two inputs.

94. **Theorem 11, the examples after it, through the graphs** (`theorem_11_examples_graphs`). Faithful. Over `{a, ab,
    b}` and `{a, ab, bb}` the candidate `(ab, 0)` is in `Occ_Z ∩ Bad_Φ \ Bad_Z` and accepted by the observer, with 2 the
    least missed length; over `{a}` and `{a, ab}` no candidate is in the three sets and the observer accepts none; and
    over `{a, ab, b}` the graph `Φ` accepts `ab` with exactly the marks of `a | b` and of `ab`.

95. **Theorem 11, the examples after it** (`theorem_11_examples`). Faithful. Over `{a, ab, b}` the missed `(ab, 0)` with
    the input `ab` and the factorization `a | b`, which covers the last byte from origin 1; over `{a, ab, bb}` the same
    window and input with `a | bb` of `abb`; each shortest, since every missed window has two bytes; and global
    completeness over `{a}` and `{a, ab}`.

96. **Definition 3** (`definition_3`). Faithful: a boundary at a complete input is a token start or the end, and the
    three verdicts are by `Iff.rfl`.

97. **Definition 3, one verdict** (`definition_3_verdicts`). Faithful: a non-occurring window is forced and crossed at
    every gap, and an occurring one has exactly one of the three verdicts at each gap.

98. **Remark 2** (`remark_2`). Faithful: `(W, o)` certified iff `o < |W|`, gap `o` forced and gaps `o + 1, …, k - 1`
    crossed; and a one-byte window forced at gap 0 iff the split-points `Certified b`, the certified split point (whose
    vacuous case is included on both sides). The fixed safe boundary of Section 2 is a forced gap by definition.

99. **Section 11, the profile example** (`section_11_profile_example`). Faithful. Over `{0, 1, x, 001x, 011x}`, gaps 0
    and 1 of `0011` are forced, the scans of `0011x` and `0011` are as stated, gaps 2, 3 and 4 are open, the covering
    origin is 3 in `0011` and 1 in `0011x`, and no infix of the window is certified at any origin.

100. **Proposition 2** (`proposition_2`). More general and implies the paper's. The equivalence holds for every set `R`
     of pairs with `g ≤ |W|`, without the width bounds `1 ≤ |W| ≤ H`, which only restrict `R`. The soundness side is the
     paper's (one partition, as unfolded above).

101. **Proposition 2, the remarks after it** (`proposition_2_remarks`). Faithful. An occurring window has at most one
     certified origin, and gap `|W|` is forced exactly when `(W c, |W|)` is certified for every byte `c`. A byte that
     cannot follow gives a window that occurs nowhere and is certified vacuously, so this is the paper's "every byte `c`
     that can follow".

102. **Section 11, decidability, the two questions** (`section_11_decidability_questions`). Faithful, by unfolding
     `Forced` and `Crossed`.

103. **Section 11, decidability, the path questions** (`section_11_decidability_paths`). Faithful. For `g < |W|`, not
     forced and not crossed are paths of the trimmed armed-run automaton between retained states spelling `W` with the
     mark at `g` false, resp. true; for `g = |W|` a path ending away from `⊥`, resp. at `⊥`, the end-of-input closure
     counting as a mark: the paragraph's markings "with, or without, a mark at gap `g`".

104. **Section 11, decidability, bounded inputs** (`section_11_decidability_bounded`). More general and implies the
     paper's. With `N = 3 (k + 1)(n + 1) 2^n` for `n` live states, the verdicts of a gap `g ≤ k` and the occurrence of
     `W` are determined by the completely tokenizable inputs of fewer than `N` bytes: the paragraph's "decidable
     emptiness", with an explicit bound, that of Theorem 12's membership proof, read over the live states, which are at
     most the states.

105. **Section 11, decidability, a shortest counterexample** (`section_11_decidability_shortest`). More general and
     implies the paper's. A gap that is not forced has a shortest completely tokenizable input with a crossing
     occurrence, and one that is not crossed a shortest one with a cut occurrence, each of fewer than `N` bytes: the
     paragraph's "with a shortest counterexample", with the bound in the live states.

106. **Section 11, decidability, the bounds of Lemma 7** (`section_11_decidability_short_contexts`). Faithful. Over `n`
     states, a gap `g ≤ k` is forced exactly when it is a boundary at every occurrence in a completely tokenizable input
     of at most `k + 2n` bytes, and `W` occurs exactly when it occurs in such an input: Theorem 13's bounds read on the
     profile.

107. **Theorem 12, the token set of the reduction** (`theorem_12_token_set`). Faithful. Nothing enters the root, the
     root does not accept and is not re-entrant, and the accepting states are `V 0`, the paper's `V_1`, and `D`; the one
     token kind and the five symbols are the types `Unit` and `Sym`.

108. **Theorem 12, the state count** (`theorem_12_state_count`). Faithful. With every source finite there are `Σ |Q_i| +
     m + 4` states: the root, the `m + 1` level states, `U`, `D` and the copies.

109. **Theorem 12, the tokens** (`theorem_12_tokens`). Faithful. The tokens are `x`, the words `x # y $` for every `y`,
     and the words `x^(i+2) # y $` with `y` rejected by source `i`, which is `d = 2, …, m + 1` with `y ∉ L(A_(d-1))`
     under the shift.

110. **Theorem 12, the function `λ`** (`theorem_12_lambda`). Faithful. `λ(y)` lies between 1 and `m + 1`, is 1 exactly
     when every source accepts `y`, and is `i + 2` exactly when source `i` rejects `y` and every later source accepts
     it, which determines it and is the paper's definition under the shift.

111. **Theorem 12, the first observation** (`theorem_12_first_observation`). Faithful. At every occurrence of
     `x^(m+1) #` in a completely tokenizable input a word `y $` follows the window and a token begins at its first byte.

112. **Theorem 12, the second observation** (`theorem_12_second_observation`). Faithful. At the start of an input,
     `x^(m+1) # y $` is scanned as `m + 1 - λ(y)` single bytes `x` and a token of `λ(y) + |y| + 2` bytes, followed by
     the scan of the rest; after a prefix `u` at whose end a boundary lies, the boundaries up to the `$` are the offsets
     `0, …, m + 1 - λ(y)` and the offset after the `$`; and `x^(m+1) # y $` is completely tokenizable for every `y`. The
     two forms are the paper's "a scan standing at a boundary followed by `x^(m+1) # y $`", the subtraction being exact
     since `λ(y) ≤ m + 1`.

113. **Theorem 12, the third observation** (`theorem_12_third_observation`). Faithful. At an occurrence followed by `y
     $`, the token holding the `#` begins at gap `m + 1 - λ(y)`, a gap `g ≤ m + 2` is a boundary exactly when `g + λ(y)
     ≤ m + 1`, and gap `m` is a boundary exactly when every source accepts `y`.

114. **Theorem 12, the reduction** (`theorem_12_reduction`). Faithful. The window occurs whatever the sources are; gap
     `m` is a boundary at some occurrence exactly when a common word exists, is crossed exactly when none does, is
     crossed by a token at some occurrence exactly when some source rejects some word, and is open exactly when both
     hold. The three classes and polynomiality are out of scope, as declared.

115. **Theorem 12, the fixed instance** (`theorem_12_instances`). Faithful. Over the single source that accepts only the
     empty word, gap 1 of `x x #` is open: the paper's fixed instance of the verdict open. A source that accepts no
     word, where the gap is crossed and the window occurs, and one that accepts every word, where it is forced, are
     further true instances of item 114. The remapping that uses the fixed instance is out of scope, as declared.

116. **Theorem 12, the remarks after it** (`theorem_12_crossing_existence`). Faithful. For `1 ≤ j ≤ m` a token crosses
     gap `j` at some occurrence exactly when some source `i` with `m ≤ i + j` rejects some word, which is the paper's
     `A_(m+1-j), …, A_m` under the shift; gap 0 is forced and gaps `m + 1` and `m + 2` are crossed. The polynomial-time
     decision is out of scope, as declared.

117. **Corollary 7, the length** (`corollary_7_length`). Faithful. With `ℓ` the least length of a common word, `ℓ + m +
     3` is the least length of a completely tokenizable input with an occurrence of the window at which gap `m` is a
     boundary.

118. **Corollary 7, the cycle family** (`corollary_7_cycle_family`). Faithful. `2 |St| = m² + 3m + 8`; for `m ≥ 2` a
     state is live exactly when it is not the copy of the single state of the first cycle, and twice the number of live
     states, finitely many, is `m² + 3m + 6`; the window has `m + 2` bytes; the least length is `L_m + m + 2`; and `2^m
     ≤ (m + 1) L_m`. The form `2^Ω(√n)` is out of scope, as declared.

119. **Corollary 7, the shared table** (`corollary_7_shared_table`). Faithful. Over the sources `(Q, δ, s_i, {r})` the
     automaton `saut` holding `Q` once accepts the words of the reduction's automaton and emits tokens of the same
     lengths; gap `m` is a boundary at some occurrence exactly when a word sends every `s_i` to `r`; the least length is
     `ℓ + m + 3`; and it has `|Q| + m + 4` states, all live when `B` is strongly connected with more than one state and
     `m ≥ 1`. The inequalities `m + 2 ≤ N` and `N ≤ 2 |Q| + 4` serve only the asymptotic form, out of scope with Vorel's
     theorem.

120. **Corollary 7, the scan depends on the accepted words alone** (`corollary_7_scan_congruence`). Faithful. Two
     automata with the same words emit tokens of the same lengths on every input, the kinds possibly differing, and so
     have the same completely tokenizable inputs, boundaries, covering tokens, occurrences, verdicts and certified split
     windows: the proof's "the scan depends on the accepted words alone".

121. **Theorem 12, the configurations of the membership proof** (`theorem_12_configurations`). Faithful. The graph
     `config` as unfolded above, by `Iff.rfl`, with `ofMark` and the three values of the bit: the paper's machine clause
     by clause.

122. **Theorem 12, the membership proof** (`theorem_12_membership`). More general and implies the paper's. For a
     non-empty window and `g ≤ k`, the graph asked for a set bit accepts some input exactly when `g` is a boundary at
     some occurrence, asked for a clear bit exactly when a token crosses `g` at some occurrence, and its accepted inputs
     are the completely tokenizable ones with such an occurrence; the reached configurations are finitely many and at
     most `3 (k + 1)(n + 1) 2^n`, and an accepted input can be replaced by one below that length. The paper's `n` counts
     all states, the Lean's the live ones.

123. **Theorem 12, the membership proof, an instance** (`theorem_12_membership_example`). An instance: the paper has no
     example here. Over `{a, ab, b}` with the window and the input `ab`, the graph accepts at gap 0 when asked for a set
     bit and not for a clear one, at gap 1, which the token `ab` crosses, when asked for a clear bit and not for a set
     one, and at gap 2 the end of the input sets the bit, as the scan `ab` says.

124. **Theorem 12, the length bounds of the membership proof** (`theorem_12_membership_lengths`). More general and
     implies the paper's. A gap `g ≤ k` that is a boundary, or crossed by a token, at some occurrence is so at an
     occurrence in a completely tokenizable input of fewer than `3 (k + 1)(n + 1) 2^n` bytes for `n` live states, which
     implies the bound over all states.

125. **Corollary 7, the upper bound** (`corollary_7_upper_bound`). Faithful. The same two bounds with `n` the number of
     states, as the corollary states them.

126. **Lemma 7, the two lists** (`lemma_7_lists`). Faithful. For every choice `C`, `entry q` is a shortest non-empty
     word from `q₀` to `q` when one exists, `exit p b` is a shortest word with the exit property, stated for any
     predicate equivalent to it, and `𝒰`, `𝒱` and the words with `b = ⊥` are as the lemma defines them.

127. **Lemma 7, the choices exist** (`lemma_7_choices`). Faithful. A choice exists for every automaton, so the
     statements about a choice are not vacuous.

128. **Lemma 7, the lengths** (`lemma_7_lengths`). Faithful. Over `n` states the words of `𝒰` have at most `n` bytes,
     those of `𝒱` at most `n²`, and those with `b = ⊥` at most `n`.

129. **Lemma 7** (`lemma_7`). More general and implies the paper's. The three claims hold for every choice, for every
     `o` in place of `0 ≤ o < k` and for the empty window as well: an occurrence gives a completely tokenizable `u W v`
     with `u ∈ 𝒰` and `v` empty or a `v_{p,⊥}`; a crossing of gap `g` gives one with the crossing at offset `|u|`; and
     an occurrence whose token containing the last byte does not begin at gap `o` gives one with `u ∈ 𝒰` and `v ∈ 𝒱`.

130. **Lemma 7, an instance** (`lemma_7_examples`). An instance: the paper has no example here. Over `{a, ab, b}`, `a`
     is the shortest entry to the state `a`, `b` the shortest exit from it for `⊥`, and there is no exit from `a` for
     `q₀` and none from `ab` for `⊥`; over `{a, abx, b, x}`, whose trie has six live states, `abx` is completely
     tokenizable with the token holding the last byte of `ab` not beginning at gap 1, a fact of Section 2, and some
     input shows the same with `|u| ≤ 6` and `|v| ≤ 36`.

131. **Theorem 13, the length bounds** (`theorem_13_length_bounds`). Faithful. Over `n` states, an occurrence and a
     crossing of a gap `g ≤ k` are each found in an input of at most `k + 2n` bytes, and an occurrence refuting an
     origin in one of at most `k + n² + n`, when some completely tokenizable input has one. The origin ranges over all
     of `ℕ`, which only adds meaningless instances.

132. **Theorem 13, the lists decide the questions** (`theorem_13_lists`). Faithful. Occurrence and crossing are decided
     by the inputs `u W v` with `u ∈ 𝒰` and `v` empty or a `v_{p,⊥}`, a part of `𝒱`, the verdict forced as the
     complement, and refutation of an origin by `u ∈ 𝒰` and `v ∈ 𝒱`: the paragraph after the theorem, with the smaller
     list for the first two, which implies the version with `𝒱`.

133. **Theorem 13, the sizes of the lists** (`theorem_13_list_sizes`). Faithful. Over `n` states `𝒰` is finite with at
     most `n + 1` words and `𝒱` finite with at most `n² + 1`.

134. **Theorem 13, the token sets of the reductions over two symbols** (`theorem_13_hardness_token_sets`). Faithful.
     Both automata have the symbols `0` and `1`, one kind and the `(N + 1) N + 3` states, a count the paper does not
     give; in both nothing enters the root, which does not accept and is not re-entrant; `D` alone accepts in the first,
     `D` and `Z` in the second.

135. **Theorem 13, the tokens of the first reduction** (`theorem_13_hardness_tokens`). Faithful. The tokens are `1` and
     the words `00 y 1` with `y` leading from `(s, 0)` to `(t, 0)`, and such a `y` exists exactly when `ReflTransGen E s
     t`, a path of length zero included, as reachability allows.

136. **Theorem 13, the reduction over two symbols** (`theorem_13_hardness_reduction`). Faithful. The window `1` occurs;
     a token crosses gap 0 at some occurrence exactly when a path leads from `s` to `t`; and gap 0 is forced, `(1, 0)`
     is certified and `(1, 0)` is witnessed, each exactly when none does.

137. **Theorem 13, the reduction for occurrence** (`theorem_13_hardness_occurrence`). Faithful. In the second automaton
     the tokens are `0` and the words `00 y 1`, the input `00 y 1` is one token, and `1` occurs exactly when a path
     leads from `s` to `t`.

138. **Theorem 13, the states that are not live** (`theorem_13_hardness_not_live`). Faithful. In both automata a state
     `(v, j)` is live exactly when the root leads to it and it leads to `(t, 0)`, so the states from which `(t, 0)` is
     not reached are not live, among them every state of a vertex with no path to `t`; on the graph with the single edge
     from `0` to `1`, asked for a path from `1` to `0`, the state `(1, 0)` is reached on `00` and is not live in either.
     This is the proof's "the states `(v, j)` from which `(t, 0)` is not reached are not live", and an instance of the
     statement's "these reductions do not guarantee that every state is live".

139. **Theorem 13, the token set over live automata** (`theorem_13_live_token_set`). Faithful. Seven symbols and one
     kind; every state live, for every graph; nothing entering the root, which does not accept and is not re-entrant;
     and `A` and `D` the accepting states.

140. **Theorem 13, the reduction over live automata** (`theorem_13_live_reduction`). Faithful. `ac` occurs; `(ac, 0)` is
     certified, and witnessed, exactly when no path leads from `s` to `t`; and for a word `y` over `0` and `1` from `(s,
     1)` to `(t, 1)`, here `P s 0` and `P t 0`, the input `a c y #` scans as `a` and `c y #`.

141. **Theorem 13, the coding over three symbols** (`theorem_13_three_symbols`). Faithful. The paper's codewords; every
     state of the coded automaton live, its start state not entered, not accepting and not re-entrant; every occurrence
     of `21` in a completely tokenizable coded input the coding of an occurrence of `ac` in a completely tokenizable
     input; and `(21, 0)` certified, and witnessed, exactly when no path leads from `s` to `t`.

142. **Theorem 13, the coding over two symbols** (`theorem_13_two_symbols`). Faithful. The same over two symbols, with
     the paper's codewords `1`, `01` and `00 1^i 00` and the window `101`.

143. **Theorem 13, the hardness reductions, an instance** (`theorem_13_hardness_instances`). An instance: the paper has
     no example here. On the graph with the single edge from `0` to `1`, the questions from `0` to `1` and from `1` to
     `0` take the two sides of the equivalences of items 136 to 142: a crossing, no certificate of `(1, 0)`, `1`
     occurring in the second automaton and no certificate of `(ac, 0)`, `(21, 0)` or `(101, 0)`, against a forced gap, a
     witnessed `(1, 0)`, `1` occurring nowhere in the second automaton and the three coded pairs witnessed.

144. **Theorem 13, the pairs decided by one gap** (`theorem_13_short_windows_one_gap`). Faithful. `(W, 0)` for one byte
     and `(x y, 1)` are certified exactly when gap 0, resp. gap 1, is forced, and `(x y, 0)` is not certified unless gap
     0 is forced.

145. **Theorem 13, the origin 0 when gap 0 is forced** (`theorem_13_short_windows_forced`). Faithful. With gap 0 of `x
     y` forced, no accepted word holds `x y` after its first byte; an occurrence refutes the origin 0 exactly when gap 1
     is a boundary, where the token containing `y` then begins; and then `x` is a token, the token at gap 1 is `y v'`
     for the first `k` bytes `v'` after the occurrence, with the next boundary `k + 1` bytes later and none between, and
     `x y v'` is completely tokenizable with the boundaries 0, 1 and its end: "the input cut down to that byte and that
     token is still scanned as the two".

146. **Theorem 13, the case `x ≠ y` over two symbols** (`theorem_13_short_windows_two_symbols`). Faithful. With every
     symbol `x` or `y`, `x ≠ y` and gap 0 forced, the origin 0 is refuted exactly when `δ(q₀, x)` accepts, some `y^j`
     with `j ≥ 1` is accepted and, for the least such `j`, no `x y^l` with `1 ≤ l ≤ j` is.

147. **Theorem 13, the input `x y^j`** (`theorem_13_short_windows_input`). More general and implies the paper's. For
     every automaton and alphabet, `x = y` allowed, the criterion's conditions make `x y^j` scan as `x` and `y^j` and
     refute the origin 0 at offset 0, with `j ≤ n`. The statement's `j` is the paper's `j` minus one, as its docstring
     says, so that `j ≥ 1` needs no hypothesis.

148. **Theorem 13, the pair `(x y, 0)` with `x ≠ y` over two symbols**
     (`theorem_13_short_windows_two_symbols_certified`). Faithful. The pair is certified exactly when gap 0 is forced
     and the criterion fails.

149. **Theorem 13, the case `x = y`** (`theorem_13_short_windows_same_byte`). More general and implies the paper's. Over
     every alphabet, where the paper's paragraph is set over two symbols: with gap 0 of `x x` forced, a refuting
     occurrence exists exactly when `A' = δ(q₀, x)` accepts and `R = δ(A', x)` does not, undefined included; then `x x`
     scans as `x` and `x`; and `(x x, 0)` is certified exactly when gap 0 is forced and `A'` does not accept or `R`
     does.

150. **Theorem 13, the bound for the origin 1** (`theorem_13_short_windows_bound_origin_one`). More general and implies
     the paper's. Over every alphabet, an occurrence refutes the origin 1 exactly when a token crosses gap 1, and a
     refuting input of at most `2n` bytes exists when one exists.

151. **Theorem 13, the bound for the origin 0** (`theorem_13_short_windows_bound_origin_zero`). More general and implies
     the paper's. With gap 0 forced and the origin 0 refuted, an input of at most `n + 1` bytes refutes it, two symbols
     being needed only when `x ≠ y`; with gap 0 not forced, one of at most `2n + 1` bytes does, over every alphabet.

152. **Theorem 13, the linear bound** (`theorem_13_short_windows_bound`). More general and implies the paper's. For
     either origin of `x y`, a refuting input of at most `2n + 1` bytes exists when one does, two symbols being needed
     only when `x ≠ y`: the theorem's "at most `2n + 1` bytes whenever one exists", which it states over two symbols.

153. **Theorem 13, the token set of the cycle family** (`theorem_13_cycle_token_set`). Faithful. For `x ≠ y` and `n =
     m + 2`, the automaton on `Fin n` reads `x` from the root `0` into `1` and `y` from every other `q` into `q + 1`
     modulo `n`, has no other transitions, accepts at `1` alone, and has exactly the tokens `(x y^(n-1))^i x`.

154. **Theorem 13, the cycle family attains the bound** (`theorem_13_cycle_family`). Faithful. A shortest input refuting
     the origin 0 of `x y` has `2n + 1` bytes, and the token `(x y^(n-1))^2 x` is one, at its occurrence at offset `n`.

155. **Theorem 13, the family over two symbols** (`theorem_13_cycle_family_two_symbols`). Faithful. For every `n ≥ 2`
     some automaton over `Bool` with exactly `n` states needs `2n + 1` bytes for the origin 0 of `01`: "for every `n ≥
     2` some token set of `n` states over two symbols needs that many".

156. **Theorem 13, short windows, an instance** (`theorem_13_short_windows_instances`). An instance: the paper has no
     example here. Over `{0, 11}` gap 0 of `01` is forced, the criterion holds and `(01, 0)` is not certified; over `{0,
     01, 1}` the gap is forced, the criterion fails and the pair is certified; `(00, 0)` is not certified over `{0}` and
     is over `{001, 1}`; over `{a, bc}` gap 0 of `ab` is forced and the origin 0 refuted though no `b^j` is accepted;
     and the cycle family needs 5 and 7 bytes at `n = 2` and `n = 3`.

157. **Theorem 13, the token set of the quadratic family** (`theorem_13_quadratic_token_set`). Faithful. The root, `A`,
     the `P_i` and the `C_j` have exactly the paper's transitions, with `P_s` and `C_r` standing for `D`, the absence of
     every other transition is stated state by state, and exactly `A` and `D` accept.

158. **Theorem 13, the structure of the quadratic family** (`theorem_13_quadratic_structure`). Faithful. `r + s + 3`
     states, all live, and a root that does not accept, that nothing enters and that is not re-entrant; one kind and
     four symbols are the types `Unit` and `Letter`.

159. **Theorem 13, the input that refutes the origin** (`theorem_13_quadratic_input`). Faithful. For `r ≥ 1` the input
     `x y (a^(r-1) b)^s` is completely tokenizable, scans as `x` and `y (a^(r-1) b)^s`, refutes the origin 0 and has `r
     s + 2` bytes; the window occurs and `(x y, 0)` is not certified.

160. **Theorem 13, the lower bound of the quadratic family** (`theorem_13_quadratic_lower_bound`). Faithful. For `r, s ≥
     1`, at every occurrence the token containing `y` begins at gap 0 or at gap 1, and when it does not begin at gap 0
     the bytes after the occurrence begin with `(a^(r-1) b)^s`.

161. **Theorem 13, the quadratic order** (`theorem_13_quadratic`). Faithful. For `r, s ≥ 1` the least length of an input
     refuting the origin 0 of `x y` is `r s + 2`.

162. **Theorem 13, the word of Lemma 7 in the quadratic family** (`theorem_13_quadratic_exit_word`). More general and
     implies the paper's. `(a^(r-1) b)^s` is the only word with the exit property of `v_{P_0, C_0}`, written out, and it
     has `r s` bytes; the paper says it is the word `v_{P_0, C_0}`, which the only word of its kind is for every choice.

163. **Theorem 13, the number of states** (`theorem_13_quadratic_states`). Faithful. For `n ≥ 5`, `r = ⌊(n - 3) / 2⌋`
     and `s = ⌈(n - 3) / 2⌉`, written `(n - 3 + 1) / 2`, are at least 1, the automaton has `n` states, the least
     refuting length is `⌊(n - 3)² / 4⌋ + 2`, and the word of Lemma 7 has `⌊(n - 3)² / 4⌋` bytes.

164. **Theorem 13, the coding over three symbols** (`theorem_13_quadratic_three_symbols`). Faithful. The codewords `2`,
     `1`, `00`, `010`; `3 (r + s) + 3` states, all live; the root not accepting, not entered and not re-entrant; for `r,
     s ≥ 1` every occurrence of `21` in a completely tokenizable coded input the coding of one of `x y`; and the least
     refuting length `2 + (2r + 1) s`.

165. **Theorem 13, the coding over two symbols** (`theorem_13_quadratic_two_symbols`). Faithful. The codewords `1`,
     `01`, `0000`, `00100`; `6 (r + s) + 5` states, all live, with the same facts about the root; no `y` after a `y` in
     a completely tokenizable input of the four-symbol set, the step of the paper's argument; every occurrence of `101`
     the coding of one of `x y`; and the least refuting length `3 + (4r + 1) s`.

166. **Theorem 13, the shortest refuting inputs of the codings** (`theorem_13_quadratic_codings`). Faithful. In both
     codings the coding of `x y (a^(r-1) b)^s` refutes the origin 0 of the coded window, and every refuting coded
     occurrence is the coding of a refuting occurrence of `x y` followed by `(a^(r-1) b)^s`: "a shortest input refuting
     its origin 0 is the coding of `x y (a^(r-1) b)^s`".

167. **Theorem 13, the quadratic family, an instance** (`theorem_13_quadratic_instances`). An instance: the paper has no
     example here. At `r = s = 1` five states and the least lengths 3, 5 and 8, at `r = 2` and `s = 3` eight states and
     8, 17 and 30, which are `r s + 2`, `2 + (2r + 1) s` and `3 + (4r + 1) s`, and three scans by evaluation.

168. **Proposition 3, the characterization of the membership proof** (`proposition_3_characterization`). Faithful. For
     every choice of the lists, `(W, o)` is witnessed exactly when `o < |W|`, some `u W v` with `u ∈ 𝒰` and `v ∈ 𝒱` is
     completely tokenizable, and in every completely tokenizable such input the token containing the last byte of the
     occurrence at `|u|` begins at gap `o`: the opening of the membership proof, `o < |W|` being the paper's "gap `o`".

169. **Proposition 3, the symbols and the code** (`proposition_3_code`). Faithful. Letter `a` is number `a + 1`, the
     marker of `p` number `k + p + 1`, the numbers are exactly `1, …, k + n`, and symbol number `i` is written `1^i 0`.

170. **Proposition 3, the token automaton over the symbols** (`proposition_3_symbol_automaton`). Faithful. The root
     reads `m_p` into `p` and no letter; `p` reads a letter as `γ` does, a marker `m_r` with `r ≠ p` back into `p`, and
     not `m_p`; exactly the states of `P` accept; and the automaton over `0` and `1` is its `codedTrie` under the code
     `1^i 0`.

171. **Proposition 3, the token set** (`proposition_3_token_set`). Faithful. One kind; the root not accepting, not
     entered and not re-entrant; the accepting states those of `P`; under every state the chain of the words `1^j` up to
     the highest number it reads; and every state live as soon as `P` has a state. With no state the root is the only
     state and is not live, the corner `NOTES.md` records, so `0 < n` is what the paper's "every state is live" needs.

172. **Proposition 3, the state count** (`proposition_3_state_count`). Faithful. With at least two states the token
     automaton has `(n + 1)(k + n) + n` states, a count the paper does not give, as the docstring says.

173. **Proposition 3, the scans** (`proposition_3_scans`). More general and implies the paper's. Every completely
     tokenizable input is a coding; `c(m_p y)` is completely tokenizable exactly when `γ(p, π(y))` is defined; and in
     `c(m_p y₁ s y₂)` a token begins at `s` exactly when `s` is the marker of the state the letters before it reach,
     under the weaker hypothesis that the letters up to `s` are defined at `p`, which a completely tokenizable `c(m_p
     y)` gives.

174. **Proposition 3, the forward direction** (`proposition_3_forward`). Faithful. A word `w` of rank one leading to `r`
     makes `0 c(w m_r)`, with its origin at the first byte of `c(m_r)`, a witnessed certified split window.

175. **Proposition 3, the converse** (`proposition_3_converse`). Faithful. A witnessed certified split window gives a
     word of rank one.

176. **Proposition 3, correctness** (`proposition_3_reduction`). Faithful. For a partial automaton on `Fin n` with
     letters `Fin k` and the paper's numbering, a witnessed certified split window exists exactly when a word of rank
     one does. PSPACE-completeness, the membership machine and the cited theorem are out of scope, as declared.

177. **Theorem 14** (`theorem_14`). Faithful. Over `n` states, a certified split window of at most `(n + 1) 7^n + 4^n +
     1` bytes exists when one does, and a witnessed one within the same bound when one exists. The `2^Θ(n)` sentence is
     out of scope, as declared.

178. **Theorem 14, as a statement about a shortest window** (`theorem_14_shortest`). Faithful. A certified split window
     no certified split window is shorter than has at most that many bytes, and so has a witnessed one no witnessed one
     is shorter than: the theorem's wording.

179. **Theorem 14, the opening remark of the proof** (`theorem_14_live`). Faithful. With `q₀` live, removing the states
     that are not live (`liveAut`) changes no scan; with `q₀` not live, only the empty input is completely tokenizable
     and every one-byte window is certified; and the bound holds with `n` the number of live states, which covers both
     cases of the remark.

180. **Theorem 14, the maps of a gap from those of the next** (`theorem_14_recursion`). Faithful. `stepMap` is the
     three-case recursion of the proof; `occT`, `grdT`, `amap` and `refT` step with the answers `O`, `R`, `R` and `D` of
     the gap after; the end maps are `H(q) ∨ x`, `G(q) ∨ x` and `x` with false answers; at the origin `B` is `F` and `D`
     is `A(q₀, false)`; and at every other gap the answer is the value of the map at `(q₀, false)`.

181. **Theorem 14, the maps in closed form** (`theorem_14_closed_forms`). Faithful. With `p = δ(q, S)` and `e` the last
     accepting gap of the run from `q`, `F = H(p) ∨ Ō`, `G = G(p) ∨ R̄` and `A = R̄`, and to the left of the origin `B =
     H(p) ∨ D̄`, where `D̄` is the answer to refutation at `e` up to the origin and to occurrence past it, and the
     fallback `x` stands when there is no `e`, with `H` and `G` false of `⊥`: the four formulas that define the maps in
     the proof.

182. **Theorem 14, the last accepting gap** (`theorem_14_last_gap`). Faithful. `lastAcc q S = some m` exactly when `m`
     is a gap of `S` after its start at which the run from `q` accepts and after which it accepts at no gap.

183. **Theorem 14, the answers and the inputs they stand for** (`theorem_14_answers`). Faithful. For non-empty rests,
     `O` holds exactly when some completely tokenizable input begins with the rest, `R` exactly when one does whose
     completion is silent for `b`, and `D` exactly when some completely tokenizable `P S v` has its token covering the
     last byte of `S` not beginning at `|P|`: the occurrence, guarded refutation and refutation questions of a token
     beginning at the gap. The proof reads these answers off the machine of Theorem 13, which is out of scope, as
     declared; the Lean proves them directly.

184. **Theorem 14, the semantic characterization** (`theorem_14_semantic`). Faithful. A non-empty window occurs exactly
     when `O₀` holds or `F₀(q, false)` does for a state `q` entered by a non-empty word, and `(W, o)` is certified
     exactly when `o < |W|` and neither `R₀` nor such a `B₀(q, false)` holds. The paper's windows are non-empty; the
     empty window is the corner `NOTES.md` records.

185. **Theorem 14, the pumping lemma between the origin and the end** (`theorem_14_pumping_right`). Faithful. For `o < c
     < c' < k` with the same maps `F`, `G` and `A` of every state and the same state of the run from the origin, `W`
     without `w_c ⋯ w_{c'-1}` occurs, is certified at `o` and is witnessed at `o` exactly when `W` is.

186. **Theorem 14, the pumping lemma to the left of the origin** (`theorem_14_pumping_left`). Faithful. For `c < c' < o`
     with the same maps `F` and `B` of every state, the same holds with the origin at `o - (c' - c)`, the byte where `W`
     has it, the subtraction being exact since `c' < o`.

187. **Theorem 14, the count of the labels** (`theorem_14_count`). Faithful. `G(p)` implies `H(p)`, `R` implies `O` and
     `D` implies `O`; the triple of maps of a state lies among the seven and its pair among the four; and over `n`
     states more than `(n + 1) 7^n` gaps strictly between the origin and the end, or more than `4^n` to the left of it,
     hold two equal labels. With the pumping lemmas this is the proof's `k + 1 ≤ (n + 1) 7^n + 4^n + 2`.

188. **Theorem 15, the characterization of the membership proof** (`theorem_15_characterization`). Faithful. For every
     choice of the lists, `(W, o)` is certified exactly when `o < |W|` and in every completely tokenizable `u W v` with
     `u ∈ 𝒰` and `v ∈ 𝒱` the token containing the last byte of the occurrence at `|u|` begins at gap `o`: the membership
     sentence of Appendix A.

189. **Theorem 15, the token automaton of Appendix A over the six symbols** (`theorem_15_symbol_automaton`). Faithful.
     Every transition of the appendix's automaton, the absent ones included, as unfolded above, with `c_1, …, c_m`
     numbered from 0, and the accepting states `h_0`, `c_1`, `T` and `Z`.

190. **Theorem 15, the states of the token automaton** (`theorem_15_symbol_automaton_states`). More general and implies
     the paper's. `|Q| + 2m + 5` states, a root that does not accept and that nothing enters, and every state live for
     `m ≥ 1` and `B` strongly connected with some state other than `f`, which the appendix's "at least two states"
     implies.

191. **Theorem 15, the words that occur** (`theorem_15_bad_words`). Faithful. For `m ≥ 1`, a word occurs in a completely
     tokenizable input exactly when it has no bad factor `H t^m j w E` with `δ_B(S, w) = {f}`, and for a word `x`
     without one the input `H E x` is completely tokenizable.

192. **Theorem 15, the shortest word that does not occur** (`theorem_15_shortest_bad`). Faithful. For `m ≥ 1`, every
     word occurs when no word sends `S` to `{f}`; otherwise, for a shortest `z` that does, `X = H t^m j z E` has `L =
     m + |z| + 3` symbols and does not occur, and every word of fewer than `L` symbols occurs.

193. **Theorem 15, three bits for a symbol** (`theorem_15_code`). Faithful. The blocks of the six symbols, `E` being any
     of `111`, `001` and `100`; every block of three bits decodes to exactly one symbol and nothing else decodes;
     `decode` reads block by block; and the automaton over two symbols is the `codedTrie` of the six-symbol one under
     this code.

194. **Theorem 15, the token set over two symbols** (`theorem_15_token_set`). More general and implies the paper's. One
     kind; the root not accepting, not entered and not re-entrant; finitely many states, `N ≤ 7 (|Q| + 2m + 5)`, and
     exactly `7 |Q| + 12m + 24` for `m ≥ 1`, a count the paper does not give; and every state live under the hypotheses
     of item 190.

195. **Theorem 15, the scans of the token set over two symbols** (`theorem_15_coded_scans`). Faithful. The accepted
     words are the words of whole blocks that decode to accepted words, the completely tokenizable inputs those of whole
     blocks that decode to completely tokenizable inputs, every boundary of every input is divisible by three, and the
     boundaries of a word of whole blocks are the `3 j` for the boundaries `j` of its decoding.

196. **Theorem 15, the lower bound** (`theorem_15_lower_bound`). Faithful. For `m ≥ 1`, a certified split window,
     witnessed or not, gives a word that sends `S` to `{f}`, and has at least `3 L - 3` bits for `L = m + d + 3` with
     `d` the least length of such a word; `L ≥ 4`, so the subtraction is exact.

197. **Theorem 15, the witnessed window** (`theorem_15_window`). More general and implies the paper's. For `m ≥ 1` and
     any word `z` that sends `S` to `{f}`, where the paper takes a shortest one, the coding `K` of `H t^m j z E` with
     `E` as `111` has `3 L` bits, `Y = 1 K 1 K 1 000` has `6 L + 6`, and `(Y, 6 L + 3)`, the origin at the first of the
     last three bits, is witnessed.

198. **Theorem 15, correctness of the hardness construction** (`theorem_15_reduction`). Faithful. For `m ≥ 1` a
     certified split window exists exactly when a witnessed one does, and exactly when a word sends `S` to `{f}`; and
     with `B` strongly connected, a word sends `S` to one state exactly when one sends it to `{f}`, and so exactly when
     a certified split window exists: the hardness paragraph, with Vorel's theorem and the classes out of scope, as
     declared.

199. **Theorem 15, an instance** (`theorem_15_instances`). An instance: the paper has no example here. With `B` the two
     states that both letters exchange, `S = {0}` and `f = 0`, `d = 0` and `L = 4`: `H t j E` does not occur and `H t j`
     does, the coded token set has 50 states, all live, every certified split window has at least 9 bits, and the window
     `Y` of 30 bits is witnessed at 27. With `S` both states no word sends `S` to `{f}`, every word occurs and there is
     no certified split window.

200. **Lemma 8, monotone extension** (`lemma_8_monotone_extension`). Faithful. A forced or crossed gap of `W` stays
     forced or crossed at the shifted gap of `P W Z`: the first of the two facts before Lemma 8.

201. **Lemma 8** (`lemma_8`). More general and implies the paper's, in two ways: `L` is any upper bound on token length,
     the maximum among them, and the hypothesis that `W` occurs is dropped (without it every verdict is vacuous). For
     every `c` on the chain, `c` is forced, and the next chain offset `c + n`, defined when `c + L ≤ |W|`, is on the
     chain with every gap strictly between `c` and `c + n` crossed.

202. **Lemma 8, the chain of offsets** (`lemma_8_offsets`). Faithful: the chain begins at `g`, steps as defined, and
     `τ_i` exists at a forced `c` with `c + L ≤ |W|` when `W` occurs. The extra hypothesis `c < |W|` follows from `c + L
     ≤ |W|` as soon as `X` has a word, `L ≥ 1`; with `X` empty only the empty input is completely tokenizable and no
     non-empty window occurs, so it hides nothing.

203. **Corollary 8** (`corollary_8`). More general and implies the paper's, since `L` is any upper bound on token
     length. For complete `x = u W_a v` with `W_a` forced at `g_a ≤ |W_a|`, a boundary `b` with `|u| + g_a < b` and `b +
     L ≤ |x|`, the window `x[|u| .. e)` with `e = max(b + L, |u| + |W_a|)` is forced at gap `b - |u|`, and its width is
     at most `(b - a) + |W_a| + L`. The window lies inside `x` because both arguments of the maximum are at most `|x|`.

204. **Section 11, reach, the definitions** (`section_11_reach_definitions`). Faithful. The anchors at width `H`, with
     the forcing written out and the gap ranging over `0, …, |W|`; the all-width anchors; the spacings of a set in an
     input of length `n`, the marks being `0`, `n` and its members; `R_H` and `R_∞` as the suprema of the spacings,
     attained for a non-empty input; the floor as the longest token; and the first anchor, `|x|` when there is none. For
     a non-empty input this is the paragraph's "the length of the longest interval of `x` between consecutive anchors,
     with `0` and `|x|` counting as anchors".

205. **Section 11, reach, the inequalities** (`section_11_reach_inequalities`). More general and implies the paper's.
     For every completely tokenizable `x`, the empty one included where the paper fixes a non-empty `x`, `R_∞(x) ≤
     R_H(x)` and `F(x) ≤ R_∞(x)`, `R_H` does not grow with `H`, and every all-width anchor is a boundary: the two
     inequalities and their two reasons.

206. **Section 11, reach, the example over `{a}`** (`section_11_reach_unary`). Faithful. The input `aa` has reach 1 at
     every width from 1 on and at all widths, position 1 is an anchor at width 1, and each of the positions 0 and 1
     begins an occurrence of `a`, whose gap 0 is forced: the paper's "no unanchored position", read as the paper reads
     it for the anchor-free span, where position 0 carries an anchor when a certificate covers it.

207. **Section 11, reach, the example over `{a, aa, bbb}`** (`section_11_reach_example`). Faithful. The input
     `aaaaabbba` is completely tokenizable with the boundaries 0, 2, 4, 5, 8 and 9, its all-width anchors are 5 and 8
     alone, both already anchors at every width from 2, `R_∞ = 5`, `F = 3`, the first anchor is 5 and every token has at
     most 3 bytes, so the bound `max(a₁, F + L - 1) = 5` is attained.

208. **Section 11, reach, the bound** (`section_11_reach_bound`). More general and implies the paper's, since `L` is any
     upper bound on token length. For every completely tokenizable `x`, a boundary `b` past an all-width anchor with
     `b + L ≤ |x|` and `b < |x|` is an all-width anchor, and `R_∞(x) ≤ max(a₁, F(x) + L - 1)` with `a₁` the least
     anchor, attained when one exists, and `|x|` when none does. The extra `b < |x|` follows from `b + L ≤ |x|` when `X`
     has a word, and with `X` empty only the empty input is completely tokenizable, so it hides nothing.

209. **Section 11, reach, no uniform radius** (`section_11_reach_no_uniform_radius`). More general and implies the
     paper's. For every token set with the comma and the digit `1` as one-byte tokens, no longer token beginning with a
     comma or with `1,`, and the quoted `v_H` a token for every `H`: `v_H` is completely tokenizable with every gap a
     boundary, the quoted input is completely tokenizable with every gap of `v_H` crossed, and every gap `g ≤ H` of
     `v_H` is open. These are the properties of the JSON row that part (b) uses; that row's token set is out of scope,
     as declared.

210. **Section 11, reach, no uniform radius, an instance** (`section_11_reach_no_uniform_radius_instance`). An instance:
     the paper has no example here, its rows being those of the evaluated lexers. The token set of a comma, the digit
     `1` and the string literals of non-quote bytes satisfies the hypotheses of item 209, and every gap of every prefix
     of `,1,1,1…` is open over it.

211. **Table 4, the negative row** (`table_4_negative_row`). Faithful. Over `a⁺` the model certifies no window, `a*`
     read through its positive-width equivalent has the same words and no model certificate either, and over both no
     pair is witnessed, so that a certified split window occurs in no completely tokenizable input: the row and its
     reason, "absent- byte windows certify only vacuously under Definition 1". The search exhausting its quotient is a
     procedure, out of scope as the library's searches are.

212. **Section 13, reset words** (`section_13_reset_words`). Faithful. Over `{a, b}` the window `ab` is model-certified
     at 1 and occurs, while `δ(q, ab)` is undefined at every state; over `b*a` a live `b`-transition exists and every
     one ends in `q₀`, `q₀` is re-entrant, `b` lies inside the token `bba` of the completely tokenizable `bba`, and `b`
     is certified neither by the model nor under Definition 1.

## What COVERAGE.md declares

The table lists the 212 items with their declarations and line numbers as they stand, in the order of `Manuscript.lean`,
which is the order of the list above. The second half is accurate in what it says is formalized and what is not. No
complexity class, running time or space bound is claimed anywhere in `COVERAGE.md`, `README.md` or a docstring: in the
docstrings of `Manuscript.lean` the words PSPACE, NL, EXPSPACE, polynomial, logarithmic, time and space occur only in
the label "PSPACE-completeness" of the three Theorem 5 items, the paper's title, and the docstrings under it say "the
token set of the reduction", "the state count" and "correctness of the reduction". The rows agree with the items they
summarize. The rows of Theorems 2 and 3 are items 21 and 22, which prove the congruences and the counts of the keys and
no search; the Corollary 1 row is items 24 and 25; the Theorem 5 row is items 27 to 32; the Theorem 6 row is items 33 to
35 and 38 and 39, the shared-table family being stated for every automaton and live under strong connectivity; the Table
2 row is items 36 and 37, which state each row's numbers with the minimum as a least length, and the density, and leave
the nodes column and the caption's minimal automaton aside; the Theorem 9 rows are items 57 and 59 to 66; the Lemma 6
and Theorem 10 row is items 67 to 77; the Theorem 11 row is items 79 to 93; the Theorem 12 and Corollary 7 row is items
107 to 125, the remapping of the instances whose sources accept every word being the one step of the argument that item
115 does not carry; the Lemma 7 and Theorem 13 row is items 126 to 167; the Proposition 3 row is items 168 to 176; the
row of Theorems 14 and 15 and Appendix A is items 177 to 199; and the two Section 11 rows are items 102 to 106 and 204
to 210. The two statements about automata that the closing paragraph names as not formalized, the coding of a larger
source alphabet over two letters in Section 6.3 and the minimal automaton of Table 2's caption, are carried by no item,
and the inequalities `N ≤ 3 |Q| + 6`, `N ≤ 2 |Q| + 4` and `N ≤ 7 (3 |Q| + 5)`, which need distinct states `s_i` and
serve only the asymptotic forms, are left with them.

## The claims of NOTES.md

Each claim of `NOTES.md` is borne out by the Lean, with the four exceptions named at the end of this section, and each
theorem it names exists and says what the note says. The implicit hypotheses: Corollary 5 is stated for non-empty
windows (`corollary_5`), and the two automata of the first note differ on `C₀`; Proposition 2 needs `g ≤ |W|` and not
the width bounds (`proposition_2`). The hypotheses that are not needed: Lemma 1, Theorem 7 with Corollary 3, and Theorem
8 hold without the hypotheses named (`lemma_1`, `theorem_7`, `corollary_3`, `theorem_8`, `theorem_8_bounds`); the left
bound `n - 1` for a start state that is not re-entrant is `exists_realizedBy_of_mem_cloud_of_not_reEntrant`, the bound
`n` serving only the return to a re-entrant `q₀`; the congruences hold for all clouds with single occupancy stepped at
fresh offsets (`lemma_3_fresh`, and `key₃_cloudStep_congr`, whose hypothesis `Aligned` is exactly single occupancy with
fresh offsets), the rename being read from the occupied states, which both keys determine (`occ_eq`, `key₃_eq_iff`);
keeping the reachable source states serves liveness alone and `m ≥ 1` is used nowhere (`lemma_4`, `lemma_5`,
`corollary_2` and `theorem_5_reduction` take arbitrary sources, and `tok_block` holds for every `w`), the proof of Lemma
5 (`window_to_common_word`) putting each pair seeded behind a header in the cloud and letting it die on the final `#`,
with no use of the distinctness of their origins; Proposition 1 (2) holds as the note says (`proposition_1_part_2`); the
obstruction uses `u ∈ X` only for the factorization (`not_isScan_of_overlap` leaves that hypothesis unused); and the
stop conditions of Theorem 4 matter only for the state count (`ChosenRun.of_U`, `ChosenRun.of_V`), with
`ChosenRun.eq_chosenTrack` the stronger unambiguity. The degenerate corners: `proposition_3_token_set` asks for a state,
and `proposition_3_reduction` holds with none; `phi_spelled_iff` and `theorem_11_phi_factors` speak of the non-empty
words of `X*`. The different route to soundness is that of `factorHist_subset_cloud`, `representation` and `mem_cloud`.
The small observations about `{0, 00, 01}`, the profile example's `0011x` and `001x`, the count `K` at `n = 0`, the
mathlib lemma `Chebyshev.two_pow_le_mul_lcmUpto`, `Missed.two_le`, `proposition_2_remarks`, `remark_1`,
`corollary_5_example` and `theorem_9_comment_obstruction` are correct.

The notes of the second half hold as follows. The reductions need no `m ≥ 1`: the Theorem 12 items take every `m`,
`exists_crossing_iff` asks only `j ≤ m`, so the remark on the crossing of gap `j` holds at `j = 0`, where both sides are
false, and the shared tables ask `m ≥ 1` only for liveness (`theorem_6_shared_table`, `corollary_7_shared_table`).
Corollary 7's cycle family has the count of the live states for `m ≥ 2` (`live_cycle_iff`, `ncard_live_cycle`). The scan
depends on the accepted words alone (`corollary_7_scan_congruence`), and both shared-table families are obtained from it
and from Corollary 5 (`modelCertifies_shared` through `modelCertifies_congr`, `tok_shared` through `tok_lengths_congr`,
and the boundaries of `GapFamilies` through `complete_congr` and `boundary_congr`). Lemma 7 holds for every choice, for
the empty window and, in its third claim, for every origin (`lemma_7`); the bounds `n` and `n²` hold with `n` the number
of states that a transition enters (`IsShortestEntry.length_le`, `IsShortestExit.length_le` and
`ShortContexts.length_le_of_mem_Vbot`, stated for any finite set of states holding every target of a transition); the
size `n² + 1` of `𝒱` rests on `not_exit_self`; and the proof of `ShortContexts.refutation` uses the words `v_{p,b}` for
`b = ⊥` and for `b = δ(q₀, W[o ..))` only. For Theorem 13's reductions, a path is `Relation.ReflTransGen E`
(`theorem_13_hardness_tokens`), so for `s = t` the word `y` is empty and `001` is a token; the automaton over seven
symbols is live for every graph (`theorem_13_live_token_set`); and the byte `2` begins a codeword wherever it occurs in
a coding, completely tokenizable or not (`encode_before_marker`, from which `aligned3` follows). For the windows of two
bytes, no item from `theorem_13_short_windows_one_gap` to `theorem_13_cycle_family_two_symbols` assumes that every state
is live; the two symbols enter only through the "only if" of the criterion for `x ≠ y` with gap 0 forced
(`theorem_13_short_windows_two_symbols`, and through it `theorem_13_short_windows_two_symbols_certified` and the forced
case of `theorem_13_short_windows_bound_origin_zero`), where `TwoBytes.three_symbols` shows them necessary; and the case
`x = y` and the other bounds hold over every alphabet. The word `v_{P_0, C_0}` is the only word of its kind
(`Quadratic.exit_iff`, in `theorem_13_quadratic_exit_word`), directly after the occurrence
(`theorem_13_quadratic_lower_bound`). Proposition 3's equivalence holds for every injective numbering
(`exists_witnessed_iff`, of which `existence_iff` is the paper's numbering), and the count is
`proposition_3_state_count`. Theorem 14's pumping and characterization carry no finiteness and fix no alphabet
(`theorem_14_semantic`, `theorem_14_pumping_right`, `theorem_14_pumping_left`), the first half of the characterization
asks for a non-empty window, and the bound in the live states is `theorem_14_live`. Appendix A takes `s` an arbitrary
map, asks strong connectivity and a state other than `f` only for liveness, and asks `m ≥ 1` for the words that occur,
the lower bound and the window (`theorem_15_symbol_automaton_states`, `theorem_15_token_set`, `theorem_15_bad_words`,
`theorem_15_lower_bound`, `theorem_15_window`), with the exact count, the window for every sending word and the
divisibility by three in every input (`theorem_15_token_set`, `theorem_15_window`, `theorem_15_coded_scans`). The
armed-run automaton's rule is fixed in `lemma_6_automaton` and its three properties are `lemma_6_state_count`, which
holds the shape and the count of the states, and `lemma_6_recognizes`; nothing is assumed about `q₀`, and the general
form is `MarkedGraph.spelled_iff`. The bounds of Theorem 10 and of Theorem 12's membership proof are in the live states
(`theorem_10`, `theorem_12_membership`), and a crossing has the bound `3 (k + 1)(n + 1) 2^n`
(`theorem_12_membership_lengths`) and the smaller `k + 2n` (`theorem_13_length_bounds`). The observer's state set has
exactly `2^(N + f) + 4^(N + f)` elements (`theorem_11_observer_states`), and the shortening that gives the length bound
cuts before and after the mark separately and never cuts the marked byte (`exists_short_observe`). Theorem 9's returned
words are bounded part by part (`theorem_9_returned_words_parts`). The restarting variant's rule is
`section_3_restarting_variant_rules`, and `section_3_restarting_variant` reproduces the paragraph. The bound on reach
holds for every completely tokenizable input (`section_11_reach_bound`), the example attains it
(`section_11_reach_example`), and the hypotheses of the family with no uniform radius are those of
`section_11_reach_no_uniform_radius`.

Four remarks of the second half are not statements of the development, so the Lean does not bear them out, although each
is a short argument: that at `m = 1` the copy of the first source and the second level state of Corollary 7's cycle
family are both dead (the Lean counts the live states for `m ≥ 2` only); that over a token set with no word the empty
window occurs while both answers of Theorem 14's characterization are false (the Lean states that half for non-empty
windows); that `f` can be below `n + 1`, a start state that is not re-entrant not being reached in `Φ` (the Lean proves
`f ≤ n + 1`); and that the restarting variant refuses the window `bx`, which the model certifies at origin 0. The
opening of `NOTES.md` counts two sentences of the running text that fail in a degenerate corner, those of its own
section, and one sentence of a proof, described in the note on Theorem 14, which fails for the empty window; the paper's
windows, of `k ≥ 1` bytes, exclude it.
