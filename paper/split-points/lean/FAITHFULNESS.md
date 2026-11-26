# Faithfulness of the Lean statements to the paper

A check that each of the 106 statements in `SplitPoints/Manuscript.lean` says what arXiv:2608.03473v5 says. The paper's
statements and numbering are those of `paper/split-points/split-points.tex` at the munch tag `paper/arxiv-v5`, whose
numbering of Definitions 1 to 5, Lemmas 1 to 8, Theorems 1 to 7, Corollaries 1 and 2 and Propositions 1 to 6 agrees
with the labels in the Lean. The definitions the statements depend on are unfolded below, and every construction was
compared with the paper's text transition by transition. `sh scripts/verify.sh` passes (106 manuscript theorems, only
`propext`, `Classical.choice` and `Quot.sound`).

Every item is faithful to the passage it is labeled with, or more general in a way that implies it. Where a numbered
result of the paper claims more than its items state, the difference is a complexity class, a cost, a procedure or a
count that `COVERAGE.md` lists as out of scope, and the entry below says so. Fourteen items evaluate a definition on a
small case; they are marked as instances, have no passage of their own in the paper, and are there to show that the
definitions are not vacuous. Items 1 to 26 are those of Sections 3 and 4, in the order of the paper; items 27 to 106
follow in the order of `SplitPoints/Manuscript.lean`.

## The definitions, unfolded

**Automaton.** `Automaton α σ τ` has a partial `step : σ → α → Option σ`, an initial state and a partial `accept : σ →
Option τ`, which is the paper's `(Q, Σ, δ, q₀, τ)`. `run` is `δ*`, defined exactly when every transition on the way is.
The alphabet, state set and token set are arbitrary types, so every theorem specializes to finite `Q` and `T` and to `Σ
= {0, …, 255}`; this generality is the same for every item and is not repeated below.

**Match and longest match.** `MatchFrom q w n t` is `0 < n`, `n ≤ |w|` and `δ*(q, w[0, n))` accepting as `t`, and
`LongestMatch w n t` is a match from `q₀` that no other match exceeds. The positivity condition is the paper's rule that
an accepting position is eligible only after one symbol has been consumed, so an accepting `q₀` never emits the empty
word, and `n ≤ |w|` is the end of input. Since `δ*` defined on a prefix is defined on every shorter prefix, the greatest
accepting length is the last accepting position the loop records while transitions are defined, and `scan_spec` proves
that the executable inner loop `scan` computes exactly this, recording positions `n + 1 ≥ 1` only.

**Scanner and fuel.** `tok w = tokFuel |w| w`. The fuel cannot truncate a run on any input: `tok_cases` is proved for
every `w` with no hypothesis, and says that `tok w` is `[]` when no match exists and is `(t, n) :: tok (w.drop n)` for
the longest match otherwise. `tokFuel_eq_tok` shows that any fuel at least `|w|` gives the same result, and
`tokenizes_iff` shows that `tok` agrees on every input with the fuel-free inductive relation `Tokenizes`. Since every
emitted length is positive, `|w|` steps always suffice.

**con, boundaries, completeness.** `con w` is the sum of the lengths in `tok w`. A boundary is `offs w k`, the sum of
the first `k` lengths, for some `k`; `k = 0` gives `0` and any `k` past the end gives `con w`, so the set is the paper's
"0 or a cumulative sum of the emitted lengths". `Complete w` is `con w = |w|`. `tok_drop` shows that the scan restarts
in `q₀` at each such sum, so `con w` is also the final committed offset.

**Q⁺, δ⁺ and runs in A⁺.** `Live q` is reachability (`δ*(q₀, u) = q` for some `u`) and co-accessibility (`δ*(q, v)`
accepting for some `v`, the empty `v` included), as in the paper. `LiveDefined q b` is `δ(q, b)` defined with target in
`Q⁺`, the paper's `δ⁺(q, b)` defined. `LiveRun q u q'` requires every transition along `u` to be defined with its target
in `Q⁺`, which is `(δ⁺)*(q, u) = q'`. From `q₀` with `u` nonempty and final state `q₀`, it forces `q₀ ∈ Q⁺`, so it
coincides with the paper's run in `A⁺` even when the standing assumption is dropped.

**Definitions 1 and 2.** `ReEntrant` is `∃ u ≠ [], LiveRun q₀ u q₀`, the paper's `u ∈ Σ⁺`. `Certified b` is the
conjunction of "every live `q` with `δ⁺(q, b)` defined is `q₀`" and "`δ⁺(q₀, b)` defined implies not re-entrant", word
for word.

**Offsets and slices.** "Offset `i` of `w` holds `b`" is `w[i]? = some b`, zero-based as in the paper's `w_s ⋯ w_{i-1}`.
`slices w cs` maps consecutive offsets `a, b` to `(w.drop a).take (b - a)`, which is `w_{[a, b)}`. `IsPartition` is
strictly increasing, first element `0`, last element `|w|`, and the interior offsets are `cs.tail.dropLast`, which is
`c₁, …, c_{m-1}` and empty when `m ≤ 1`.

**The standing assumption.** No item but Theorem 2 carries `q₀ ∈ Q⁺`, and Theorem 2 does not use it. Every item
therefore holds for every automaton and implies its paper version under the assumption.

**`π_I`, `T(q)` and Definitions 3 to 5.** `kept I ts` filters out the pairs whose token satisfies `I`, which is `π_I`.
`Tokens q t` is a run from `q`, every transition of which leads into `Q⁺`, to a state accepting `t`; the empty run
gives `τ(q) ∈ T(q)`. `CertifiedMod I b` asks of every live `q` with `δ⁺(q, b)` defined that `q = q₀` with `q₀` not
re-entrant, or that `τ(q)` is defined, some live `p` is both `δ(q₀, b)` and `δ(q, b)`, and `T(q) ⊆ I`. `CertifiedCo`
replaces the second alternative by: `τ(q) ∈ I`; live `p₀ = δ(q₀, b)` and `p = δ(q, b)` with `p₀ ≡_I p`; and `T(p) ⊆
I`. `SafeMod I b` quantifies over every completely tokenizable `w` and every `c` with `0 < c < |w|` and `w[c]? = some
b`, and asks that `w.take c` and `w.drop c` are completely tokenizable and that the `kept` images concatenate. None
of these is satisfied vacuously: each is proved to hold and to fail on token sets of the paper.

**Observations and `≡_I`.** `obs I q` is reject when `τ(q)` is undefined, discard when `τ(q) ∈ I` and `keep (τ(q))`
otherwise. `ObsAfter I p z o` says that the run from `p` on `z` in `A⁺` ends in a state observing `o`, or that no
such run exists and `o` is reject, which is the observation at the sink of the completed automaton; since the
automaton is deterministic this is a function of `p` and `z`. `EquivMod I p r` is equality of these observations for
every `z`, the empty `z` included, with discard distinct from reject.

**The sweeps.** Over finite `Q` and `Σ`, `reachMarks` and `coMarks` are the closures from `q₀` forward and from the
accepting states backward, `liveMarks` their intersection, `keptMarks I` the backward closure from the accepting
states whose token is outside `I`, and `pairs I` the automaton of pairs of states of `A⁺` completed with a sink, in
which a pair accepts when its two observations differ. `Certifies`, `Reports`, `CertifiesMod` and `CertifiesCo` are
the definitions read over the marks, each with a decision procedure by instance.

**The automata of Section 5.2.** A state of `S` is a set of states with `some q` or `none` for fresh. `SStep (O, q) a
s'` holds when no image under `δ⁺` of a member of `O` accepts, `q' = δ(p, a)` is live for `p = q₀` at fresh and `p =
q` otherwise, and `s'` is `(O', some q')` or, when `q'` accepts, `(O' ∪ {q'}, fresh)`: the transitions of Lemma 4.
`FStep` adds the failure states, entered from a fresh state when `δ⁺(q₀, a)` is undefined or does not accept, and
continued while the followed state, or the sink, does not accept, under the same proviso on the obligations. The
output automaton guesses keep or discard at a fresh state, emits `z` per symbol of a token guessed kept, and at a
move to fresh requires the guess to agree with `τ(q') ∉ I` and emits `K_t`. `marked u v` is `u # v` over the alphabet
with a mark, and `P_L`, `P_R`, `P_O` are one product with the phases of that format: `S` or `S_out` across the mark,
beside `F` on `u` tested for failure at the mark, `F` started at the mark, or a second `S_out` that must be fresh at
the mark and restarts there. A run is a path with the states, or the labels, it passes.

**The graph of Lemma 8.** `OutGraph` has edges with source, target and two words, an initial vertex and final
vertices. `Retained q` is a path from the initial vertex to `q` and one from `q` to a final vertex; `Accepting es` is
a path from the initial vertex to a final one; `hw` and `gw` concatenate the words; `delay es` is `(hw es)⁻¹ * gw es`
in the free group, where positive words are compared by `toFG`, which is injective.

**The reduction of Theorem 6.** `Reduction.DFA` is a complete automaton over the booleans. `Reduction.step` lists the
transitions of the proof: from `q₀`, `0`, `1` and `#` to `f_D`, `$` to `f_K`, `[` to `g`, `x` to `h₁`; `#` from `g`
to `g₀`; `x` along both chains; `g_m` looping on `0` and `1` and moving to `f` on `$`; `h_i` and the copies of `Q_i`
following `δ_i` and moving to `f` on `$` exactly from non-final states. `g`, `h₁`, `f_D` and `f` accept `D` and `f_K`
accepts `K`. With a single kind there is no `f_K`. The coded automaton reads `000`, `001`, `010`, `011` along shared
prefixes for `0`, `1`, `x`, `[`, reads `1` for `$`, keeps `#`, and accepts `D` after `0` from `q₀`.

**The families of Propositions 5 and 6.** `Exponential.chain k` has `q₀`, `s₁, …, s_k`, `h` with the transitions of
the proof and `q₀`, `s₁` accepting; `Exponential.completeDFA k` and `failedDFA k` are the automaton `M` on the
histories, `held` and `pending`. `Five.wheel k` has `g` and `p₀, …, p_{N-1}` with `N = k + 2`, the symbols `r`, `c`,
`d`, `m`, `!` acting as in the proof, `p₀` initial and `g` accepting. The automata the lower bounds quantify over
are those of mathlib's `NFA` with a finite state type, and `N.accepts = {w | Complete w}` is "accepts the completely
tokenizable words".

**The scanner `B`.** `viable y` is that the run from `q₀` on `y` is defined. `drain` emits and removes the longest
accepted prefix while the remainder is not viable, failing when there is none; `flush` does the same until the
buffer is empty; `runB` appends a symbol while the buffer stays viable and otherwise drains. `trie V` has the words
as states, appends a symbol while the result is a prefix of a listed word, and accepts with the kind of the first
entry listing the word.

## Per item

1. **Section 3, the scanner** (`section_3_scanner`). Faithful. It is `tok_cases`: halt at once when no positive-length
   accepting prefix exists, otherwise emit the longest match and restart in `q₀` on the rest. With the definitions above
   this is the paper's loop, positive lengths and end of input included. The library's entry points are modeled by this
   one function; the chunk scans of the parallel entry point are independent calls of `tok`, so one failed chunk stops
   no other.

2. **Section 3, positive lengths** (`section_3_positive_lengths`). Faithful.

3. **Section 3, committed offset** (`section_3_committed_offset`). Faithful. The paper defines `con(w)` as the final
   committed offset and says it equals the sum of the lengths; the Lean takes the sum as the definition, and the scan
   restarting at each partial sum (`tok_drop`) makes it the committed offset. The bound `con(w) ≤ |w|` is an addition
   the paper uses implicitly.

4. **Section 3, boundaries** (`section_3_boundaries`). Faithful: `con(w)` is a boundary, and `|w|` is one exactly when
   `w` is completely tokenizable.

5. **Section 4, match paths are live** (`section_4_match_path_live`). Faithful and more general. The paper speaks of the
   match path of an emitted token; the Lean proves that for every accepting run from `q₀` cut at any symbol, the states
   before and after that symbol are in `Q⁺`. An emitted token is a match, hence such a run, and taking every cut covers
   every transition and state of its path, `q₀` and the accepting state included.

6. **Section 4, live reachability** (`section_4_live_reachability`). Faithful.

7. **Definition 1** (`definition_1`). Faithful, by `Iff.rfl` to the unfolded `LiveRun` form above.

8. **Definition 1, the implemented test** (`definition_1_incoming`). Faithful. The right side is a live `q` with `δ(q,
   a) = q₀` and `q₀ ∈ Q⁺`, which is an incoming `δ⁺` transition from a state of `Q⁺`.

9. **Definition 2** (`definition_2`). Faithful, by `Iff.rfl`.

10. **Lemma 1** (`lemma_1`). Faithful: certified `b`, complete `w`, and every `i` with `w[i]? = some b` is a boundary.

11. **Lemma 2** (`lemma_2`). Faithful. The conclusion gives a count `k ≤ |tok(w)|` with `offs w k = s`, equal first `k`
    tokens in both scans, those tokens ending at `s` in `v` as well, and `tok(v)` continuing as `tok` of `v` from `s`, a
    fresh scan from `q₀`. Because lengths are positive and the `k` tokens end at `s` in both scans, these are exactly
    the tokens on `[0, s)` in each, so "emit the same tokens on `[0, s)`" and "reaches `s` in state `q₀`" are both said.
    The completeness hypothesis is present and unused.

12. **Lemma 2, without completeness** (`lemma_2_general`). Faithful and more general. It drops completeness of `w` and
    keeps the conclusion, so it implies Lemma 2 as written.

13. **Theorem 1** (`theorem_1`). Faithful. The hypotheses are completeness of `w`, the partition `0 = c₀ < ⋯ < c_m =
    |w|` and a certified symbol at each interior offset; the conclusion is `tok(w)` equal to the concatenation of `tok`
    over the slices. The case `m = 0` (the single offset `0`, forcing `w` empty) gives the empty sequence on both sides,
    as in the paper.

14. **Lemma 3** (`lemma_3`). Faithful: any `w`, certified `b`, `i < con(w)` with `w_i = b`, and `i` is a boundary.

15. **Corollary 1** (`corollary_1`). Faithful. The hypotheses are `con(w) < |w|` and the partition and certificates of
    Theorem 1. The chunks split as `pre ++ z :: post`. Since the slices concatenate to `w`, `|pre|` (the total length of
    `pre`) is the offset `c_j` at which `z` begins, so `|pre| ≤ con(w) < |pre| + |z|` makes `z` the chunk containing
    `con(w)`, its first symbol when `con(w) = c_j`. Every chunk of `pre` is complete, and `tok(w) = tok(pre₁) ⋯ tok(z)`
    with each `tok(preᵢ)` summing to its chunk's length, so each chunk before `c_j` contributes exactly the serial
    tokens on its range. `|pre| + con(z) = con(w)` says that `z` halts at the serial failure offset, and with the bound
    above it gives `con(z) < |z|`. Finally `tok(w)` is a prefix of the concatenation of all chunk streams. The
    intermediate sentence that every interior boundary below `con(w)` is a serial boundary is Lemma 3. Two sentences
    have no counterpart and need none: "chunks after the failure may emit tokens the serial scan never reaches" asserts
    a possibility, not a universal property, and the last sentence is advice to callers.

16. **Proposition 1** (`proposition_1`). Faithful: the hypothesis is that no live `q` has `δ⁺(q, b)` defined, and the
    conclusion is that `b` is certified and occurs in no completely tokenizable input.

17. **Corollary 2** (`corollary_2`). Faithful. "Non-vacuous" is the negation of Proposition 1's hypothesis, which the
    paper names vacuous, and the Lean states it as `∃ q ∈ Q⁺` with `δ⁺(q, b)` defined, equivalent to `δ⁺(q₀, b)` defined
    for certified `b`.

18. **Corollary 2, a useful symbol occurs** (`corollary_2_occurs`). Faithful to the sentence after Corollary 2: if
    `δ⁺(q₀, b)` is defined, some `bv` is completely tokenizable and scans as one token.

19. **Theorem 2** (`theorem_2`). Faithful. The hypothesis is `q₀ ∈ Q⁺`, the conclusion an equivalence whose right side
    quantifies over every complete `w` and every offset holding `b`. The paper says "begins a token" and the Lean says
    "is a token boundary". For complete `w` and `i < |w|` the two coincide: a boundary `offs w k` below `con(w) = |w|`
    has `k < |tok(w)|`, so token `k + 1` begins there. The forward direction is Lemma 1 and the backward direction the
    counterexample of item 21, both inside `certified_iff`.

20. **Theorem 2, without the standing assumption** (`theorem_2_general`). Faithful and more general. It drops `q₀ ∈ Q⁺`
    and so implies Theorem 2.

21. **Theorem 2, the counterexample** (`theorem_2_counterexample`). Faithful to the proof's claim: a rejected `b` occurs
    off a boundary in some completely tokenizable input. The underlying `counterexample` also gives the single-token
    scan of `ubv` that the paper describes.

22. **Section 4.1, the empty-language chain** (`section_4_1_empty_language`). Faithful. The automaton is the paper's
    (`q₀ →a q₂ →b q₁`, `q₀ →b q₃` accepting), and the item states that `q₁` and `q₂` are reachable and not
    co-accessible, hence outside `Q⁺`, that the noninitial reachable `q₂` consumes `b`, that `b` is certified over `δ⁺`,
    and that every complete input consists of `b` with every offset a boundary. The item takes "Definition 2 stated over
    `δ`" to quantify over reachable states with `δ`, which the head of Section 4 ("reachable states outside `Q⁺` whose
    transitions would otherwise de-certify symbols") confirms is the paper's meaning. Kept over `Q⁺` with `δ`, the
    variant would not reject `b`, since `q₂ ∉ Q⁺`.

23. **Section 4.1, the detached chain** (`section_4_1_detached`). Faithful. The automaton is the paper's (`T₂ = b` with
    a detached `q₄ →b q₅`, `q₅` accepting), and the item states that the noninitial co-accessible `q₄` consumes `b`,
    that no input reaches `q₄`, that `b` is certified, and that every completely tokenizable input is a sequence of `b`
    with every offset a boundary.

24. **Section 4.1, Corollary 2 needs the restriction** (`section_4_1_useful`). Faithful. It states that `δ(q₀, a)` is
    defined and `δ⁺(q₀, a)` is not, and that `a` is vacuous. That a vacuous `a` is certified, so a test over `δ` would
    call it useful, and that no completely tokenizable input contains it, are Proposition 1 applied to this conjunct.

25. **Section 4.2, the nullable pattern** (`section_4_2_nullable`). Faithful. The one-state automaton with an accepting
    initial state and a self-loop on `a` is the minimized `a*`. The item states that the test without re-entrancy admits
    `a`, that `tok(aa)` is one token while `tok(a) · tok(a)` is two, and that Definition 2 rejects `a`.

26. **Section 4.2, the cyclic pattern** (`section_4_2_cyclic`). Faithful. The automaton `q₀ →a q₁ →b q₀`, `q₀ →c q₂`
    accepting is the minimal automaton of `(ab)*c`. The item states that no state has a self-loop, that only `q₀`
    consumes `c` (over `δ`, which is stronger than over `δ⁺`), that `abc` is one token while `tok(ab) · tok(c)` is
    `tok(c)` alone, and that Definition 2 rejects `c`.

27. **Section 4, the standing assumption** (`section_4_standing_assumption`). Faithful: with `q₀ ∉ Q⁺` no state is
    live, no input has an accepting position, no token is emitted and `δ⁺(q₀, b)` is defined for no `b`.

28. **Section 4, the UTF-8 instance** (`section_4_utf8`). Faithful. The automaton is the eight forms of RFC 3629,
    range for range, with the form's length as its token; the item states that no transition returns to `q₀`, that
    the bytes beginning a form are certified and useful, that no continuation byte is certified, and that `0xC0`,
    `0xC1` and `0xF5` to `0xFF` are certified vacuously. By Theorem 2 the verdicts do not depend on which automaton
    of the token set is used.

29. **Section 4, the UTF-8 instance, a scan** (`section_4_utf8_scan`). An instance.

30. **Section 4.1, minimization keeps the chain** (`section_4_1_minimization`). Faithful, reading "does not remove
    such chains" as "merges none of its states". `ScanEq` compares, on every word, whether the run is defined and
    what it accepts, so a missing transition differs from one into a state that cannot accept.

31. **Section 4.1, the weaker minimization** (`section_4_1_weaker_minimization`). More general: for every automaton
    the scanner's equivalence implies Myhill-Nerode equivalence and preserves how far a scan reads, and states with
    an empty right language are Myhill-Nerode equivalent. Item 30 shows the implication strict.

32. **Section 4.1, the two sweeps** (`section_4_1_two_sweeps`). Faithful, with the sweeps as closures. The cost
    bound is out of scope.

33. **Section 4.1, the certificate sweep** (`section_4_1_certificate_sweep`). Faithful.

34. **Corollary 2, the reported set** (`corollary_2_reported`). Faithful: the certificate intersected with the
    initial state's live transitions is the set of certified symbols that are not vacuous.

35. **Section 4.1, the sweeps on the empty-language chain** (`section_4_1_sweep_example`). An instance.

36. **Section 5, the tokens still reachable** (`section_5_tokens`). Faithful.

37. **Section 5, being discarded is not sufficient** (`section_5_comment`). Faithful, on a line comment and
    identifiers over two letters; it also states that the letter is not safe and that neither local test admits it.

38. **Definition 3** (`definition_3`). Faithful, by `Iff.rfl`.

39. **Definition 3, a discarded nullable token** (`definition_3_star`). Faithful: `A(q₀)` fails, `C(q₀)` holds, `a`
    is certified modulo `I`, and both scans of `aa` have empty images.

40. **Definition 3, the empty discarded set** (`definition_3_empty`). Faithful.

41. **Theorem 3** (`theorem_3`). Faithful: the partition and hypotheses of Theorem 1 with certification modulo `I`,
    equality of the images under `π_I`, and complete tokenization of every slice.

42. **Theorem 3, certified is safe** (`theorem_3_safe`). Faithful to the last sentence of the theorem.

43. **Proposition 2** (`proposition_2`). Faithful, all three claims.

44. **Proposition 3** (`proposition_3`). Faithful. The token set is identifiers over one letter, one punctuation
    mark, and whitespace runs over space and newline, with the whitespace kind discarded.

45. **Section 5.1, the equivalence** (`section_5_1_equivalence`). Faithful, by `Iff.rfl` to the form unfolded above,
    with the three observations.

46. **Definition 4** (`definition_4`). Faithful, by `Iff.rfl`.

47. **Theorem 4** (`theorem_4`). Faithful: the conclusion of Theorem 3 under Definition 4, and safety.

48. **Theorem 4, useful certificates** (`theorem_4_useful`). Faithful.

49. **Proposition 4** (`proposition_4`). Faithful: the inclusion for every automaton, the two token sets on which
    Definition 4 admits `b` and Definition 3 refuses it, and the token set on which `b` is safe and both refuse it.
    The automata are the minimized ones the argument needs: the leaves of `ab` and `b` are distinct in the first
    and one state in the second.

50. **Proposition 4, the two changes located** (`proposition_4_changes`). Faithful: distinct and equivalent states
    in the first token set; clauses 1 and 2 of Definition 3 with a kept token still reachable in the second.

51. **Definition 5** (`definition_5`). Faithful, by `Iff.rfl`, with `π_I` written as the filter.

52. **Definition 5, the chunk-completeness clause** (`definition_5_clause`). Faithful.

53. **Definition 5, one cut is enough** (`definition_5_partition`). Faithful to the remark after the definition.

54. **Section 5.2, per-token testing is not enough** (`section_5_2_per_token`). Faithful: the four scans, the cut
    of `ab` on its own, and that `b` is not safe.

55. **Section 5.2, the kept token moves** (`section_5_2_token_moves`). Faithful: safety of `b`, the scans of `abcd`
    and of its chunks, and the refusal by both local tests with the two states neither equal nor equivalent. The
    automaton is not minimized; every claim made is invariant under minimization.

56. **Lemma 4** (`lemma_4`). Faithful: the transitions, read back by `Iff.rfl`; acceptance exactly of the
    completely tokenizable words; and, for every accepting run and every `i > 0`, a fresh state after `i` symbols
    exactly when `i` is a token boundary.

57. **Lemma 4, the rejected guess** (`lemma_4_example`). Faithful to the example before the lemma, over `a`, `ab`,
    `b`.

58. **Lemma 5** (`lemma_5`). Faithful: `F` accepts exactly the inputs with `con(w) < |w|`.

59. **Lemma 5, accepted and rejected words** (`lemma_5_example`). An instance.

60. **Lemma 6** (`lemma_6`). Faithful for the two characterizations and for the equivalence with emptiness of both
    products. The sentence that reachability decides emptiness and that a shortest path spells a violating input
    is a statement about a procedure and is out of scope.

61. **Section 5.2, the code** (`section_5_2_code`). More general: injective on all streams.

62. **Lemma 7** (`lemma_7`). Faithful.

63. **Theorem 5, the three products** (`theorem_5_products`). Faithful to the reduction in the proof of Theorem 5.
    The theorem itself claims decidability, a counterexample, a cost and a class, which are out of scope; Lemma 8
    is proved for finite graphs and is not instantiated at `P_O`.

64. **Theorem 5, the products on two token sets** (`theorem_5_example`). An instance.

65. **Lemma 8** (`lemma_8`). Faithful and more general: the characterization holds for any chosen paths with the
    empty path at the initial vertex, and the bound `2N - 1` is stated as existence of such a path. The polynomial
    running time is out of scope.

66. **Lemma 8, two graphs** (`lemma_8_example`). An instance.

67. **Theorem 6, the reduction with two kinds** (`theorem_6_two_kinds`). More general: the equivalence holds for
    every `m`, and complete tokenization of every input for `m ≥ 1`. Hardness and completeness are out of scope.

68. **Theorem 6, the witness with two kinds** (`theorem_6_two_kinds_witness`). Faithful: the cut, the two chunks and
    the three kept streams.

69. **Theorem 6, the reduction with a single kind** (`theorem_6_single_kind`). Faithful.

70. **Theorem 6, the state count** (`theorem_6_state_count`). Faithful, for the automaton over six symbols with two
    kinds.

71. **Theorem 6, the coded automaton with two kinds** (`theorem_6_coded_two_kinds`). Faithful, under `m ≥ 1` as in
    the paper.

72. **Theorem 6, the coded witness with two kinds** (`theorem_6_coded_witness`). Faithful.

73. **Theorem 6, the coded automaton with a single kind** (`theorem_6_coded_single_kind`). Faithful; "the symbol `1`
    is no token" is stated as: the input `1` is not completely tokenizable.

74. **Theorem 6, the tokens of the coded automaton** (`theorem_6_coded_tokens`). Faithful, for both coded automata.

75. **Theorem 6, the reduction on two families** (`theorem_6_examples`). An instance, on all four automata.

76. **Proposition 5** (`proposition_5`). Faithful: three symbols, `k + 2` states, all live; deterministic automata
    with `2^k + 2` states for both languages; and the lower bound `2^k + 2` for every nondeterministic automaton
    accepting either.

77. **Proposition 5, the family at two** (`proposition_5_example`). An instance.

78. **Proposition 6** (`proposition_6`). Faithful, as an existence statement for every `n ≥ 3`.

79. **Proposition 6, the automaton of the proof** (`proposition_6_wheel`). Faithful, with `n = k + 3`.

80. **Proposition 6, an instance** (`proposition_6_example`). An instance.

81. **Section 5.2, the reachable states of `S`** (`section_5_2_reachable_states_of_S`). Faithful.

82. **Section 5.2, the size of `S`** (`section_5_2_size_of_S`). Faithful: at most `(n + f) 2^r + 1` reachable
    states, for a finite state set, without the hypothesis `f ≥ 1`.

83. **Section 5.2, the size of `S`, an instance** (`section_5_2_size_of_S_example`). An instance.

84. **Section 5.2, the size of `F`** (`section_5_2_size_of_F`). Faithful.

85. **Section 5.2, the smaller automaton for the complete scans** (`section_5_2_smaller_complete`). Faithful. The
    automaton is defined directly; its states other than the initial one are the reachable `(O, q)` with `q ∉ O`,
    each standing also for `(O ∪ {q}, fresh)` when `q` accepts, which is the paper's deletion and merge.

86. **Section 5.2, the smaller automaton for the complete scans, its size**
    (`section_5_2_smaller_complete_size`). Faithful; the closed form `(n + f) 2^(r-1) + 1` is stated for `r ≥ 1` and
    the value at `r = 0` separately, since `2^(r-1)` is not a natural number there.

87. **Section 5.2, the smaller automaton for the complete scans, an instance**
    (`section_5_2_smaller_complete_example`). An instance.

88. **Section 5.2, the smaller automaton for the failed scans** (`section_5_2_smaller_failed`). Faithful.

89. **Section 5.2, the smaller automaton for the failed scans, its size** (`section_5_2_smaller_failed_size`).
    Faithful, with the same treatment of `r = 0`.

90. **Section 5.2, the smaller automaton for the failed scans, an instance**
    (`section_5_2_smaller_failed_example`). An instance.

91. **Section 5.2, the bounds at `f = 1`** (`section_5_2_bounds_at_one`). Faithful and more general: from `n ≥ 2`.

92. **Section 5.2, the bounds against Proposition 6** (`section_5_2_bounds_compare`). Faithful, as arithmetic on the
    two pairs of bounds, the factors in cross-multiplied form. That the worst case lies between them, as a
    statement about smallest automata, is out of scope.

93. **Theorem 7, the scanner B** (`theorem_7_scanner`). More general than the claim about `B` in the proof: for
    every token automaton, `B` returns the tokens of the scanner, hence their code under `π_I`, exactly on the
    completely tokenizable inputs. The theorem itself claims a polynomial decision, which is out of scope.

94. **Theorem 7, the drain** (`theorem_7_drain`). Faithful to the invariant of the proof, whatever follows: on every
    continuation, including those on which the scan fails later, the scanner emits the committed tokens and continues as
    on the buffer followed by the continuation.

95. **Theorem 7, listed vocabularies** (`theorem_7_vocabulary`). Faithful: the tokens are the listed words, the
    first entry winning among equal words, and the buffers are the prefixes of the words.

96. **Theorem 7, the scanner B on a vocabulary** (`theorem_7_example`). An instance.

97. **Section 6, the planner** (`section_6_planner`). More general: a planner of the stated kind over any set of
    certified symbols. The library's planner is not formalized.

98. **Section 6, a plan** (`section_6_plan_example`). An instance.

99. **Section 6.1, the reverse search** (`section_6_1_reverse_search`). Faithful; the search runs over `δ`, and for
    reachable `q` its marks agree with `T(q)`, which is defined over `δ⁺`.

100. **Section 6.1, the coalesced test on the tables** (`section_6_1_coalesced_tables`). Faithful to "a test on the
     tables": a finite search decides `≡_I` and a sweep decides Definition 4. The search is over pairs of states,
     not the partition refinement the paper describes, which is out of scope.

101. **Section 6.1, the sweeps on the named example** (`section_6_1_sweeps_example`). An instance.

102. **Section 6.1, the named example** (`section_6_1_named_example`). Faithful: `b` is safe, advancing on `b` from
     `q₀` and from inside `ab*` reaches different states, no two states are equivalent for the scanner, the
     state-equality condition refuses `b`, and the coalesced test admits it, the two states being equivalent.

103. **Section 7.1, the reserved symbol** (`section_7_1_reserved_symbol`). More general: an equivalence, of which
     the paper states both directions separately.

104. **Section 7, what discarding does not recover** (`section_7_not_recovered`). Faithful: a noninitial live state
     that consumes the byte must accept a discarded token under either test, and must reach no kept token under
     Definition 3.

105. **Section 7, the severed block comment** (`section_7_block_comment`). Faithful on a reduced token set:
     operators `/` and `*`, identifiers, newline runs and block comments. The row of Table 1 it illustrates is a
     measurement on a larger token set.

106. **Section 9, a scan begun in a live state** (`section_9_candidate_scan`). Faithful to the first sentence of
     the passage, and without its hypothesis of completely tokenizable input. The sentences on the boundary such
     a scan then places are out of scope.

The example automata use small alphabets in place of the bytes. Every symbol the paper does not mention
has no transition in them, exactly as every other byte has none in the paper's automata, so the closed statements carry
over to the byte versions by the same case analysis.
