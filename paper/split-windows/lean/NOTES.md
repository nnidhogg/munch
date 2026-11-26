# What the formalization shows about the paper

These notes concern the statements of arXiv:2608.09761v4 and leave the paper as it stands. No formalized statement of a
numbered item is false. Two sentences of the running text fail in a degenerate corner, listed in their own section, and
so does one sentence of a proof, described in the note on Theorem 14. Every statement below that is called proved is a
theorem of the development, named in parentheses under `SplitWindows.Manuscript`, `SplitPoints.Automaton` or the
module's namespace; a remark with no name beside it is an observation that the development does not state.

## Implicit hypotheses the paper's text covers

1. **Corollary 5 is a statement about non-empty windows.** Two automata with the same token language give clouds with
   the same origins on every non-empty window (`Manuscript.corollary_5`). On the empty word the clouds can differ when a
   start state accepts: an automaton whose start state accepts and has no transition has `X` empty and `C₀ = {(q₀,
   before)}`, while an automaton with no live state has `X` empty and `C₀` empty. Definition 1 takes `k ≥ 1`, and the
   paper reads a nullable set through its positive-width equivalent, so nothing in the paper is affected; the
   certificates agree with no restriction, since no origin certifies the empty window.

2. **Proposition 2 needs the gaps of the rule to be gaps.** The equivalence is proved for rules whose pairs `(W, g)`
   have `g ≤ |W|` (`Manuscript.proposition_2`), which the paper's definition of a cut rule states. The bounds `1 ≤ |W| ≤
   H` on the windows are not used.

## Hypotheses that are not needed

3. **Lemma 1 holds for every automaton** (`Manuscript.lemma_1`). That the start state accepts is not used.

4. **Theorem 7 and Corollary 3 need no standing assumption.** Section 7.1 assumes a non-empty token set and `q₀` live.
   Both sides of Theorem 7 already imply that `q₀` is live, and the equivalence holds for every automaton
   (`Manuscript.theorem_7`).

5. **Theorem 8 does not need a start state that does not accept**, neither for `C_k = F(W)` nor for the bounds
   (`Manuscript.theorem_8`, `Manuscript.theorem_8_bounds`). The words of `X` are non-empty by definition and every
   factor the proof builds contains a byte. When `q₀` is not re-entrant the left context has at most `n - 1` bytes, one
   fewer than stated (`Automaton.exists_realizedBy_of_mem_cloud_of_not_reEntrant`); the bound `n` is used only for the
   return to a re-entrant `q₀`.

6. **Lemma 3 and Theorem 3 hold for all clouds with single occupancy stepped at fresh offsets**, reachable or not
   (`Manuscript.lemma_3_fresh`, `Automaton.key₃_cloudStep_congr`), and the successor keys agree whether or not the
   successors are empty. The side argument that a non-re-entrant `q₀` carries no in-window origin after the first step,
   so that the rename is readable from `q₀ ∈ B`, is not needed for the congruence: the rename is read from "`q₀` is
   occupied", which both keys record.

7. **In the reduction of Section 6.3**, keeping only the reachable source states is needed for "every state is live" and
   for nothing else: Lemmas 4 and 5, Corollary 2 and the equivalence hold for arbitrary sources (`Manuscript.lemma_4`,
   `lemma_5`, `corollary_2`, `theorem_5_reduction`). The assumption `m ≥ 1` is never used. The scan claim of Lemma 4
   holds for every `w`, accepted or not. In the proof of Lemma 5 the remark that the origins born during the last bytes
   of the `r` run are distinct, one per header, is not used; it suffices that each of those pairs is in the cloud and
   must die on the final `#`.

8. **Proposition 1 (2), the converse.** If `(W, o)` is certified over a prefix code, then `(W[0, o), W[o ..))` satisfies
   the synchronizing-pair condition with no further hypothesis (`Manuscript.proposition_1_part_2`). The hypotheses that
   the left half is in `X*` and the right half in `X` only place the pair in `X* × X*`, which the definition of a
   synchronizing pair asks for. In the forward direction the left component need not be in `X*` either.

9. **Theorem 9, the obstruction.** The factorization `u, …` of `u r z` is not the scan as soon as `u r` is accepted and
   `r` is non-empty (`Automaton.not_isScan_of_overlap`); that `u` itself is a word is used only to make it a
   factorization.

10. **In Theorem 4 the two stop conditions matter only for the state count.** The run's invariants hold whether or not
    `r ∉ T` or `q' ∉ T` (`Automaton.ChosenRun.of_U`, `ChosenRun.of_V`); the conditions place every reachable `V(S, q)`
    in `S ⊆ Q⁺ \ {q}`, which is the `n 2^(n-1)` term. Unambiguity is proved in a slightly stronger form: every accepting
    run of a window certified at `o` is one explicit run (`Automaton.ChosenRun.eq_chosenTrack`).

## Degenerate corners

11. **Proposition 3, "every state is live".** The token automaton built from a partial automaton with no state has only
    its root, which reaches no accepting state, so its one state is not live. With at least one state every state is
    live (`Manuscript.proposition_3_token_set`). The equivalence with a word of rank one holds for the empty automaton
    too.

12. **Section 9.4, the paths of `Φ`.** "Its paths between retained states are exactly the factors of words of `X*`"
    fails for the empty window when `X` is empty: the empty word is a factor of the empty word of `X*`, and `Φ` then
    has no retained state. The paths are the factors of the non-empty words of `X*` (`Automaton.phi_spelled_iff`), and
    for non-empty windows the two readings agree.

## A different route to soundness

The paper proves Lemma 2 for the scan and then says, in the proof of Theorem 8, that the argument applies with "factor"
in place of "token". The formal development goes the other way. It proves `F(W) ⊆ C_k` once, for arbitrary
factorizations (`Automaton.factorHist_subset_cloud`), and obtains Lemma 2 because the tokens of a completely tokenizable
input are a factorization (`Automaton.representation`). Both directions of `C_k = F(W)` rest on a closed form of the
cloud (`Automaton.mem_cloud`) that the paper does not state: a pair `(q, before)` is in `C_k` exactly when `q` is
reached through the whole window by a live run from a live state that is `q₀` only if `q₀` is re-entrant, and a pair
`(q, o)` exactly when `q` is reached from `q₀` through `W[o ..)` by a live run and `C_o` holds an accepting state. The
closed form gives Invariant 1 in one line (a pair with origin `o` has the state `δ*(q₀, W[o ..))`), gives Theorem 7 by
reading it at `k = 1`, and is how the reduction's clouds are computed.

## Small observations

- **Section 2, `{0, 00, 01}`.** The step "a token boundary follows the window's first byte" is obtained from the model's
  certificate of `10` at origin 1 and Theorem 1, a formal version of "every `1` is the tail of a greedily chosen `01`".
- **Section 11, the last claim of the profile example.** The input `0011x` does not separate the two substrings that end
  at the window's second byte, `0` at offset 1 and `00`: there the covering token begins at offset 1 in both `0011` and
  `0011x`. The paper's clause "or in `001x` when it is a `0`" is exactly what covers them.
- **The count `K`.** The identity `2^n + n 2^(n-1) = (n + 2) 2^(n-1)` holds for `n ≥ 1`; the theorems use the left side,
  which is also right at `n = 0`.
- **Theorem 6.** The bound `2^m ≤ (m + 1) lcm(1, …, m)` is in mathlib (`Chebyshev.two_pow_le_mul_lcmUpto`), by the
  argument the paper gives.
- **Theorem 11, the shortest missed window.** A missed window has at least two bytes over every token set, by Corollary
  3 (`Automaton.Missed.two_le`), so wherever a two-byte window is missed it is a shortest one; the examples need no
  search.
- **Proposition 2, the gap after the window.** Gap `k` of `W` is forced exactly when `(W c, k)` is certified for every
  byte `c` (`Manuscript.proposition_2_remarks`). The paper's "every byte `c` that can follow" is the same condition,
  since a byte that cannot follow gives a window that occurs nowhere, certified vacuously.
- **Remark 1.** The reached set is `U(S ∪ B)` with the `V((S ∪ B) \ {q}, q)` for `q ∈ S` whenever the cloud is
  non-empty, the empty word included (`Manuscript.remark_1`). The one case outside the remark's two is the empty word
  over a token set with no live state, where the only state reached is the initial `U(∅)`.
- **Corollary 5, the example.** The counts `2^(k+1) - 1` and `k + 1` are the live states of the two automata for every
  `k`, and at `k = 0`, where the token language is empty, both count the start state alone.
- **Theorem 9, the C-like row.** The paper does not define the C-like token set, which is munch's. The obstruction is
  proved for every token set with a comment opener `s s`, a comment `s s t` and a word of `X*` beginning with `t`
  (`Manuscript.theorem_9_comment_obstruction`), and `{aa, aab, b}` is an instance.

## The second half

- **The reductions need no `m ≥ 1`.** Every statement about the token set of Theorem 12 holds for `m = 0`, and the
  remark on the crossing of gap `j` holds at `j = 0` as well, both sides being false there. The shared tables need
  `m ≥ 1` only for "every state is live".
- **Corollary 7, the cycle family.** The bound `m ≥ 2` in "all but one of them live" is needed: at `m = 1` the copy
  of the first source and the second level state are both dead. For `m ≥ 2` the live states number
  `(m² + 3m + 6) / 2`.
- **The scan depends on the accepted words alone** (`Manuscript.corollary_7_scan_congruence`): two automata with the
  same token language emit tokens of the same lengths on every input, so every notion defined through the scan agrees.
  Both shared-table families are obtained from it and from Corollary 5.
- **Lemma 7** holds for every choice of the shortest words and for the empty window, and its third claim for every
  origin. The bounds `n` and `n²` hold with `n` the number of states that a transition enters. The size `n² + 1` of
  `𝒱` rests on `v_{p,p}` never existing (`Automaton.not_exit_self`). Beside `⊥`, the proof uses only
  `b = δ(q₀, W[o ..))`.
- **Theorem 13, the reductions.** A path is a reflexive and transitive chain of edges, the empty path included: for
  `s = t` the word `y` is empty and `001` is a token. The automaton over seven symbols is live for every graph. The
  window `21` begins a codeword in every coding, completely tokenizable or not.
- **Theorem 13, windows of two bytes.** That every state is live is used nowhere in the paragraph. The alphabet of two
  symbols is needed in one place, the "only if" of the criterion for `x ≠ y` with gap 0 forced, and there it is
  necessary: over `{a, bc}` with a third symbol, gap 0 of `ab` is forced and `abc` refutes the origin 0, yet no `b^j`
  is accepted (`TwoBytes.three_symbols`). The case `x = y` and the other bounds hold over every alphabet.
- **Theorem 13, the quadratic family.** All counts and lengths are the paper's. The word `v_{P_0, C_0}` is the only
  word of its kind, not merely a shortest one (`Quadratic.exit_iff`), and it sits directly after the occurrence.
- **Proposition 3.** Any injective numbering of the symbols gives the equivalence. With the paper's numbering and
  `n ≥ 2` states the token automaton has `(n + 1)(k + n) + n` states, a count the paper does not give.
- **Theorem 14.** The pumping and the characterization need no finiteness, and the alphabet is arbitrary. The
  sentence "`W` occurs exactly when `O_0` or some such `F_0(q, false)` holds" of the proof is for a non-empty
  window: over a token set with no word the empty window occurs in the empty input while both answers are
  false. Certified windows are non-empty, so the theorem is unaffected. The bound also holds with `n` the number of
  live states (`Manuscript.theorem_14_live`).
- **Appendix A.** The states `s_1, …, s_m` need not be distinct. Strong connectivity and a second state are used only
  for "every state is live"; the words that occur, the lower bound and the window `Y` need only `m ≥ 1`. For `m ≥ 1`
  the coded automaton has exactly `7 |Q| + 12 m + 24` states. `Y` is witnessed for every word that sends `S` to `f`,
  shortest or not. Tokens begin at offsets divisible by three in every input.
- **The armed-run automaton.** The paper describes it in prose and takes it from the splitting companion. The
  transition rule here is fixed in `Manuscript.lemma_6_automaton` and proved to have the three properties the paper
  states: states of the described shape, `(n + 1) 2^n` of them over `n` live states, and the completely tokenizable
  inputs as its language, with the token starts marked. Nothing is assumed about `q₀`. Lemma 6 holds for every marked
  graph (`MarkedGraph.spelled_iff`).
- **Bounds in the live states.** The bounds of Theorem 10 and of Theorem 12's membership proof are proved with `n` the
  number of live states, which is at most the number of states. The crossing of a gap has the same bound
  `3 (k + 1)(n + 1) 2^n` as a boundary; Lemma 7 gives it the much smaller `k + 2n`.
- **Theorem 11.** The set of observer states has exactly `2^(N + f) + 4^(N + f)` elements, and a shortest missed window
  is below that length because the part before the marked byte and the part after it are shortened separately, the
  marked byte never being cut. `f` can be below `n + 1`: a start state that is not re-entrant is not reached in `Φ`.
- **Theorem 9, the returned words.** The bound is `(n - 1) + n² + (n - 1)`. The start state that does not accept is
  used only for `|u| ≤ n - 1`; without it the total is at most `n² + 2n - 1`.
- **Section 3, the restarting variant.** The rule taken is the direct step with the rename, no acceptance-gated seed,
  and for a pair that cannot move the pair `(δ(q₀, b), j)` when that state is live
  (`Manuscript.section_3_restarting_variant_rules`). It reproduces every sentence of the paragraph. The variant is
  also stricter than the model elsewhere: over the same token set it refuses the window `bx`, which the model
  certifies at origin 0.
- **Section 11, reach.** The bound `R_∞(x) ≤ max(a₁, F(x) + L - 1)` holds for every completely tokenizable input, short
  ones and inputs with no anchor included, and the paper's example attains it. The family with no uniform radius needs
  the comma and the digit as tokens, no longer token beginning with a comma or with the digit followed by a comma, and
  the quoted strings `"v_H"` as tokens.
