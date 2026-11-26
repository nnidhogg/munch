# What the formalization shows about the paper

These notes concern the statements of arXiv:2608.03473v5 and leave the paper as it stands. No formalized statement is
false, and no proof needs a hypothesis the paper leaves out. Every statement below that is called proved is a theorem
of the development, named in parentheses under `SplitPoints.Manuscript` unless another namespace is given.

## Hypotheses that are not needed

1. **Lemma 2 holds without complete tokenization.** The statement assumes `w` completely tokenizable; the proof never
   uses it (`Manuscript.lemma_2_general`, from `Automaton.prefix_stability`). For every input `w`, every boundary `s` of
   `w` and every prefix `v` with `|v| ≥ s`, the two scans emit the same tokens before `s` and the scan of `v` restarts
   at `s` in `q₀`. The reason is that a match of a prefix is a match of the whole input, so truncation can only remove
   accepting positions, and the longest one lies at or before `s`. The general form is what Corollary 1 needs, where `w`
   is malformed by assumption.

2. **Theorem 2 holds without the standing assumption `q₀ ∈ Q⁺`** (`Manuscript.theorem_2_general`). If `q₀ ∉ Q⁺` then
   `Q⁺` is empty, because a live state makes `q₀` co-accessible (`Automaton.Live.init`). Every symbol is then certified
   vacuously, no token is ever emitted, and the empty input is the only completely tokenizable one, so both sides of the
   equivalence hold. Corollary 2 needs no assumption for the same reason: `δ⁺(q₀, b)` defined already puts `q₀` in `Q⁺`.
   The assumption stays reasonable as a convention; it is just not a hypothesis of either result.

3. **The semantic results need neither finiteness nor the byte alphabet.** The development takes the alphabet, the
   states and the tokens as arbitrary types. The semantic results of Sections 3 and 4 do not depend on `Q` or `T` being
   finite or on `Σ = {0, …, 255}`. The same holds for Theorems 3 and 4, Propositions 2 to 4, Lemmas 4 to 7 and the
   equivalence of safety with the three products (`theorem_5_products`): none uses finiteness, the standing assumption,
   or the restriction of the alphabet to the bytes some live state consumes that Section 5.2 makes. The table sweeps of
   Section 4.1 do need finite `Q` and `Σ`, since they run over the tables (`section_4_1_two_sweeps`,
   `section_4_1_certificate_sweep`, `corollary_2_reported`).

4. **The code of kept streams is injective without positive lengths** (`section_5_2_code`). The paper derives
   injectivity from "every `K_t` ends exactly one unary length and every length is positive"; the first clause
   suffices, since the first `K_t` of a code already fixes the unary length before it.

5. **In Lemma 8 the chosen paths need not be shortest** for the characterization by (E) and (F) (`lemma_8`). Any path
   from the initial vertex to each retained vertex serves, provided the path chosen at the initial vertex is empty,
   and neither the vertex set nor the edge set needs to be finite. Shortest paths matter only for the bound `2N - 1`.

6. **In Theorem 6 the equivalences over six symbols hold for every `m`, the empty family included**
   (`theorem_6_two_kinds`, `theorem_6_single_kind`): with `m = 0` every word is common to the family and `[ # $` is the
   witness. The assumption `m ≥ 1` is used for "every input over the six symbols is completely tokenizable", since `x`
   is a token only when `h₁` exists, and it is a hypothesis of the coded equivalences as proved here. With the single
   kind discarded (`I = T`), every kept stream is empty, so safety is determined by chunk completeness alone.

7. **The bounds after Proposition 6 need less than stated.** The counts of the reachable states of `S` and `F` hold
   without `f ≥ 1`, which follows from `n ≥ 1` in any case, and the bounds at `f = 1` hold from `n ≥ 2`
   (`section_5_2_bounds_at_one`); `n ≥ 3` is needed only for the comparison with Proposition 6. In the proof of
   Proposition 6 the criterion for `x z_O` holds for every `O ⊆ R`, not only for `O ≠ R`.

8. **The scanner `B` of Theorem 7 is correct for every token automaton** (`theorem_7_scanner`), with "a prefix of some
   word" read as "an input on which the run from `q₀` is defined". Listed vocabularies are the case in which those
   inputs are finitely many, which is what the cost bound of the theorem needs and the correctness of `B` does not.

## One argument for Theorems 3 and 4

The paper proves Theorem 3 and then Theorem 4 by a parallel argument. The formal proof has one argument and two
reductions. Safety modulo `I` reduces to cuts strictly inside a token (`Automaton.safeMod_of_cut`): a cut at a token
boundary always splits the scan exactly, and for a cut inside the token `u b z` at the start of the remaining input it
suffices that `u` is completely tokenizable and that the scan of the right chunk rejoins the serial scan at some later
offset, with equal images under `π_I` before that offset. The coalesced test gives this with the rejoining offset at
the end of the severed token (`Automaton.CertifiedCo.cut_token`), Definition 3 implies Definition 4, and the
conclusion for partitions follows from safety at each cut by the remark after Definition 5 (`definition_5_partition`).
The same reduction proves safety for the token sets that neither local test admits, where the right chunk needs
several tokens to rejoin (`proposition_4`, `section_5_2_token_moves`), and it is the form in which the reduction of
Theorem 6 is proved safe.

## A shorter route to Theorem 1

The paper proves Theorem 1 with two facts about the scan of a chunk, the second being that the last token of a chunk
records no accepting position beyond the next offset, which is where it argues about lookahead that crosses the boundary
through transitions that lead nowhere. The formal proof does not need the second fact as a separate step. It is Lemma 1
(each interior offset is a boundary of the scan of `w`) followed by one consequence of the general Lemma 2: if the end
of `x` is a boundary of the scan of `xy`, then `tok(xy) = tok(x) · tok(y)` and `x` is completely tokenizable
(`Automaton.tok_append_of_boundary`). Induction over the chunks finishes it. Lookahead across the boundary is absorbed
by the declarative longest match, since the scan of `x` sees a subset of the accepting positions the scan of `xy` sees
and the longest of those already lies inside `x`. Corollary 1 follows the same way with Lemma 3 in place of Lemma 1,
plus the fact that a prefix containing `con(w)` emits the tokens of `w` and halts where `w` halts
(`Automaton.tok_prefix_of_con_le`).

Seen this way, strictly increasing offsets are used only to make the offsets a partition. In the chunk form
(`Automaton.tok_chunks`) the first chunk may be empty and the theorem still holds.

## How the statements are formalized

Where the paper's wording leaves a choice, the development makes the following one.

- "Offset `i` of `w` holds `b`" is `w[i]? = some b`.
- A token boundary is a cumulative sum of the first `k` emitted lengths for some `k`, with `k = 0` giving offset `0`.
- In Lemma 2, "emit the same tokens on `[0, s)`" is equality of the first `k` tokens, where `k` tokens of `w` end at
  `s`; "the scan of `v` reaches `s` in state `q₀`" is that those `k` tokens end at `s` in `v` as well and that `tok(v)`
  continues as `tok` of the rest of `v`, a fresh scan from `q₀`.
- In Theorem 1 the offsets are a list, strictly increasing, with first element `0` and last element `|w|`; the interior
  offsets are the list without its first and last elements.
- Corollary 1 is stated as: the chunks split as `pre`, `z`, `post` with `|pre| ≤ con(w) < |pre| + |z|` in total lengths;
  every chunk of `pre` is completely tokenizable; `tok(w)` is the streams of `pre` followed by `tok(z)`; `|pre| + con(z)
  = con(w)`; and `tok(w)` is a prefix of the concatenation of all chunk streams. The sentence about what a caller must
  check is advice and has no formal counterpart.
- `(δ⁺)*(q, u) = q'` is a run from `q` each of whose transitions leads into `Q⁺`. Definitions 1 and 2 use it only from
  states of `Q⁺`.
- The examples of Section 4.1 state the facts the text gives for the rejected variants (a noninitial reachable state
  consumes `b`; a noninitial co-accessible state consumes `b`) beside the certificate under Definition 2. The variant
  definitions themselves are not formalized.
- The UTF-8 instance is the automaton of the eight byte-range forms of RFC 3629, Section 4, over `Fin 256`, with the
  form's length as its token. The sentence that the shipped predicate withholds the vacuous bytes is Corollary 2 with
  the reported set (`Manuscript.corollary_2_reported`); the program that asserts the instance on the compiled table is
  a measurement.
- The minimizer's equivalence is `ScanEq`: on every word the two runs are both defined or both undefined, and agree on
  acceptance where defined. "How far a longest match reads before failing" is `reads`, the number of symbols consumed
  before a missing transition or the end of the input. That the minimizer of the library computes this equivalence is
  a fact about the implementation and is not formalized.
- The two sweeps are stated over finite `Q` and `Σ` as repeated passes: each pass of the forward sweep marks every
  target of a transition out of a marked state, each pass of the reverse sweep every source of a transition into one,
  and `|Q|` passes are made, which reach the fixed point. The paper's sweeps visit each table entry once; the passes
  compute the same marks, and no cost is claimed for them.

- `π_I` is `kept I`, the filter that deletes the pairs whose token lies in `I`. `I` is a predicate on tokens,
  decidable wherever `π_I` or an observation is computed.
- `T(q)` is `Tokens q`: the tokens accepted at the ends of runs from `q` every transition of which leads into `Q⁺`.
- In Definitions 3 and 4, "`δ⁺(q₀, b)` is defined and equal to `δ⁺(q, b)`" is a live state `p` with `δ(q₀, b) = p` and
  `δ(q, b) = p`, and the equivalence `≡_I` is stated for the two live targets.
- `p ≡_I r` is stated without building the completed automaton: the observation after `z` from `p` is the observation
  of the state a run in `A⁺` reaches, and reject when no such run exists, which is the observation at the sink. Over a
  finite automaton the completed automaton is built explicitly, and the search over its pairs of states decides the
  equivalence (`section_6_1_coalesced_tables`). The paper computes the classes by partition refinement; the search
  over pairs decides the same relation and is not that procedure.
- In Definition 5, "`0 < c < |w|` with `w_c = b`" is `0 < c`, `c < |w|` and `w[c]? = some b`, and the two chunks are
  `w.take c` and `w.drop c`.
- The automata `S`, `F` and `S_out` are step relations. A state of `S` is a set of states with a state or fresh; a run
  lists the states it enters. A failure state of `F` carries a state or the sink, and the type does not restrict it;
  every failure state a run enters has a live state that does not accept, or the sink. The products `P_L`, `P_R` and
  `P_O` are instances of one product over the alphabet extended with the mark, whose states carry the phase of the
  format `u # v`.
- In Lemma 4, "the positions at which an accepting run moves to fresh are exactly the positive token boundaries" is:
  for every accepting run and every `i > 0`, the state entered after `i` symbols is fresh exactly when `i` is a token
  boundary.
- In Lemma 8 a graph is given by its edges with source, target and the two words; a path is a list of edges, and the
  delays are elements of the free group of mathlib.
- In Theorem 6 a complete automaton over `{0, 1}` has a total transition function on booleans, and the family is
  indexed by `Fin m` with arbitrary state types. The single-kind automaton has no state `f_K`. The coded automaton has
  as states the pairs of a state and the part of a code word read from it; it has the tokens the paper states
  (`theorem_6_coded_tokens`), and more states than the paper's count, since pairs that no path enters are not removed.
- The automata of Propositions 5 and 6 over which the lower bounds quantify are the nondeterministic automata of
  mathlib with a finite state type, and "accepts the completely tokenizable words" is equality of the accepted
  language with that set.
- The state counts after Proposition 6 are counts of the states some input reaches, with `n`, `f` and `r` the numbers
  of live states, of live states that accept and of live states that do not. The closed forms `(n + f) 2^(r-1) + 1`
  and `(n + f + 2) 2^(r-1) + 1` are stated for `r ≥ 1`, the values `n + 1` and `n + 2` at `r = 0` separately, and the
  forms `f 2^r + r 2^(r-1) + 1` for every `r`. The smaller automata are defined directly, a merged state standing for
  the two states the paper merges, and the lemmas tie them to the construction by deletion and merging. The
  comparison with Proposition 6 is arithmetic on the two pairs of bounds.
- The planner of Section 6 is modeled as: targets `i |w| / k`, each slid forward to the first offset beyond the
  previous boundary that holds a symbol of the given set, stopping when there is none. The library's planner is not
  formalized; what is proved is that a planner of this kind returns a partition to which Theorems 1 and 3 apply.

## Not formalized

`COVERAGE.md` lists what is out of scope and why. In short: every complexity class and every running time or space
bound, since there is no machine model; the measurements; and the facts about the library, namely that its minimizer
computes the equivalence above, that its predicate reports the useful set, and that its programs assert what the
paper says they assert. The entry points of the library described in Section 3 are modeled by the one function `tok`.
