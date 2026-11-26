module

public import SplitPoints.Applicability
public import SplitPoints.Characterization
public import SplitPoints.Coding
public import SplitPoints.Decision
public import SplitPoints.Derive
public import SplitPoints.Examples
public import SplitPoints.FiveSymbols
public import SplitPoints.Literal
public import SplitPoints.Minimization
public import SplitPoints.ModuloDerive
public import SplitPoints.ModuloExamples
public import SplitPoints.OutputEquality
public import SplitPoints.Planner
public import SplitPoints.SmallerFailedScans
public import SplitPoints.Split
public import SplitPoints.Utf8

/-!
# The statements of the split-points paper

The statements of "Certified Split Points for Parallel Lexing: Exact and Modulo Discarded Tokens"
(arXiv:2608.03473v5), under the paper's labels and numbering. Fourteen items evaluate a definition
on a small case and have no passage of their own in the paper; `FAITHFULNESS.md` marks them as
instances.

Every item carries a docstring that opens with its label in bold; `scripts/coverage.py` reads those
labels to generate `COVERAGE.md` and `Audit.lean`. Offsets are read with `w[i]? = some b` for
"offset `i` of `w` holds `b`".
-/

@[expose] public section

namespace SplitPoints

namespace Manuscript

open Automaton

universe u v w

variable {α : Type u} {σ : Type v} {τ : Type w} (A : Automaton α σ τ)

/-! ## Section 3: Preliminaries -/

/-- **Section 3, the scanner**. The scanner is the longest-match loop: on `w` it either halts at
once, when no positive-length accepting prefix exists, or emits the last accepting position reached
and restarts in `q₀` on the rest. -/
theorem section_3_scanner (w : List α) :
    (A.tok w = [] ∧ ∀ n t, ¬ A.Match w n t) ∨
      ∃ n t, A.LongestMatch w n t ∧ A.tok w = (t, n) :: A.tok (w.drop n) :=
  A.tok_cases w

/-- **Section 3, positive lengths**. Tokens are positive-length. -/
theorem section_3_positive_lengths (w : List α) : ∀ p ∈ A.tok w, 0 < p.2 :=
  tok_pos w

/-- **Section 3, committed offset**. `con(w)` is the sum of the lengths in `tok(w)` and never
exceeds `|w|`. -/
theorem section_3_committed_offset (w : List α) :
    A.con w = ((A.tok w).map Prod.snd).sum ∧ A.con w ≤ w.length :=
  ⟨rfl, con_le_length w⟩

/-- **Section 3, boundaries**. `con(w)` is always a boundary, and `|w|` is one exactly when `w` is
completely tokenizable. -/
theorem section_3_boundaries (w : List α) :
    A.Boundary w (A.con w) ∧ (A.Boundary w w.length ↔ A.Complete w) :=
  ⟨boundary_con w, boundary_length_iff w⟩

/-! ## Section 4: The certificate -/

/-- **Section 4, match paths are live**. The match path of an emitted token lies in `A⁺` throughout:
on an accepting run from `q₀`, the states before and after any symbol are in `Q⁺`. -/
theorem section_4_match_path_live {u v : List α} {b : α} {qa : σ}
    (h : A.run A.init (u ++ b :: v) = some qa) (ha : A.Accepting qa) :
    ∃ q q', A.run A.init u = some q ∧ A.step q b = some q' ∧
      A.run q' v = some qa ∧ A.Live q ∧ A.Live q' :=
  live_of_accepting_run h ha

/-- **Section 4, live reachability**. Every `q ∈ Q⁺` is reachable by a path lying in `A⁺`
throughout. -/
theorem section_4_live_reachability {q : σ} (h : A.Live q) : ∃ u, A.LiveRun A.init u q :=
  h.exists_liveRun

/-- **Section 4, the standing assumption**. If `q₀ ∉ Q⁺` the token set accepts nothing and no symbol
is useful: `Q⁺` is empty, no input has an accepting position, no token is emitted, and `δ⁺(q₀, b)`
is defined for no `b`. -/
theorem section_4_standing_assumption (h : ¬ A.Live A.init) :
    (∀ q, ¬ A.Live q) ∧ (∀ w n t, ¬ A.Match w n t) ∧ (∀ w, A.tok w = []) ∧
      ∀ b, ¬ A.LiveDefined A.init b :=
  ⟨fun _ hq ↦ h hq.init, accepts_nothing_of_not_live h⟩

/-- **Definition 1** (Re-entrant initial state). `q₀` is re-entrant if `(δ⁺)*(q₀, u) = q₀` for some
nonempty `u`. -/
theorem definition_1 : A.ReEntrant ↔ ∃ u, u ≠ [] ∧ A.LiveRun A.init u A.init :=
  Iff.rfl

/-- **Definition 1, the implemented test**. Re-entrancy is equivalent to `q₀` having an incoming
live transition from a state of `Q⁺`. -/
theorem definition_1_incoming :
    A.ReEntrant ↔ ∃ q a, A.Live q ∧ A.step q a = some A.init ∧ A.Live A.init :=
  reEntrant_iff_incoming

/-- **Definition 2** (Certified split symbol). `b` is certified if every `q ∈ Q⁺` with `δ⁺(q, b)`
defined is `q₀`, and if `δ⁺(q₀, b)` is defined then `q₀` is not re-entrant. -/
theorem definition_2 (b : α) :
    A.Certified b ↔
      (∀ q, A.Live q → (∃ q', A.step q b = some q' ∧ A.Live q') → q = A.init) ∧
        ((∃ q', A.step A.init b = some q' ∧ A.Live q') → ¬ A.ReEntrant) :=
  Iff.rfl

/-- **Section 4, the UTF-8 instance**. For the token set whose tokens are the encoding forms of
UTF-8, one token per form: no transition returns to `q₀`; every byte that begins a form, `0x00` to
`0x7F`, `0xC2` to `0xDF`, `0xE0` to `0xEF` and `0xF0` to `0xF4`, is certified and useful; no
continuation byte, `0x80` to `0xBF`, is certified; and the bytes no form contains, `0xC0`, `0xC1`
and `0xF5` to `0xFF`, are certified vacuously. -/
theorem section_4_utf8 (x : Examples.Byte) :
    (∀ q y, Examples.utf8.step q y ≠ some Examples.utf8.init) ∧
      ((x.val ≤ 0x7F ∨ (0xC2 ≤ x.val ∧ x.val ≤ 0xDF) ∨ (0xE0 ≤ x.val ∧ x.val ≤ 0xEF) ∨
          (0xF0 ≤ x.val ∧ x.val ≤ 0xF4)) →
        Examples.utf8.Certified x ∧ Examples.utf8.LiveDefined Examples.utf8.init x) ∧
      ((0x80 ≤ x.val ∧ x.val ≤ 0xBF) → ¬ Examples.utf8.Certified x) ∧
      ((x.val = 0xC0 ∨ x.val = 0xC1 ∨ 0xF5 ≤ x.val) →
        Examples.utf8.Certified x ∧ ∀ q, Examples.utf8.Live q → ¬ Examples.utf8.LiveDefined q x) :=
  ⟨fun q y ↦ Examples.utf8_no_return y q, fun h ↦ Examples.utf8_lead ((Examples.isLead_iff x).2 h),
    fun h ↦ Examples.utf8_tail ((Examples.isTail_iff x).2 h), fun h ↦
      have hv :=
        Examples.utf8_absent ((Examples.utf8_absent_iff x).2 h).1
          ((Examples.utf8_absent_iff x).2 h).2
      ⟨hv.certified, hv⟩⟩

/-- **Section 4, the UTF-8 instance, a scan**. The five bytes that encode U+00E9 and U+20AC scan as
a two-byte form and a three-byte form. -/
theorem section_4_utf8_scan : Examples.utf8.tok [0xC3, 0xA9, 0xE2, 0x82, 0xAC] = [(2, 2), (3, 3)] :=
  Examples.utf8_scan

/-- **Lemma 1** (Occurrences begin tokens). Let `b` be certified and let `w` be completely
tokenizable. Then every offset of `w` holding `b` is a token boundary of `w`. -/
theorem lemma_1 {b : α} (hb : A.Certified b) {w : List α} (hw : A.Complete w) {i : ℕ}
    (hi : w[i]? = some b) :
    A.Boundary w i :=
  hb.boundary hw hi

/-- **Lemma 2** (Prefix stability). Let `w` be completely tokenizable, let `s` be a token boundary
of `w`, and let `v` be a prefix of `w` with `|v| ≥ s`. Then `v` and `w` emit the same tokens on
`[0, s)`, and the scan of `v` reaches `s` in state `q₀`: for the number `k` of tokens `w` emits
before `s`, the first `k` tokens of the two scans agree, they end at `s` in `v` as well, and the
scan of `v` continues as the scan of its remainder from `q₀`. -/
theorem lemma_2 {w : List α} (_hw : A.Complete w) {s : ℕ} (hs : A.Boundary w s) {v : List α}
    (hv : v <+: w) (hlen : s ≤ v.length) :
    ∃ k, k ≤ (A.tok w).length ∧ A.offs w k = s ∧
      (A.tok v).take k = (A.tok w).take k ∧ A.offs v k = s ∧
      A.tok v = (A.tok w).take k ++ A.tok (v.drop s) :=
  prefix_stability hs hv hlen

/-- **Lemma 2, without completeness**. The conclusion of Lemma 2 holds for every input `w`. -/
theorem lemma_2_general {w : List α} {s : ℕ} (hs : A.Boundary w s) {v : List α} (hv : v <+: w)
    (hlen : s ≤ v.length) :
    ∃ k, k ≤ (A.tok w).length ∧ A.offs w k = s ∧
      (A.tok v).take k = (A.tok w).take k ∧ A.offs v k = s ∧
      A.tok v = (A.tok w).take k ++ A.tok (v.drop s) :=
  prefix_stability hs hv hlen

/-- **Theorem 1** (Split invariance). Let `w` be completely tokenizable and let
`0 = c₀ < c₁ < ⋯ < c_m = |w|` be offsets such that each interior `c_j` holds a certified symbol.
Then `tok(w)` is the concatenation of the `tok(w[c_j, c_{j+1}))`. -/
theorem theorem_1 {w : List α} (hw : A.Complete w) {cs : List ℕ} (hsorted : cs.Pairwise (· < ·))
    (hfirst : cs.head? = some 0) (hlast : cs.getLast? = some w.length)
    (hcert : ∀ c ∈ cs.tail.dropLast, ∃ b, w[c]? = some b ∧ A.Certified b) :
    A.tok w = ((slices w cs).map A.tok).flatten :=
  split_invariance hw ⟨hsorted, hfirst, hlast⟩ hcert

/-- **Lemma 3** (Boundaries before the first failure). Let `b` be certified and let `w` be any
input. Every offset `i < con(w)` with `w_i = b` is a token boundary of the serial scan of `w`. -/
theorem lemma_3 {b : α} (hb : A.Certified b) {w : List α} {i : ℕ} (hi : i < A.con w)
    (hwi : w[i]? = some b) :
    A.Boundary w i :=
  hb.boundary_of_lt_con hi hwi

/-- **Corollary 1** (Malformed input). Let `w` be any input with `con(w) < |w|`, with offsets as in
Theorem 1. The chunks split as `pre`, the chunk `z` containing the offset `con(w)` of the first
failure, and `post`. Every chunk before `z` is fully consumed and contributes the tokens the serial
scan emits there, the chunk containing the failure halts at the same offset, and the serial stream
is a prefix of the concatenation. -/
theorem corollary_1 {w : List α} (hw : A.con w < w.length) {cs : List ℕ}
    (hsorted : cs.Pairwise (· < ·)) (hfirst : cs.head? = some 0)
    (hlast : cs.getLast? = some w.length)
    (hcert : ∀ c ∈ cs.tail.dropLast, ∃ b, w[c]? = some b ∧ A.Certified b) :
    ∃ pre z post, slices w cs = pre ++ z :: post ∧
      pre.flatten.length ≤ A.con w ∧ A.con w < pre.flatten.length + z.length ∧
      (∀ y ∈ pre, A.Complete y) ∧
      A.tok w = (pre.map A.tok).flatten ++ A.tok z ∧
      pre.flatten.length + A.con z = A.con w ∧
      A.tok w <+: ((slices w cs).map A.tok).flatten :=
  malformed_input hw ⟨hsorted, hfirst, hlast⟩ hcert

/-- **Proposition 1** (Vacuous certificates). If no `q ∈ Q⁺` has `δ⁺(q, b)` defined, then `b` is
certified, and no completely tokenizable input contains `b`. -/
theorem proposition_1 {b : α} (h : ∀ q, A.Live q → ¬ A.LiveDefined q b) :
    A.Certified b ∧ ∀ w, A.Complete w → b ∉ w :=
  ⟨Vacuous.certified h, fun _ hw ↦ Vacuous.not_mem h hw⟩

/-- **Corollary 2** (Useful certificates). A certified `b` is non-vacuous if and only if `δ⁺(q₀, b)`
is defined. -/
theorem corollary_2 {b : α} (hb : A.Certified b) :
    (∃ q, A.Live q ∧ A.LiveDefined q b) ↔ A.LiveDefined A.init b := by
  rw [← hb.not_vacuous_iff, Vacuous]
  push Not
  rfl

/-- **Corollary 2, a useful symbol occurs**. If `δ⁺(q₀, b)` is defined, `b` occurs in a completely
tokenizable input `b v` that scans as one token. -/
theorem corollary_2_occurs {b : α} (h : A.LiveDefined A.init b) :
    ∃ v t, A.tok (b :: v) = [(t, (b :: v).length)] ∧ A.Complete (b :: v) :=
  h.exists_single_token

/-- **Theorem 2** (Characterization). Assume the standing `q₀ ∈ Q⁺`. Then `b` is certified if and
only if every occurrence of `b`, in every completely tokenizable input, begins a token. -/
theorem theorem_2 (_h0 : A.Live A.init) (b : α) :
    A.Certified b ↔ ∀ w, A.Complete w → ∀ i, w[i]? = some b → A.Boundary w i :=
  certified_iff

/-- **Theorem 2, without the standing assumption**. The equivalence holds for every automaton. -/
theorem theorem_2_general (b : α) :
    A.Certified b ↔ ∀ w, A.Complete w → ∀ i, w[i]? = some b → A.Boundary w i :=
  certified_iff

/-- **Theorem 2, the counterexample**. A rejected `b` occurs off a token boundary in some completely
tokenizable input. -/
theorem theorem_2_counterexample {b : α} (h : ¬ A.Certified b) :
    ∃ w i, A.Complete w ∧ w[i]? = some b ∧ ¬ A.Boundary w i :=
  exists_counterexample_of_not_certified h

/-! ## Sections 4.1 and 4.2: the examples -/

open Examples Examples.Sym

/-- **Section 4.1, the empty-language chain**. For `T₁ = ab·∅` beside `T₂ = b`, the states `q₁` and
`q₂` are reachable but not co-accessible; the noninitial `q₂` consumes `b`, so the definition over
`δ` would reject `b`; over `δ⁺` the symbol certifies; and every completely tokenizable input is a
sequence of `b` in which every offset is a token boundary. -/
theorem section_4_1_empty_language :
    (emptyChain.Reachable .q1 ∧ emptyChain.Reachable .q2 ∧
      ¬ emptyChain.CoAcc .q1 ∧ ¬ emptyChain.CoAcc .q2) ∧
      (emptyChain.Reachable .q2 ∧ Q₁.q2 ≠ emptyChain.init ∧ emptyChain.step .q2 b = some .q1) ∧
      emptyChain.Certified b ∧
      ∀ w, emptyChain.Complete w → (∀ x ∈ w, x = b) ∧ ∀ i, i < w.length → emptyChain.Boundary w i :=
  ⟨emptyChain_dead, emptyChain_delta_rejects_b, emptyChain_certified_b,
    fun _ hw ↦ emptyChain_complete hw⟩

/-- **Section 4.1, the detached chain**. For `T₂ = b` with a detached `q₄ →b q₅`, the noninitial
`q₄` is co-accessible and consumes `b`, so a definition over co-accessible states alone would reject
`b`; yet no input reaches `q₄`, with reachability required the symbol certifies, and every
completely tokenizable input is again a sequence of `b` in which every offset is a token boundary.
-/
theorem section_4_1_detached :
    (detached.CoAcc .q4 ∧ Q₂.q4 ≠ detached.init ∧
      detached.step .q4 b = some .q5 ∧ ¬ detached.Reachable .q4) ∧
      detached.Certified b ∧
      ∀ w, detached.Complete w → (∀ x ∈ w, x = b) ∧ ∀ i, i < w.length → detached.Boundary w i :=
  ⟨⟨detached_coAcc_rejects_b.1, detached_coAcc_rejects_b.2.1,
    detached_coAcc_rejects_b.2.2, detached_unreachable⟩,
    detached_certified_b, fun _ hw ↦ detached_complete hw⟩

/-- **Section 4.1, Corollary 2 needs the restriction**. In the empty-language chain `δ(q₀, a)` is
defined, `δ⁺(q₀, a)` is not, and `a` is vacuous. -/
theorem section_4_1_useful :
    emptyChain.step emptyChain.init a = some .q2 ∧ ¬ emptyChain.LiveDefined emptyChain.init a ∧
      emptyChain.Vacuous a :=
  emptyChain_a

/-- **Section 4.1, minimization keeps the chain**. In the empty-language chain no two distinct
states are equivalent for a minimizer that treats a missing transition as distinct from one into a
state that cannot accept, so none is removed; the two states differ in how far a scan reads before
failing; and `q₁` and `q₂` have an empty right language, so they are Myhill-Nerode equivalent. -/
theorem section_4_1_minimization :
    (∀ p q, emptyChain.ScanEq p q → p = q) ∧
      (emptyChain.reads .q2 [b] = 1 ∧ emptyChain.reads .q1 [b] = 0) ∧
      emptyChain.EmptyRight .q1 ∧ emptyChain.EmptyRight .q2 ∧ emptyChain.NerodeEq .q1 .q2 :=
  ⟨emptyChain_scan_minimal, emptyChain_reads, emptyChain_nerode⟩

/-- **Section 4.1, the weaker minimization**. The scanner's equivalence implies Myhill-Nerode
equivalence, states it identifies read equally far into every input, and under Myhill-Nerode
equivalence every two states with an empty right language are equivalent. -/
theorem section_4_1_weaker_minimization (p q : σ) :
    (A.ScanEq p q → A.NerodeEq p q ∧ ∀ w, A.reads p w = A.reads q w) ∧
      (A.EmptyRight p → A.EmptyRight q → A.NerodeEq p q) :=
  ⟨fun h ↦ ⟨h.nerodeEq, h.reads_eq⟩, EmptyRight.nerodeEq⟩

/-- **Section 4.1, the two sweeps**. Over finite `Q` and `Σ`, the forward sweep from `q₀` marks
exactly the reachable states, the reverse sweep marks exactly the states from which an accepting
state remains reachable, and the states carrying both marks are `Q⁺`. -/
theorem section_4_1_two_sweeps [Fintype α] [Fintype σ] [DecidableEq σ] (q : σ) :
    (q ∈ A.reachMarks ↔ A.Reachable q) ∧ (q ∈ A.coMarks ↔ A.CoAcc q) ∧
      (q ∈ A.liveMarks ↔ A.Live q) :=
  ⟨mem_reachMarks, mem_coMarks, mem_liveMarks⟩

/-- **Section 4.1, the certificate sweep**. The sweep that skips every unmarked source and every
transition whose target is unmarked decides Definition 2. -/
theorem section_4_1_certificate_sweep [Fintype α] [Fintype σ] [DecidableEq σ] (b : α) :
    A.Certifies b ↔ A.Certified b :=
  certifies_iff

/-- **Corollary 2, the reported set**. Intersecting the certificate with the initial state's live
transitions gives the useful set: the certified symbols that are not vacuous. -/
theorem corollary_2_reported [Fintype α] [Fintype σ] [DecidableEq σ] (b : α) :
    A.Reports b ↔ A.Certified b ∧ ∃ q, A.Live q ∧ A.LiveDefined q b := by
  rw [reports_iff]
  exact and_congr_right fun hb ↦ (corollary_2 A hb).symm

/-- **Section 4.1, the sweeps on the empty-language chain**. On `ab·∅` beside `b` the marked states
are `q₀` and `q₃`; the sweep certifies and reports `b`, and certifies `a` without reporting it;
without the marks the same test would reject `b`. -/
theorem section_4_1_sweep_example :
    emptyChain.liveMarks = {.q0, .q3} ∧ emptyChain.Reports b ∧
      emptyChain.Certifies a ∧ ¬ emptyChain.Reports a ∧
      ¬ ∀ q q', emptyChain.step q b = some q' → q = emptyChain.init :=
  emptyChain_sweep

/-- **Section 4.2, the nullable pattern**. For `a*` the only state consuming `a` is `q₀`, so the
test without the re-entrancy condition admits `a`; splitting `aa` between its symbols yields two
tokens where the serial scan yields one; and Definition 2 rejects `a`. -/
theorem section_4_2_nullable :
    (∀ q, star.Live q → star.LiveDefined q a → q = star.init) ∧
      (star.tok [a, a] = [(1, 2)] ∧ star.tok [a] ++ star.tok [a] = [(1, 1), (1, 1)]) ∧
      ¬ star.Certified a :=
  ⟨star_naive, star_split, star_not_certified_a⟩

/-- **Section 4.2, the cyclic pattern**. For `(ab)*c` no self-loop exists and the only state
consuming `c` is `q₀`, so a self-loop test would certify `c`; the input `abc` is one token, which a
split before `c` cuts; and Definition 2 rejects `c`. -/
theorem section_4_2_cyclic :
    ((∀ q s, cycle.step q s ≠ some q) ∧ ∀ q, (cycle.step q c).isSome = true → q = cycle.init) ∧
      (cycle.tok [a, b, c] = [(1, 3)] ∧ cycle.tok [a, b] ++ cycle.tok [c] = [(1, 1)]) ∧
      ¬ cycle.Certified c :=
  ⟨cycle_self_loop_test, cycle_split, cycle_not_certified_c⟩

/-! ## Section 5: Certification modulo discarded tokens -/

section Modulo

variable (I : τ → Prop)

/-- **Section 5, the tokens still reachable**. `τ(q) ∈ T(q)` whenever `τ(q)` is defined, where
`T(q)` is the set of `τ(p)` over the states `p = (δ⁺)*(q, v)`. -/
theorem section_5_tokens (q : σ) :
    (∀ t, A.Tokens q t ↔ ∃ v p, A.LiveRun q v p ∧ A.accept p = some t) ∧
      ∀ t, A.accept q = some t → A.Tokens q t :=
  ⟨fun _ ↦ Iff.rfl, fun _ h ↦ tokens_self h⟩

/-- **Section 5, being discarded is not sufficient**. Cutting the line comment `//ab` between its
last two symbols leaves `//a`, a comment, which is discarded, and `b`, an identifier, which is not;
the letter is not safe modulo the comment kind and neither local test admits it. -/
theorem section_5_comment :
    comment.tok [.slash, .slash, .a, .b] = [(.D, 4)] ∧
      comment.tok [.slash, .slash, .a] = [(.D, 3)] ∧
      comment.tok [.b] = [(.K, 1)] ∧ ¬ comment.SafeMod Disc .b ∧ ¬ comment.CertifiedCo Disc .b ∧
      ¬ comment.CertifiedMod Disc .b :=
  comment_cut

/-- **Definition 3** (Certified modulo `I`). `b` is certified modulo `I` if every `q ∈ Q⁺` with
`δ⁺(q, b)` defined satisfies `A(q)`, that `q = q₀` and `q₀` is not re-entrant, or `C(q)`: `τ(q)` is
defined, `δ⁺(q₀, b)` is defined and equal to `δ⁺(q, b)`, and `T(q) ⊆ I`. -/
theorem definition_3 (b : α) :
    A.CertifiedMod I b ↔
      ∀ q, A.Live q → (∃ q', A.step q b = some q' ∧ A.Live q') →
        (q = A.init ∧ ¬ A.ReEntrant) ∨
          ((∃ t, A.accept q = some t) ∧
            (∃ p, A.Live p ∧ A.step A.init b = some p ∧ A.step q b = some p) ∧
            ∀ t, A.Tokens q t → I t) :=
  Iff.rfl

/-- **Definition 3, a discarded nullable token**. For the discarded token `a*` the initial state is
re-entrant and `A(q₀)` fails, yet `C(q₀)` holds and `a` is certified modulo `I`; cutting `aa`
replaces one discarded token by two, which `π_I` deletes either way. -/
theorem definition_3_star :
    ¬ star.ExactAlt () ∧ star.RelaxedAlt (fun t ↦ t = 1) a () ∧
      star.CertifiedMod (fun t ↦ t = 1) a ∧
      kept (fun t ↦ t = 1) (star.tok [a, a]) = [] ∧
        kept (fun t ↦ t = 1) (star.tok [a] ++ star.tok [a]) = [] :=
  star_certifiedMod

/-- **Definition 3, the empty discarded set**. Setting `I = ∅` recovers Definition 2 exactly. -/
theorem definition_3_empty (b : α) : A.CertifiedMod (fun _ ↦ False) b ↔ A.Certified b :=
  certifiedMod_empty_iff

/-- **Theorem 3** (Split invariance modulo `I`). Let `w` be completely tokenizable and let
`0 = c₀ < c₁ < ⋯ < c_m = |w|` be offsets such that each interior `c_j` holds a symbol certified
modulo `I`. Then `π_I(tok(w))` is `π_I` of the concatenation of the `tok(w[c_j, c_{j+1}))`, and
every slice is completely tokenizable. -/
theorem theorem_3 [DecidablePred I] {w : List α} (hw : A.Complete w) {cs : List ℕ}
    (hsorted : cs.Pairwise (· < ·)) (hfirst : cs.head? = some 0)
    (hlast : cs.getLast? = some w.length)
    (hcert : ∀ c ∈ cs.tail.dropLast, ∃ b, w[c]? = some b ∧ A.CertifiedMod I b) :
    kept I (A.tok w) = kept I ((slices w cs).map A.tok).flatten ∧ ∀ y ∈ slices w cs, A.Complete y :=
  split_invariance_safe hw ⟨hsorted, hfirst, hlast⟩ fun c hc ↦
    (hcert c hc).imp fun _ h ↦ ⟨h.1, h.2.safeMod⟩

/-- **Theorem 3, certified is safe**. Every symbol certified modulo `I` is safe modulo `I` in the
sense of Definition 5. -/
theorem theorem_3_safe [DecidablePred I] {b : α} (hb : A.CertifiedMod I b) : A.SafeMod I b :=
  hb.safeMod

/-- **Proposition 2** (Useful certificates modulo `I`). A symbol no live state consumes is certified
modulo `I` for every `I` and occurs in no completely tokenizable input, and a symbol certified
modulo `I` is non-vacuous exactly when `δ⁺(q₀, b)` is defined. -/
theorem proposition_2 (b : α) :
    ((∀ q, A.Live q → ¬ A.LiveDefined q b) →
      (∀ J : τ → Prop, A.CertifiedMod J b) ∧ ∀ w, A.Complete w → b ∉ w) ∧
      (A.CertifiedMod I b → ((∃ q, A.Live q ∧ A.LiveDefined q b) ↔ A.LiveDefined A.init b)) :=
  ⟨fun h ↦ ⟨Vacuous.certifiedMod h, fun _ hw ↦ Vacuous.not_mem h hw⟩, CertifiedMod.not_vacuous_iff⟩

/-- **Proposition 3** (Strict extension). Every certified symbol is certified modulo `I` for every
`I`, and the converse fails: for identifiers, punctuation and a whitespace run over space and
newline, with the whitespace token discarded, newline is not certified and is certified modulo `I`.
-/
theorem proposition_3 :
    (∀ (b : α) (J : τ → Prop), A.Certified b → A.CertifiedMod J b) ∧
      ¬ whitespace.Certified .nl ∧ whitespace.CertifiedMod (fun t ↦ t = .D) .nl :=
  ⟨fun _ J h ↦ h.certifiedMod J, whitespace_not_certified, whitespace_certifiedMod⟩

/-- **Section 5.1, the equivalence**. `p ≡_I r` when for every `z` the states reached from `p` and
from `r` on `z` in `A⁺` completed with a sink carry the same observation: reject where `τ` is
undefined, as at the sink, discard where `τ(q) ∈ I`, and `keep(τ(q))` otherwise. -/
theorem section_5_1_equivalence [DecidablePred I] (p r : σ) :
    (A.EquivMod I p r ↔ ∀ z o,
      ((∃ s, A.LiveRun p z s ∧ A.obs I s = o) ∨ ((∀ s, ¬ A.LiveRun p z s) ∧ o = .reject)) ↔
        ((∃ s, A.LiveRun r z s ∧ A.obs I s = o) ∨ ((∀ s, ¬ A.LiveRun r z s) ∧ o = .reject))) ∧
      ∀ q, (A.obs I q = .reject ↔ A.accept q = none) ∧
        (∀ t, A.accept q = some t → I t → A.obs I q = .discard) ∧
        ∀ t, A.accept q = some t → ¬ I t → A.obs I q = .keep t :=
  ⟨Iff.rfl, fun _ ↦
    ⟨obs_eq_reject, fun _ h hI ↦ by simp [obs, h, hI], fun _ h hI ↦ by simp [obs, h, hI]⟩⟩

/-- **Definition 4** (Certified modulo `I`, coalesced). `b` is certified modulo `I` under the
coalesced test if every `q ∈ Q⁺` with `δ⁺(q, b)` defined satisfies `A(q)` or `C'(q)`: `τ(q) ∈ I`,
`δ⁺(q₀, b)` is defined and `δ⁺(q₀, b) ≡_I δ⁺(q, b)`, and `T(δ⁺(q, b)) ⊆ I`. -/
theorem definition_4 [DecidablePred I] (b : α) :
    A.CertifiedCo I b ↔
      ∀ q, A.Live q → (∃ q', A.step q b = some q' ∧ A.Live q') →
        (q = A.init ∧ ¬ A.ReEntrant) ∨
          ((∃ t, A.accept q = some t ∧ I t) ∧
            (∃ p₀ p, A.Live p₀ ∧ A.step A.init b = some p₀ ∧ A.Live p ∧ A.step q b = some p ∧
              A.EquivMod I p₀ p) ∧
            ∀ p, A.step q b = some p → ∀ t, A.Tokens p t → I t) :=
  Iff.rfl

/-- **Theorem 4** (Soundness of the coalesced test). Theorem 3 holds with Definition 4 in place of
Definition 3: the images under `π_I` coincide, every slice is completely tokenizable, and every
symbol the coalesced test admits is safe modulo `I`. -/
theorem theorem_4 [DecidablePred I] :
    (∀ {w : List α}, A.Complete w → ∀ {cs : List ℕ}, cs.Pairwise (· < ·) → cs.head? = some 0 →
      cs.getLast? = some w.length →
        (∀ c ∈ cs.tail.dropLast, ∃ b, w[c]? = some b ∧ A.CertifiedCo I b) →
        kept I (A.tok w) = kept I ((slices w cs).map A.tok).flatten ∧
          ∀ y ∈ slices w cs, A.Complete y) ∧
      ∀ b, A.CertifiedCo I b → A.SafeMod I b :=
  ⟨fun hw _ hsorted hfirst hlast hcert ↦
    split_invariance_safe hw ⟨hsorted, hfirst, hlast⟩ fun c hc ↦
    (hcert c hc).imp fun _ h ↦ ⟨h.1, h.2.safeMod⟩, fun _ h ↦ h.safeMod⟩

/-- **Theorem 4, useful certificates**. Proposition 2 holds with Definition 4 in place of Definition
3. -/
theorem theorem_4_useful [DecidablePred I] (b : α) :
    ((∀ q, A.Live q → ¬ A.LiveDefined q b) → A.CertifiedCo I b ∧ ∀ w, A.Complete w → b ∉ w) ∧
      (A.CertifiedCo I b → ((∃ q, A.Live q ∧ A.LiveDefined q b) ↔ A.LiveDefined A.init b)) :=
  ⟨fun h ↦ ⟨Vacuous.certifiedCo h, fun _ hw ↦ Vacuous.not_mem h hw⟩, CertifiedCo.not_vacuous_iff⟩

/-- **Proposition 4** (Strictly stronger, and still incomplete). Every symbol certified by
Definition 3 is certified by Definition 4. The converse fails, once for each of the two changes:
over `a`, `ab` of a discarded kind `D`, `b` of a second discarded kind `E` and a kept `k`, and over
`a`, `b`, `c`, `ab` of one discarded kind and a kept `ac`, Definition 4 admits `b` and Definition 3
refuses it. And over `a`, `b`, `c`, `abc` of one discarded kind and kept `k`, `kk`, the symbol `b`
is safe modulo `I` at every occurrence and Definition 4 refuses it. -/
theorem proposition_4 [DecidablePred I] :
    (∀ b, A.CertifiedMod I b → A.CertifiedCo I b) ∧
      (twoKinds.CertifiedCo Disc .b ∧ ¬ twoKinds.CertifiedMod Disc .b) ∧
      (keptAfter.CertifiedCo Disc .b ∧ ¬ keptAfter.CertifiedMod Disc .b) ∧
      (rejoin.SafeMod Disc .b ∧ ¬ rejoin.CertifiedCo Disc .b ∧ ¬ rejoin.CertifiedMod Disc .b) :=
  ⟨fun _ h ↦
    h.certifiedCo, ⟨twoKinds_co, twoKinds_not_mod⟩, ⟨keptAfter_co, keptAfter_not_mod.2.2.2⟩,
    rejoin_safe, rejoin_not_co, fun h ↦ rejoin_not_co h.certifiedCo⟩

/-- **Proposition 4, the two changes located**. In the first token set the states past the cut are
distinct and equivalent; in the second, clauses 1 and 2 of Definition 3 hold after `a` and only its
clause 3 fails. -/
theorem proposition_4_changes :
    (twoKinds.EquivMod Disc .b .ab ∧ P₁.b ≠ P₁.ab) ∧
      ((∃ t, keptAfter.accept .a = some t) ∧
        keptAfter.step keptAfter.init .b = keptAfter.step .a .b ∧
        keptAfter.Tokens .a .K) :=
  ⟨twoKinds_equiv, keptAfter_not_mod.1, keptAfter_not_mod.2.1, keptAfter_not_mod.2.2.1⟩

/-- **Definition 5** (Safe modulo `I`). `b` is safe modulo `I` if for every completely tokenizable
`w` and every offset `0 < c < |w|` with `w_c = b`, both `w[0, c)` and `w[c, |w|)` are completely
tokenizable and `π_I(tok(w)) = π_I(tok(w[0, c))) · π_I(tok(w[c, |w|)))`. -/
theorem definition_5 [DecidablePred I] (b : α) :
    A.SafeMod I b ↔
      ∀ w, A.Complete w → ∀ c, 0 < c → c < w.length → w[c]? = some b →
        A.Complete (w.take c) ∧ A.Complete (w.drop c) ∧
          (A.tok w).filter (fun p ↦ decide (¬ I p.1)) =
            (A.tok (w.take c)).filter (fun p ↦ decide (¬ I p.1)) ++
              (A.tok (w.drop c)).filter (fun p ↦ decide (¬ I p.1)) :=
  Iff.rfl

/-- **Definition 5, the chunk-completeness clause**. Over the single discarded token `ab`, cutting
`ab` before `b` leaves two empty kept streams and two chunks neither of which tokenizes. -/
theorem definition_5_clause :
    single.Complete [.a, .b] ∧ ¬ single.Complete [.a] ∧ ¬ single.Complete [.b] ∧
      kept Disc (single.tok [.a, .b]) = kept Disc (single.tok [.a]) ++ kept Disc (single.tok [.b]) ∧
      ¬ single.SafeMod Disc .b :=
  single_cut

/-- **Definition 5, one cut is enough**. The conclusion of Theorem 3 follows for any partition at
safe symbols. -/
theorem definition_5_partition [DecidablePred I] {w : List α} (hw : A.Complete w) {cs : List ℕ}
    (hsorted : cs.Pairwise (· < ·)) (hfirst : cs.head? = some 0)
    (hlast : cs.getLast? = some w.length)
    (hsafe : ∀ c ∈ cs.tail.dropLast, ∃ b, w[c]? = some b ∧ A.SafeMod I b) :
    kept I (A.tok w) = kept I ((slices w cs).map A.tok).flatten ∧ ∀ y ∈ slices w cs, A.Complete y :=
  split_invariance_safe hw ⟨hsorted, hfirst, hlast⟩ hsafe

/-- **Section 5.2, per-token testing is not enough**. Over discarded `a`, `ab`, `b`, `bc` and kept
`c`, the input `abc` scans as `ab` then `c`, while the chunks `a` and `bc` are both discarded and
both complete, so a kept token vanishes and `b` is not safe. Each token that contains `b` can be cut
there on its own: `ab` into the discarded `a` and `b`, while `b` and `bc` begin with it. -/
theorem section_5_2_per_token :
    (perToken.tok [.a, .b, .c] = [(.D, 2), (.K, 1)] ∧ perToken.tok [.a] = [(.D, 1)] ∧
      perToken.tok [.b, .c] = [(.D, 2)] ∧ perToken.tok [.b] = [(.D, 1)]) ∧
        perToken.tok [.a, .b] = [(.D, 2)] ∧
      ¬ perToken.SafeMod Disc .b :=
  ⟨perToken_scans, by decide, perToken_not_safe⟩

/-- **Section 5.2, the kept token moves**. Over discarded `a`, `ab`, `b`, `d` and kept `bc`, `cd` of
one kind, every cut before `b` is safe, although on `abcd` the kept token moves from `cd` at offset
two to `bc` at offset one. Both local tests refuse `b`, the two states past the cut being neither
equal nor equivalent. -/
theorem section_5_2_token_moves :
    moves.SafeMod Disc .b ∧
      (moves.tok [.a, .b, .c, .d] = [(.D, 2), (.K, 2)] ∧ moves.tok [.a] = [(.D, 1)] ∧
        moves.tok [.b, .c, .d] = [(.K, 2), (.D, 1)]) ∧
      ¬ moves.EquivMod Disc .b .ab ∧ ¬ moves.CertifiedCo Disc .b ∧ ¬ moves.CertifiedMod Disc .b :=
  ⟨moves_safe, moves_scans, moves_not_co⟩

/-! ### Section 5.2: the automata of the exact decision -/

/-- **Lemma 4** (Complete scans). Let `S` have states `(O, q)` with `O` a set of states of `Q⁺` and
`q` in `Q⁺` or fresh, initial state `(∅, fresh)` and final states those with `q` fresh; on `a`, with
`O'` the images of `O` under `δ⁺`, there is no transition if some member of `O'` accepts, and
otherwise, for `q' = δ⁺(p, a)` with `p = q₀` when `q` is fresh and `p = q` when not, the successors
are `(O', q')` and, when `τ(q')` is defined, `(O' ∪ {q'}, fresh)`. Then `S` accepts exactly the
completely tokenizable words, and the positions at which an accepting run moves to fresh are exactly
the positive token boundaries of the scan. -/
theorem lemma_4 (w : List α) :
    (∀ s a s', A.SStep s a s' ↔
      (∀ r, (∃ o ∈ s.1, A.step o a = some r ∧ A.Live r) → ¬ A.Accepting r) ∧
        ∃ q', A.step (s.2.getD A.init) a = some q' ∧ A.Live q' ∧
          (s' = ({r | ∃ o ∈ s.1, A.step o a = some r ∧ A.Live r}, some q') ∨
            A.Accepting q' ∧
              s' = (insert q' {r | ∃ o ∈ s.1, A.step o a = some r ∧ A.Live r}, none))) ∧
      ((∃ tr O, A.SPath (∅, none) w tr (O, none)) ↔ A.Complete w) ∧
      ∀ tr O, A.SPath (∅, none) w tr (O, none) →
        ∀ i, 0 < i → ((∃ O', tr[i - 1]? = some (O', none)) ↔ A.Boundary w i) :=
  ⟨fun _ _ _ ↦ Iff.rfl, (complete_scans A w).1, (complete_scans A w).2⟩

/-- **Lemma 4, the rejected guess**. Over the tokens `a`, `ab` and `b`, guessing that `ab` scans as
`a` then `b` commits `a`; the path of `a` accepts again at the next symbol, so the guess has no
transition, and the run that stays inside the token accepts `ab`. -/
theorem lemma_4_example :
    AB.aut.SStep (∅, none) a (insert .qa (AB.aut.oblStep ∅ a), none) ∧
      (∀ s', ¬ AB.aut.SStep (insert .qa (AB.aut.oblStep ∅ a), none) b s') ∧
      AB.aut.SAccepts [a, b] ∧ ¬ AB.aut.SAccepts [c] :=
  ⟨AB.commit_a, AB.guess_rejected, AB.accepts_ab, AB.rejects_c.1⟩

/-- **Lemma 5** (Failed scans). The automaton `F`, which has the states of `S`, none of them final,
and the final failure states `(O, q, fail)` entered from a fresh state, accepts exactly the words
the scanner does not tokenize completely. -/
theorem lemma_5 (w : List α) :
    (∃ tr O q, A.FPath (.scan (∅, none)) w tr (.fail O q)) ↔ A.con w < w.length :=
  failed_scans A w

/-- **Lemma 5, accepted and rejected words**. Over the tokens `a`, `ab` and `b`, the automaton `F`
accepts `c` and `ac` and rejects `ab`, `ba` and the empty word. -/
theorem lemma_5_example :
    AB.aut.FAccepts [c] ∧ AB.aut.FAccepts [a, c] ∧
      ¬ AB.aut.FAccepts [a, b] ∧ ¬ AB.aut.FAccepts [b, a] ∧
      ¬ AB.aut.FAccepts [] :=
  AB.accepts_and_rejects

/-- **Lemma 6** (Chunk completeness). On the marked inputs `u # v` with `u` nonempty and `v`
beginning with `b`, the product `P_L` accepts exactly when `u v` is completely tokenizable and `u`
is not, and `P_R` exactly when `u v` is and `v` is not. Hence both chunks of every cut before `b`
are completely tokenizable if and only if both products are empty. -/
theorem lemma_6 (b : α) :
    (∀ u v, u ≠ [] → v.head? = some b →
      (A.PLAccepts b (marked u v) ↔ A.Complete (u ++ v) ∧ ¬ A.Complete u) ∧
      (A.PRAccepts b (marked u v) ↔ A.Complete (u ++ v) ∧ ¬ A.Complete v)) ∧
    ((∀ w, A.Complete w → ∀ c, 0 < c → c < w.length → w[c]? = some b →
        A.Complete (w.take c) ∧ A.Complete (w.drop c)) ↔
      (∀ m, ¬ A.PLAccepts b m) ∧ ∀ m, ¬ A.PRAccepts b m) :=
  chunk_completeness A b

/-- **Section 5.2, the code**. Encoding a kept token `(t, ℓ)` as `z^ℓ K_t` is injective on streams,
so equality of codes is equality of the images under `π_I`, lengths included. -/
theorem section_5_2_code [DecidablePred I] :
    Function.Injective (code : List (τ × ℕ) → List (Out τ)) ∧
      ∀ ts ts' : List (τ × ℕ), code (kept I ts) = code (kept I ts') ↔ kept I ts = kept I ts' :=
  ⟨code_injective, fun _ _ ↦ code_injective.eq_iff⟩

/-- **Lemma 7** (Kept output). The automaton `S_out`, which runs `S` with a guess of keep or discard
for the current token, emits `z` on every symbol of a token guessed kept, and checks the guess and
emits `K_t` at the token's end, has an accepting run on `w` exactly when `w` is completely
tokenizable, and every accepting run emits `code(π_I(tok(w)))`. -/
theorem lemma_7 [DecidablePred I] (w : List α) :
    ((∃ ls O, A.OutPath I (∅, none) w ls (O, none)) ↔ A.Complete w) ∧
      ∀ ls O, A.OutPath I (∅, none) w ls (O, none) → ls.flatten = code (kept I (A.tok w)) :=
  kept_output A I w

/-- **Theorem 5, the three products**. `b` is safe modulo `I` exactly when the products `P_L` and
`P_R` are empty and every accepting path of `P_O` has equal outputs `h` and `g`. -/
theorem theorem_5_products [DecidablePred I] (b : α) :
    A.SafeMod I b ↔
      (∀ m, ¬ A.PLAccepts b m) ∧ (∀ m, ¬ A.PRAccepts b m) ∧
        ∀ m ls, A.POPath I b m ls → (ls.map Prod.fst).flatten = (ls.map Prod.snd).flatten :=
  safeMod_iff_products A I b

/-- **Theorem 5, the products on two token sets**. Over `a`, `ab`, `b` with `b` discarded the
products `P_L` and `P_R` reject `a # b` and `P_O` has an accepting path with unequal outputs, so `b`
is not safe; over the single token `ab` both `P_L` and `P_R` accept `a # b`. -/
theorem theorem_5_example :
    (¬ AB.aut.PLAccepts b (marked [a] [b]) ∧ ¬ AB.aut.PRAccepts b (marked [a] [b])) ∧
      (∃ ls, AB.aut.POPath AB.Disc b (marked [a] [b]) ls ∧
        (ls.map Prod.fst).flatten = [.z, .z, .K 2] ∧
        (ls.map Prod.snd).flatten = [.z, .K 1]) ∧
      ¬ AB.aut.SafeMod AB.Disc b ∧
      (Single.aut.PLAccepts b (marked [a] [b]) ∧ Single.aut.PRAccepts b (marked [a] [b])) :=
  ⟨AB.products_reject, AB.po_unequal, AB.not_safe_b, Single.products_accept⟩

/-- **Lemma 8** (Output equality on a finite graph). Let `G` be a directed multigraph with `N`
vertices, an initial vertex, final vertices and two words `h(e)`, `g(e)` on every edge. Choose a
path `α_q` from the initial vertex to every vertex `q` on an accepting path, the empty path at the
initial vertex, and let `d_q` be `h(α_q)⁻¹ g(α_q)` in the free group. Every accepting path has
`h = g` exactly when (E) `d_q = h(e)⁻¹ d_p g(e)` on every retained edge `e` from `p` to `q` and (F)
`d_q = 1` at every retained final `q`. When some accepting path has `h ≠ g`, one of at most `2N - 1`
edges exists. -/
theorem lemma_8 {V : Type u} {E : Type v} {γ : Type w} [Fintype V] (G : OutGraph V E γ) :
    (∀ α : V → List E, (∀ q, G.Retained q → G.IsPath G.init (α q) q) → α G.init = [] →
      ((∀ es, G.Accepting es → G.hw es = G.gw es) ↔
        (∀ e, G.Retained (G.src e) → G.Retained (G.dst e) →
          G.delay (α (G.dst e)) = (toFG (G.h e))⁻¹ * G.delay (α (G.src e)) * toFG (G.g e)) ∧
        ∀ q, G.Retained q → G.Final q → G.delay (α q) = 1)) ∧
    ((∃ es, G.Accepting es ∧ G.hw es ≠ G.gw es) →
      ∃ es, G.Accepting es ∧ G.hw es ≠ G.gw es ∧ es.length ≤ 2 * Fintype.card V - 1) :=
  OutGraph.output_equality G

/-- **Lemma 8, two graphs**. One edge with outputs `a` and `b` is an accepting path with unequal
outputs; two edges in a row with outputs `a`, empty and then empty, `a` have equal outputs on every
accepting path although the delay at the middle vertex is not trivial. -/
theorem lemma_8_example :
    (OutGraph.unequal.Accepting [()] ∧ OutGraph.unequal.hw [()] ≠ OutGraph.unequal.gw [()]) ∧
      (∀ es, OutGraph.delayed.Accepting es → OutGraph.delayed.hw es = OutGraph.delayed.gw es) ∧
      OutGraph.delayed.delay (OutGraph.delayedPaths 1) ≠ 1 :=
  ⟨OutGraph.unequal_path, OutGraph.delayed_equal⟩

/-! ### Theorem 6: the reduction from intersection non-emptiness -/

section Reduction

variable {m : ℕ} {Q : Fin m → Type u} (D : ∀ i, Reduction.DFA (Q i))

/-- The map `φ` on words over the six symbols. -/
local notation "φ" z:max => List.flatMap Coding.code z

/-- **Theorem 6, the reduction with two kinds**. For complete automata `A₁, …, A_m` over `{0, 1}`,
in the token automaton over the six symbols `0`, `1`, `x`, `$`, `[`, `#` with the kept kind `K` and
the discarded kind `D`, every input is completely tokenizable when `m ≥ 1`, and `#` is safe modulo
`{D}` exactly when no word is accepted by every `Aᵢ`. -/
theorem theorem_6_two_kinds :
    (0 < m → ∀ w, (Reduction.twoKind D).Complete w) ∧
      ((Reduction.twoKind D).SafeMod (· = Reduction.Kind.D) .hash ↔ ¬ ∃ y, ∀ i, (D i).Accepts y) :=
  ⟨Reduction.twoKind_complete D, Reduction.twoKind_safeMod_iff D⟩

/-- **Theorem 6, the witness with two kinds**. If `y` is accepted by every `Aᵢ`, the wrapper
`[ # xᵐ y $` is one completely tokenizable with `#` at the cut `1` and has the empty kept stream;
the left chunk `[` has the empty kept stream and the right chunk `# xᵐ y $` has the kept stream
`(K, 1)`. -/
theorem theorem_6_two_kinds_witness {y : List Bool} (hy : ∀ i, (D i).Accepts y) :
    (Reduction.twoKind D).Complete (Reduction.wrapper m y) ∧
      (Reduction.wrapper m y)[1]? = some .hash ∧
      (Reduction.wrapper m y).take 1 = [.lb] ∧
        (Reduction.wrapper m y).drop 1 = Reduction.chunk m y ∧
      kept (· = Reduction.Kind.D) ((Reduction.twoKind D).tok (Reduction.wrapper m y)) = [] ∧
      kept (· = Reduction.Kind.D) ((Reduction.twoKind D).tok [.lb]) = [] ∧
      kept (· = Reduction.Kind.D) ((Reduction.twoKind D).tok (Reduction.chunk m y)) = [(.K, 1)] :=
  Reduction.twoKind_witness D hy

/-- **Theorem 6, the reduction with a single kind**. With the token `$` removed and the single kind
discarded, `#` is safe modulo `I = T` exactly when no word is accepted by every `Aᵢ`; if `y` is
accepted by every `Aᵢ`, the wrapper is completely tokenizable and its right chunk at the cut `1` is
not; and not every input is completely tokenizable. -/
theorem theorem_6_single_kind :
    ((Reduction.oneKind D).SafeMod (fun _ ↦ True) .hash ↔ ¬ ∃ y, ∀ i, (D i).Accepts y) ∧
      (∀ y, (∀ i, (D i).Accepts y) →
        (Reduction.oneKind D).Complete (Reduction.wrapper m y) ∧
          (Reduction.wrapper m y)[1]? = some .hash ∧
          (Reduction.wrapper m y).drop 1 = Reduction.chunk m y ∧
          ¬ (Reduction.oneKind D).Complete (Reduction.chunk m y)) ∧
      ¬ (Reduction.oneKind D).Complete [.dollar] :=
  ⟨Reduction.oneKind_safeMod_iff D, fun _ hy ↦
    Reduction.oneKind_witness D hy, Reduction.oneKind_not_complete D⟩

/-- **Theorem 6, the state count**. The automaton with two kinds has `|Q₁| + ⋯ + |Q_m| + 2m + 6`
states. -/
theorem theorem_6_state_count [∀ i, Fintype (Q i)] [Fintype (Reduction.St Q true)] :
    Fintype.card (Reduction.St Q true) = (∑ i, Fintype.card (Q i)) + 2 * m + 6 :=
  Reduction.card_st_two Q

/-- **Theorem 6, the coded automaton with two kinds**. Over the three symbols `0`, `1`, `#`, with
`$` coded as `1` and `0`, `1`, `x`, `[` as `000`, `001`, `010`, `011`, every input is completely
tokenizable, and for `m ≥ 1` the symbol `#` is safe modulo `{D}` exactly when no word is accepted by
every `Aᵢ`. -/
theorem theorem_6_coded_two_kinds :
    (∀ w, (Coding.codedTwo D).Complete w) ∧
      (0 < m → ((Coding.codedTwo D).SafeMod (· = Reduction.Kind.D) .hash ↔
        ¬ ∃ y, ∀ i, (D i).Accepts y)) :=
  ⟨Coding.codedTwo_complete D, Coding.codedTwo_safeMod_iff D⟩

/-- **Theorem 6, the coded witness with two kinds**. If `y` is accepted by every `Aᵢ`, the coded
wrapper is completely tokenizable with `#` at the cut `3` and has the empty kept stream; the left
chunk `011` has the empty kept stream and the right chunk has the kept stream `(K, 1)`. -/
theorem theorem_6_coded_witness (hm : 0 < m) {y : List Bool} (hy : ∀ i, (D i).Accepts y) :
    (Coding.codedTwo D).Complete (φ (Reduction.wrapper m y)) ∧
      (φ (Reduction.wrapper m y))[3]? = some Coding.Tri.hash ∧
      (φ (Reduction.wrapper m y)).take 3 = [.zero, .one, .one] ∧
      (φ (Reduction.wrapper m y)).drop 3 = φ (Reduction.chunk m y) ∧
      kept (· = Reduction.Kind.D) ((Coding.codedTwo D).tok (φ (Reduction.wrapper m y))) = [] ∧
      kept (· = Reduction.Kind.D) ((Coding.codedTwo D).tok [.zero, .one, .one]) = [] ∧
      kept (· = Reduction.Kind.D) ((Coding.codedTwo D).tok (φ (Reduction.chunk m y))) = [(.K, 1)] :=
  Coding.codedTwo_witness D hm hy

/-- **Theorem 6, the coded automaton with a single kind**. Over three symbols with the single kind,
which is discarded, for `m ≥ 1` the symbol `#` is safe modulo `I = T` exactly when no word is
accepted by every `Aᵢ`; if `y` is accepted by every `Aᵢ` the coded wrapper is completely tokenizable
and its right chunk at the cut `3` is not; and the symbol `1` is no token. -/
theorem theorem_6_coded_single_kind (hm : 0 < m) :
    ((Coding.codedOne D).SafeMod (fun _ ↦ True) .hash ↔ ¬ ∃ y, ∀ i, (D i).Accepts y) ∧
      (∀ y, (∀ i, (D i).Accepts y) →
        (Coding.codedOne D).Complete (φ (Reduction.wrapper m y)) ∧
          (φ (Reduction.wrapper m y))[3]? = some Coding.Tri.hash ∧
          (φ (Reduction.wrapper m y)).drop 3 = φ (Reduction.chunk m y) ∧
          ¬ (Coding.codedOne D).Complete (φ (Reduction.chunk m y))) ∧
      ¬ (Coding.codedOne D).Complete [.one] :=
  ⟨Coding.codedOne_safeMod_iff D hm, fun _ hy ↦
    Coding.codedOne_witness D hm hy, Coding.codedOne_not_complete D⟩

/-- **Theorem 6, the tokens of the coded automaton**. The tokens of the coded automaton of either
automaton over six symbols are the images `φ(t)` of its tokens `t`, each with the kind of `t`, and
the single symbol `0` of the discarded kind. -/
theorem theorem_6_coded_tokens (u : List Coding.Tri) :
    (∀ t : Reduction.Kind,
      (∃ q', (Coding.codedTwo D).run (Coding.codedTwo D).init u = some q' ∧
          (Coding.codedTwo D).accept q' = some t) ↔
        (∃ z q, u = φ z ∧ (Reduction.twoKind D).run (Reduction.twoKind D).init z = some q ∧
          (Reduction.twoKind D).accept q = some t) ∨ (u = [.zero] ∧ t = .D)) ∧
      ((∃ q', (Coding.codedOne D).run (Coding.codedOne D).init u = some q' ∧
          (Coding.codedOne D).accept q' = some ()) ↔
        (∃ z q, u = φ z ∧ (Reduction.oneKind D).run (Reduction.oneKind D).init z = some q ∧
          (Reduction.oneKind D).accept q = some ()) ∨ u = [.zero]) :=
  ⟨fun t ↦ Coding.coded_token_iff (Reduction.twoKind D) .D
      (fun q a ↦ Reduction.step_ne_init D true q a)
      (by simp [Reduction.red, Reduction.step]) u t,
    (by simpa using Coding.coded_token_iff (Reduction.oneKind D) ()
          (fun q a ↦ Reduction.step_ne_init D false q a)
            (by simp [Reduction.red, Reduction.step]) u ())⟩

/-- **Theorem 6, the reduction on two families**. For the single one-state automaton that accepts
every word, `#` is not safe in any of the four automata; for the one that accepts none, it is safe
in all four. -/
theorem theorem_6_examples :
    (¬ (Reduction.twoKind (Reduction.trivialFamily true)).SafeMod (· = Reduction.Kind.D) .hash ∧
      (Reduction.twoKind (Reduction.trivialFamily false)).SafeMod (· = Reduction.Kind.D) .hash) ∧
      (¬ (Coding.codedTwo (Reduction.trivialFamily true)).SafeMod (· = Reduction.Kind.D) .hash ∧
        (Coding.codedTwo (Reduction.trivialFamily false)).SafeMod (· = Reduction.Kind.D) .hash) ∧
      (¬ (Reduction.oneKind (Reduction.trivialFamily true)).SafeMod (fun _ ↦ True) .hash ∧
        (Reduction.oneKind (Reduction.trivialFamily false)).SafeMod (fun _ ↦ True) .hash) ∧
      (¬ (Coding.codedOne (Reduction.trivialFamily true)).SafeMod (fun _ ↦ True) .hash ∧
        (Coding.codedOne (Reduction.trivialFamily false)).SafeMod (fun _ ↦ True) .hash) := by
  have hy : ∃ y, ∀ i : Fin 1, (Reduction.trivialFamily true i).Accepts y :=
    ⟨[], fun _ ↦ Reduction.trivialDFA_accepts []⟩
  have hn : ¬ ∃ y, ∀ i : Fin 1, (Reduction.trivialFamily false i).Accepts y :=
    fun ⟨y, hy⟩ ↦ Reduction.trivialDFA_rejects y (hy 0)
  exact ⟨⟨fun h ↦ (Reduction.twoKind_safeMod_iff _).1 h hy, (Reduction.twoKind_safeMod_iff _).2 hn⟩,
    ⟨fun h ↦ (Coding.codedTwo_safeMod_iff _ Nat.one_pos).1 h hy,
      (Coding.codedTwo_safeMod_iff _ Nat.one_pos).2 hn⟩,
    ⟨fun h ↦ (Reduction.oneKind_safeMod_iff _).1 h hy, (Reduction.oneKind_safeMod_iff _).2 hn⟩,
    ⟨fun h ↦ (Coding.codedOne_safeMod_iff _ Nat.one_pos).1 h hy,
      (Coding.codedOne_safeMod_iff _ Nat.one_pos).2 hn⟩⟩

end Reduction

/-! ### Propositions 5 and 6: the state counts -/

/-- **Proposition 5** (Complete and failed scans need exponentially many states). For every `k ≥ 1`
the token automaton over the three symbols `a`, `b`, `!` with the `k + 2` states `q₀`, `s₁, …, s_k`,
`h`, all of them live, is such that a deterministic automaton with `2^k + 2` states accepts its
completely tokenizable words, every nondeterministic automaton accepting them has at least `2^k + 2`
states, and the same holds for the words it does not tokenize completely. -/
theorem proposition_5 (k : ℕ) (hk : 1 ≤ k) :
    Fintype.card Exponential.Sym3 = 3 ∧ Fintype.card (Exponential.State k) = k + 2 ∧
      (∀ q, (Exponential.chain k).Live q) ∧
      Fintype.card (Exponential.Scan k) = 2 ^ k + 2 ∧
      (Exponential.completeDFA k).accepts = {w | (Exponential.chain k).Complete w} ∧
      (Exponential.failedDFA k).accepts = {w | ¬ (Exponential.chain k).Complete w} ∧
      (∀ (ρ : Type v) [Fintype ρ] (N : NFA Exponential.Sym3 ρ),
        N.accepts = {w | (Exponential.chain k).Complete w} → 2 ^ k + 2 ≤ Fintype.card ρ) ∧
      ∀ (ρ : Type v) [Fintype ρ] (N : NFA Exponential.Sym3 ρ),
        N.accepts = {w | ¬ (Exponential.chain k).Complete w} → 2 ^ k + 2 ≤ Fintype.card ρ :=
  Exponential.proposition_5 k hk

/-- **Proposition 5, the family at two**. For `k = 2` the scan of `aab!!` emits `aab!` and halts at
the last symbol, and the scan of `abab!!` emits `a`, `ba` and `b!!`. -/
theorem proposition_5_example :
    (Exponential.chain 2).tok [.a, .a, .b, .bang, .bang] = [((), 4)] ∧
      (Exponential.chain 2).tok [.a, .b, .a, .b, .bang, .bang] = [((), 1), ((), 2), ((), 3)] := by
  decide

/-- **Proposition 6** (A larger lower bound over five symbols). For every `n ≥ 3` there is a token
automaton with `n` states, all of them live, over five symbols such that every nondeterministic
automaton accepting its completely tokenizable words has at least `2^n` states, and every
nondeterministic automaton accepting the words it does not tokenize completely has at least
`3 · 2^(n-1) - 3`. -/
theorem proposition_6 (n : ℕ) (hn : 3 ≤ n) :
    ∃ (Q : Type) (_ : Fintype Q) (B : Automaton Five.Sym5 Q Unit),
      Fintype.card Five.Sym5 = 5 ∧ Fintype.card Q = n ∧ (∀ q, B.Live q) ∧
        (∀ (ρ : Type v) [Fintype ρ] (N : NFA Five.Sym5 ρ),
          N.accepts = {w | B.Complete w} → 2 ^ n ≤ Fintype.card ρ) ∧
        ∀ (ρ : Type v) [Fintype ρ] (N : NFA Five.Sym5 ρ),
          N.accepts = {w | ¬ B.Complete w} → 3 * 2 ^ (n - 1) - 3 ≤ Fintype.card ρ :=
  Five.proposition_6_exists n hn

/-- **Proposition 6, the automaton of the proof**. The automaton with the states `g` and
`p₀, …, p_{N-1}`, where `N = k + 2`, over `r`, `c`, `d`, `m`, `!` has `k + 3` states, all of them
live, and the two bounds hold for it. -/
theorem proposition_6_wheel (k : ℕ) :
    Fintype.card Five.Sym5 = 5 ∧ Fintype.card (Five.St k) = k + 3 ∧ (∀ q, (Five.wheel k).Live q) ∧
      (∀ (ρ : Type v) [Fintype ρ] (N : NFA Five.Sym5 ρ),
        N.accepts = {w | (Five.wheel k).Complete w} → 2 ^ (k + 3) ≤ Fintype.card ρ) ∧
      ∀ (ρ : Type v) [Fintype ρ] (N : NFA Five.Sym5 ρ),
        N.accepts = {w | ¬ (Five.wheel k).Complete w} → 3 * 2 ^ (k + 2) - 3 ≤ Fintype.card ρ :=
  Five.proposition_6 k

/-- **Proposition 6, an instance**. For `n = 3` the scan of `rrc` is one token and the scan of `c!`
emits `c` and halts. -/
theorem proposition_6_example :
    (Five.wheel 0).tok [.r, .r, .c] = [((), 3)] ∧ (Five.wheel 0).tok [.c, .bang] = [((), 1)] := by
  decide

/-!
### Section 5.2: the upper bounds after Proposition 6

Throughout, `n`, `f` and `r` are the numbers of live states, of live states that accept and of live
states that do not, and a state count is `Set.ncard` of the set of states some input reaches.
-/

/-- **Section 5.2, the reachable states of `S`**. In a reachable state `(O, q)` with `q` not fresh,
`q` is live and no obligation accepts, all being live; a reachable fresh state other than the
initial one is `(O' ∪ {q'}, fresh)` with `q'` its only accepting obligation. -/
theorem section_5_2_reachable_states_of_S :
    (∀ O q, (∃ w tr, A.SPath (∅, none) w tr (O, some q)) →
      A.Live q ∧ ∀ o ∈ O, A.Live o ∧ ¬ A.Accepting o) ∧
      ∀ X, (∃ w tr, A.SPath (∅, none) w tr (X, none)) → X ≠ ∅ →
        ∃ O' q', X = insert q' O' ∧ A.Live q' ∧ A.Accepting q' ∧
          ∀ o ∈ O', A.Live o ∧ ¬ A.Accepting o :=
  ⟨fun _ _ h ↦ SReachable.token h, fun _ h hne ↦ SReachable.fresh h hne⟩

/-- **Section 5.2, the size of `S`**. With `n` live states of which `f` accept and `r` do not,
`n = f + r` and `S` has at most `(n + f) 2^r + 1` reachable states. -/
theorem section_5_2_size_of_S [Finite σ] :
    {q | A.Live q}.ncard =
      {q | A.Live q ∧ A.Accepting q}.ncard + {q | A.Live q ∧ ¬ A.Accepting q}.ncard ∧
      {s | ∃ w tr, A.SPath (∅, none) w tr s}.ncard ≤
        ({q | A.Live q}.ncard + {q | A.Live q ∧ A.Accepting q}.ncard) *
          2 ^ {q | A.Live q ∧ ¬ A.Accepting q}.ncard + 1 :=
  ⟨A.liveCount_eq, A.ncard_sReachable_le⟩

/-- **Section 5.2, the size of `S`, an instance**. Over the tokens `a`, `ab` and `b` all four states
are live and three accept; exactly seven states of `S` are reachable, against the bound
`(4 + 3) · 2 + 1`. -/
theorem section_5_2_size_of_S_example :
    AB.aut.liveCount = 4 ∧ AB.aut.acceptCount = 3 ∧ AB.aut.restCount = 1 ∧
      {s | ∃ w tr, AB.aut.SPath (∅, none) w tr s} =
        {(∅, none), (∅, some .qa), ({.qa}, none), (∅, some .qb), ({.qb}, none),
          (∅, some .qab), ({.qab}, none)} ∧
      {s | ∃ w tr, AB.aut.SPath (∅, none) w tr s}.ncard = 7 :=
  ⟨AB.cards.1, AB.cards.2.1, AB.cards.2.2, AB.sReachable_eq, AB.ncard_sReachable.1⟩

/-- **Section 5.2, the size of `F`**. A reachable failure state `(O, q, fail)` has no accepting
obligation, and its `q` is `⊥` or a live state that does not accept; there are at most `(r + 1) 2^r`
of them, and `F` has at most `(2n + 1) 2^r + 1` reachable states. -/
theorem section_5_2_size_of_F [Finite σ] :
    (∀ O q, (∃ w tr, A.FPath (.scan (∅, none)) w tr (.fail O q)) →
        (∀ o ∈ O, A.Live o ∧ ¬ A.Accepting o) ∧ ∀ p, q = some p → A.Live p ∧ ¬ A.Accepting p) ∧
      {x | (∃ w tr, A.FPath (.scan (∅, none)) w tr x) ∧ ∃ O q, x = FState.fail O q}.ncard ≤
        ({q | A.Live q ∧ ¬ A.Accepting q}.ncard + 1) * 2 ^ {q | A.Live q ∧ ¬ A.Accepting q}.ncard ∧
      {x | ∃ w tr, A.FPath (.scan (∅, none)) w tr x}.ncard ≤
        (2 * {q | A.Live q}.ncard + 1) * 2 ^ {q | A.Live q ∧ ¬ A.Accepting q}.ncard + 1 :=
  ⟨fun _ _ h ↦ FReachable.fail h, A.ncard_fReachable_fail_le, A.ncard_fReachable_le⟩

/-- **Section 5.2, the smaller automaton for the complete scans**. Its states are an initial state
and the pairs `(O, q)`; `(O, q)` stands for the state `(O, q)` of `S` and, when `q` accepts, also
for `(O ∪ {q}, fresh)`. Its transitions are those of `S` from a state the source stands for into a
state `(O', q')` with `q' ∉ O'`, and the initial state and the pairs with an accepting `q` are
final. A state `(O, q)` of `S` with `q ∈ O` reaches no fresh state; the two states of a merged pair
have the same predecessors; and the automaton accepts exactly the completely tokenizable words. Its
reachable states other than the initial one are the reachable `(O, q)` of `S` with `q ∉ O`. -/
theorem section_5_2_smaller_complete :
    (∀ s, A.Stands none s ↔ s = (∅, none)) ∧
      (∀ O q s, A.Stands (some (O, q)) s ↔
        s = (O, some q) ∨ A.Accepting q ∧ s = (insert q O, none)) ∧
      (∀ m a m', A.MSStep m a m' ↔
        ∃ O' q', m' = some (O', q') ∧ q' ∉ O' ∧ ∃ s, A.Stands m s ∧ A.SStep s a (O', some q')) ∧
      (A.MSFinal none ∧ ∀ O q, A.MSFinal (some (O, q)) ↔ A.Accepting q) ∧
      (∀ O q w tr X, q ∈ O → ¬ A.SPath (O, some q) w tr (X, none)) ∧
      (∀ s a O' q', A.Accepting q' → (∀ o ∈ O', ¬ A.Accepting o) →
        (A.SStep s a (O', some q') ↔ A.SStep s a (insert q' O', none))) ∧
      (∀ w, (∃ tr m, A.MSPath none w tr m ∧ A.MSFinal m) ↔ A.Complete w) ∧
      ∀ O q, (∃ w tr, A.MSPath none w tr (some (O, q))) ↔
        (∃ w tr, A.SPath (∅, none) w tr (O, some q)) ∧ q ∉ O :=
  ⟨fun _ ↦ Iff.rfl, fun _ _ _ ↦ Iff.rfl, fun _ _ _ ↦ Iff.rfl, ⟨trivial, fun _ _ ↦ Iff.rfl⟩,
    fun _ _ _ _ _ hq ↦ SPath.not_fresh hq, fun _ _ _ _ hacc hO ↦ sstep_token_iff_fresh hacc hO,
    fun w ↦ merged_complete_scans A w, fun _ _ ↦ msReachable_some_iff⟩

/-- **Section 5.2, the smaller automaton for the complete scans, its size**. It has at most
`f 2^r + r 2^(r-1) + 1` reachable states, which is `(n + f) 2^(r-1) + 1` for `r ≥ 1` and `n + 1` for
`r = 0`. -/
theorem section_5_2_smaller_complete_size [Finite σ] :
    {m | ∃ w tr, A.MSPath none w tr m}.ncard ≤
        {q | A.Live q ∧ A.Accepting q}.ncard * 2 ^ {q | A.Live q ∧ ¬ A.Accepting q}.ncard +
          {q | A.Live q ∧ ¬ A.Accepting q}.ncard * 2 ^
            ({q | A.Live q ∧ ¬ A.Accepting q}.ncard - 1) + 1 ∧
      (1 ≤ {q | A.Live q ∧ ¬ A.Accepting q}.ncard →
        {m | ∃ w tr, A.MSPath none w tr m}.ncard ≤
          ({q | A.Live q}.ncard + {q | A.Live q ∧ A.Accepting q}.ncard) *
            2 ^ ({q | A.Live q ∧ ¬ A.Accepting q}.ncard - 1) + 1) ∧
      ({q | A.Live q ∧ ¬ A.Accepting q}.ncard = 0 →
        {m | ∃ w tr, A.MSPath none w tr m}.ncard ≤ {q | A.Live q}.ncard + 1) :=
  ⟨A.ncard_msReachable_le, A.ncard_msReachable_le', A.ncard_msReachable_le_of_restCount_eq_zero⟩

/-- **Section 5.2, the smaller automaton for the complete scans, an instance**. Over the tokens `a`,
`ab` and `b` it accepts `ab` and `ba`, rejects `c` and `ac`, and has exactly four reachable states.
-/
theorem section_5_2_smaller_complete_example :
    AB.aut.MSAccepts [.a, .b] ∧ AB.aut.MSAccepts [.b, .a] ∧ ¬ AB.aut.MSAccepts [.c] ∧
      ¬ AB.aut.MSAccepts [.a, .c] ∧ {m | AB.aut.MSReachable m}.ncard = 4 :=
  ⟨AB.ms_accepts_and_rejects.1, AB.ms_accepts_and_rejects.2.1, AB.ms_accepts_and_rejects.2.2.1,
    AB.ms_accepts_and_rejects.2.2.2, AB.ncard_msReachable.1⟩

/-- **Section 5.2, the smaller automaton for the failed scans**. With `P = O` when `q = ⊥` and
`P = O ∪ {q}` otherwise, a transition of `F` between failure states exists exactly when no
`δ⁺(p, a)` for `p ∈ P` accepts, and the set of its target is then the set of those `δ⁺(p, a)` that
are defined. The automaton that has the states of the smaller automaton for the complete scans and
one failure state for each `P`, entered as `F` enters failure, accepts exactly the words the scanner
does not tokenize completely. -/
theorem section_5_2_smaller_failed :
    (∀ O q O' q' a, A.FStep (.fail O q) a (.fail O' q') →
        (∀ r ∈ A.oblStep (pending O q) a, ¬ A.Accepting r) ∧
          pending O' q' = A.oblStep (pending O q) a) ∧
      (∀ O q a, (∀ r ∈ A.oblStep (pending O q) a, ¬ A.Accepting r) →
        ∃ O' q', A.FStep (.fail O q) a (.fail O' q')) ∧
      (∀ m a m', A.MFStep (.scan m) a (.scan m') ↔ A.MSStep m a m') ∧
      (∀ m a P, A.MFStep (.scan m) a (.fail P) ↔
        ∃ s O q, A.Stands m s ∧ A.FStep (.scan s) a (.fail O q) ∧ P = pending O q) ∧
      (∀ P a P', A.MFStep (.fail P) a (.fail P') ↔
        (∀ r ∈ A.oblStep P a, ¬ A.Accepting r) ∧ P' = A.oblStep P a) ∧
      (∀ P a m, ¬ A.MFStep (.fail P) a (.scan m)) ∧
      ∀ w, (∃ tr P, A.MFPath (.scan none) w tr (.fail P)) ↔ ¬ A.Complete w :=
  ⟨fun _ _ _ _ _ h ↦ h.pending_eq, fun _ _ _ h ↦ exists_fstep_of_pending h, fun _ _ _ ↦ Iff.rfl,
    fun _ _ _ ↦ Iff.rfl, fun _ _ _ ↦ Iff.rfl, fun _ _ _ h ↦ h, fun w ↦ merged_failed_scans A w⟩

/-- **Section 5.2, the smaller automaton for the failed scans, its size**. Its reachable failure
states are sets of live states that do not accept, so it has at most `f 2^r + r 2^(r-1) + 1 + 2^r`
reachable states, which is `(n + f + 2) 2^(r-1) + 1` for `r ≥ 1` and `n + 2` for `r = 0`. -/
theorem section_5_2_smaller_failed_size [Finite σ] :
    (∀ P, (∃ w tr, A.MFPath (.scan none) w tr (.fail P)) → ∀ p ∈ P, A.Live p ∧ ¬ A.Accepting p) ∧
      {x | ∃ w tr, A.MFPath (.scan none) w tr x}.ncard ≤
        {q | A.Live q ∧ A.Accepting q}.ncard * 2 ^ {q | A.Live q ∧ ¬ A.Accepting q}.ncard +
          {q | A.Live q ∧ ¬ A.Accepting q}.ncard * 2 ^
            ({q | A.Live q ∧ ¬ A.Accepting q}.ncard - 1) + 1 +
          2 ^ {q | A.Live q ∧ ¬ A.Accepting q}.ncard ∧
      (1 ≤ {q | A.Live q ∧ ¬ A.Accepting q}.ncard →
        {x | ∃ w tr, A.MFPath (.scan none) w tr x}.ncard ≤
          ({q | A.Live q}.ncard + {q | A.Live q ∧ A.Accepting q}.ncard + 2) *
            2 ^ ({q | A.Live q ∧ ¬ A.Accepting q}.ncard - 1) + 1) ∧
      ({q | A.Live q ∧ ¬ A.Accepting q}.ncard = 0 →
        {x | ∃ w tr, A.MFPath (.scan none) w tr x}.ncard ≤ {q | A.Live q}.ncard + 2) :=
  ⟨fun _ h ↦ MFReachable.fail h, A.ncard_mfReachable_le, A.ncard_mfReachable_le',
    A.ncard_mfReachable_le_of_restCount_eq_zero⟩

/-- **Section 5.2, the smaller automaton for the failed scans, an instance**. Over the tokens `a`,
`ab` and `b` it accepts `c` and `ac` and rejects `ab`, `ba` and the empty word. -/
theorem section_5_2_smaller_failed_example :
    AB.aut.MFAccepts [.c] ∧ AB.aut.MFAccepts [.a, .c] ∧ ¬ AB.aut.MFAccepts [.a, .b] ∧
      ¬ AB.aut.MFAccepts [.b, .a] ∧ ¬ AB.aut.MFAccepts [] :=
  AB.mf_accepts_and_rejects

/-- **Section 5.2, the bounds at `f = 1`**. A live state gives a live accepting one, so `f ≥ 1` when
`n ≥ 1`. Among the splits `n = f + r` with `f ≥ 1` the bound `f 2^r + r 2^(r-1)` is largest at
`f = 1`, so with `n ≥ 2` live states the smaller automata have at most `(n + 1) 2^(n-2) + 1` and
`(n + 3) 2^(n-2) + 1` reachable states. -/
theorem section_5_2_bounds_at_one [Finite σ] :
    (1 ≤ {q | A.Live q}.ncard → 1 ≤ {q | A.Live q ∧ A.Accepting q}.ncard) ∧
      (∀ f r : ℕ, 1 ≤ f → 2 ≤ f + r → f * 2 ^ r + r * 2 ^ (r - 1) ≤ (f + r + 1) * 2 ^ (f + r - 2)) ∧
      (2 ≤ {q | A.Live q}.ncard →
        {m | ∃ w tr, A.MSPath none w tr m}.ncard ≤
          ({q | A.Live q}.ncard + 1) * 2 ^ ({q | A.Live q}.ncard - 2) + 1) ∧
      (2 ≤ {q | A.Live q}.ncard →
        {x | ∃ w tr, A.MFPath (.scan none) w tr x}.ncard ≤
          ({q | A.Live q}.ncard + 3) * 2 ^ ({q | A.Live q}.ncard - 2) + 1) :=
  ⟨A.acceptCount_pos, merged_bound_le, A.ncard_msReachable_le_of_live,
    A.ncard_mfReachable_le_of_live⟩

/-- **Section 5.2, the bounds against Proposition 6**. For `n ≥ 3` the lower bounds `2^n` and
`3 · 2^(n-1) - 3` of Proposition 6 are at most the upper bounds `(n + 1) 2^(n-2) + 1` and
`(n + 3) 2^(n-2) + 1`, and the upper bounds are within the factors `(n + 2)/4` and `(n + 6)/6` of
them. -/
theorem section_5_2_bounds_compare (n : ℕ) (hn : 3 ≤ n) :
    2 ^ n ≤ (n + 1) * 2 ^ (n - 2) + 1 ∧ 4 * ((n + 1) * 2 ^ (n - 2) + 1) ≤ (n + 2) * 2 ^ n ∧
      3 * 2 ^ (n - 1) - 3 ≤ (n + 3) * 2 ^ (n - 2) + 1 ∧
      6 * ((n + 3) * 2 ^ (n - 2) + 1) ≤ (n + 6) * (3 * 2 ^ (n - 1) - 3) :=
  ⟨(complete_bounds_compare n hn).1, (complete_bounds_compare n hn).2,
    (failed_bounds_compare n hn).1,
    (failed_bounds_compare n hn).2⟩

/-- **Theorem 7, the scanner B**. The scanner whose state is a buffer, which appends a symbol while
the buffer stays a prefix of a token's path, otherwise drains the buffer by emitting and removing
longest accepted prefixes, and flushes at the end of the input, emits the scanner's tokens with
delay: it returns `tok(w)` when `w` is completely tokenizable and fails otherwise. -/
theorem theorem_7_scanner (w : List α) :
    A.scanB w = if A.Complete w then some (A.tok w) else none :=
  scanB_eq w

/-- **Theorem 7, the drain**. A drain of a remainder `y` either fails, and then the scanner fails on
every continuation of `y`, or commits tokens and leaves a buffer on which the run is defined, and
then on every continuation `r`, whether or not the scan fails later, the scanner emits the committed
tokens and continues as on the buffer followed by `r`, and `y r` is completely tokenizable exactly
when the buffer followed by `r` is. -/
theorem theorem_7_drain (y : List α) :
    match A.drain y.length y with
    | none => ∀ r, ¬ A.Complete (y ++ r)
    | some p => A.viable p.2 = true ∧ ∀ r, (A.Complete (y ++ r) ↔ A.Complete (p.2 ++ r)) ∧
        A.tok (y ++ r) = p.1 ++ A.tok (p.2 ++ r) := by
  have h := drain_spec (A := A) y.length y (Nat.le_refl _)
  cases hd : A.drain y.length y with
  | none =>
    rw [hd] at h
    intro r hc
    have := h r
    simp [result, hc] at this
  | some p =>
    rw [hd] at h
    refine ⟨h.1, fun r ↦ ⟨?_, drain_tok hd r⟩⟩
    have := h.2 r
    by_cases hc : A.Complete (y ++ r) <;> by_cases hc' : A.Complete (p.2 ++ r) <;>
      simp only [result, hc, ↓reduceIte, hc', Option.map_some, Option.map_none,
        reduceCtorEq] at this ⊢

/-- **Theorem 7, listed vocabularies**. For tokens given as a list of words with kinds, equal words
resolved by priority, the token automaton has the words as its tokens, and the buffers of `B` are
the prefixes of the words. -/
theorem theorem_7_vocabulary [DecidableEq α] (V : List (List α × τ)) (y : List α) :
    (∀ n t, (trie V).Match y n t ↔
      0 < n ∧ n ≤ y.length ∧ ∃ p, V.find? (fun p ↦ p.1 == y.take n) = some p ∧ p.2 = t) ∧
      (y ≠ [] → ((trie V).viable y = true ↔ ∃ p ∈ V, y <+: p.1)) :=
  ⟨fun _ _ ↦ trie_match, trie_viable⟩

/-- **Theorem 7, the scanner B on a vocabulary**. Over the words `a`, `ab`, `b`, the scanner `B`
agrees with the scanner on `aba`, holds `a` in its buffer until the next symbol decides between `a`
and `ab`, and fails on `ac`. -/
theorem theorem_7_example :
    (trie abWords).tok [.a, .b, .a] = [(.D, 2), (.D, 1)] ∧
      (trie abWords).scanB [.a, .b, .a] = some [(.D, 2), (.D, 1)] ∧
      (trie abWords).runB [] [.a] = some [(.D, 1)] ∧
        (trie abWords).drain 2 [.a, .a] = some ([(.D, 1)], [.a]) ∧
      (trie abWords).scanB [.a, .c] = none :=
  trie_scans

/-! ## Section 6: Deriving and using the certificate -/

/-- **Section 6, the planner**. A planner that slides each interior boundary forward from its
equal-division target to the next certified symbol returns offsets `0 = c₀ < ⋯ < c_m = |w|` whose
interior offsets hold certified symbols, and a single chunk spanning the whole input when the input
holds none. On completely tokenizable input the concatenated per-chunk streams equal the serial
stream. -/
theorem section_6_planner (cert : α → Bool) (hcert : ∀ b, cert b = true → A.Certified b)
    (w : List α) (k : ℕ) :
    ((plan cert w k).Pairwise (· < ·) ∧ (plan cert w k).head? = some 0 ∧
        (plan cert w k).getLast? = some w.length ∧
        ∀ c ∈ (plan cert w k).tail.dropLast, ∃ b, w[c]? = some b ∧ cert b = true) ∧
      (w ≠ [] → (∀ b ∈ w, cert b = false) → slices w (plan cert w k) = [w]) ∧
      (A.Complete w → A.tok w = ((slices w (plan cert w k)).map A.tok).flatten) :=
  ⟨⟨(plan_spec cert w k).1.1, (plan_spec cert w k).1.2.1,
    (plan_spec cert w k).1.2.2, (plan_spec cert w k).2⟩,
    fun hw h ↦ (plan_single hw h k).2, fun hw ↦ tok_plan hcert hw k⟩

/-- **Section 6, a plan**. Three requested chunks of an input with a certified symbol at offsets two
and five are cut there, and an input with no certified symbol is one chunk. -/
theorem section_6_plan_example :
    plan (fun b : ℕ ↦ b == 0) [1, 1, 0, 1, 1, 0, 1, 1] 3 = [0, 2, 5, 8] ∧
      plan (fun _ : ℕ ↦ false) [1, 1, 0, 1, 1, 0, 1, 1] 3 = [0, 8] :=
  plan_example

/-! ## Section 6.1: Deciding the relaxed condition -/

/-- **Section 6.1, the reverse search**. Over finite `Q` and `Σ`, seed a reverse search with the
accepting states whose token lies outside `I` and close it backwards along transitions. For every
reachable `q`, `T(q) ⊆ I` exactly when `q` was not reached, and the sweep that uses these marks
decides Definition 3. -/
theorem section_6_1_reverse_search [Fintype α] [Fintype σ] [DecidableEq σ] [DecidablePred I] :
    (∀ q, A.Reachable q → ((∀ t, A.Tokens q t → I t) ↔ q ∉ A.keptMarks I)) ∧
      ∀ b, A.CertifiesMod I b ↔ A.CertifiedMod I b :=
  ⟨fun _ hq ↦ tokens_subset_iff hq, fun _ ↦ certifiesMod_iff⟩

/-- **Section 6.1, the coalesced test on the tables**. Over finite `Q`, `Σ` and decidable equality
of tokens, `p ≡_I r` exactly when the search over pairs of states of the completed automaton reaches
from `(p, r)` no pair with different observations, and the sweep that uses this search decides
Definition 4. -/
theorem section_6_1_coalesced_tables [Fintype α] [Fintype σ] [DecidableEq σ] [DecidableEq τ]
    [DecidablePred I] :
    (∀ p r, A.EquivMod I p r ↔ (some p, some r) ∉ (A.pairs I).coMarks) ∧
      ∀ b, A.CertifiesCo I b ↔ A.CertifiedCo I b :=
  ⟨fun _ _ ↦ equivMod_iff, fun _ ↦ certifiesCo_iff⟩

/-- **Section 6.1, the sweeps on the named example**. On the token set of `ab*`, `b+` and `c` the
search from the kept token reaches only `q₀` and the state accepting `c`; the sweep for Definition 3
refuses `b` and the sweep for Definition 4 admits it. -/
theorem section_6_1_sweeps_example :
    runs.keptMarks Disc = {.q0, .c} ∧ ¬ runs.CertifiesMod Disc .b ∧ runs.CertifiesCo Disc .b :=
  runs_sweeps

/-- **Section 6.1, the named example**. Over the discarded tokens `ab*` and `b+` beside a kept `c`,
every occurrence of `b` is safe modulo the discarded kinds; condition 2 of Definition 3 fails and
the state-equality condition refuses `b`, the two states accepting different tokens so that
minimization keeps them apart; the coalesced test admits it, the two states having the same future.
-/
theorem section_6_1_named_example :
    runs.SafeMod Disc .b ∧ runs.step runs.init .b ≠ runs.step .ab .b ∧
      (∀ p q, runs.ScanEq p q → p = q) ∧
      ¬ runs.CertifiedMod Disc .b ∧ runs.CertifiedCo Disc .b ∧ runs.EquivMod Disc .bs .ab :=
  ⟨runs_co.safeMod, by decide,
    by rintro ⟨⟩ ⟨⟩ h <;> first | rfl | exact absurd (h []) (by decide),
    runs_not_mod, runs_co, runs_equiv⟩

/-! ## Section 7: Applicability -/

/-- **Section 7.1, the reserved symbol**. A symbol is certified exactly when no token admits it at a
noninitial position: if no accepted word `u r v` with `u` nonempty exists, the only live consumption
of `r` is from `q₀` and Definition 2 admits it, and if one exists `r` does not certify. This is also
the rule behind line-based splitting: newline certifies when no token contains one, and a token that
merely begins with newline leaves the certificate intact. -/
theorem section_7_1_reserved_symbol (r : α) :
    A.Certified r ↔ ∀ u v qa, u ≠ [] → A.run A.init (u ++ r :: v) = some qa → ¬ A.Accepting qa :=
  certified_iff_noninitial

/-- **Section 7, what discarding does not recover**. A byte consumed live by a noninitial state that
accepts nothing passes neither local test, since the left chunk cannot end there on a complete
discarded token; and a byte consumed live by a noninitial state that can still reach a kept token is
not certified modulo `I`. -/
theorem section_7_not_recovered [DecidablePred I] {b : α} {q : σ} (hq : A.Live q)
    (hd : A.LiveDefined q b) (hne : q ≠ A.init) :
    (A.CertifiedCo I b → ∃ t, A.accept q = some t ∧ I t) ∧
      (A.CertifiedMod I b → (∃ t, A.accept q = some t ∧ I t) ∧ ∀ t, A.Tokens q t → I t) :=
  ⟨fun h ↦ h.accept_of_ne_init hq hd hne,
    fun h ↦ ⟨h.certifiedCo.accept_of_ne_init hq hd hne, h.tokens_of_ne_init hq hd hne⟩⟩

/-- **Section 7, the severed block comment**. Over the operators `/` and `*`, identifiers, newline
runs and block comments, with whitespace and comments discarded, a comment severed at a newline
leaves `/*a` and `b*/`; both halves tokenize completely, as six kept tokens in place of one
discarded comment, and newline is not safe. -/
theorem section_7_block_comment :
    blockComment.tok [.slash, .star, .x, .nl, .x, .star, .slash] = [(.D, 7)] ∧
      blockComment.tok [.slash, .star, .x] = [(.K, 1), (.K, 1), (.K, 1)] ∧
      blockComment.tok [.nl, .x, .star, .slash] = [(.D, 1), (.K, 1), (.K, 1), (.K, 1)] ∧
      ¬ blockComment.SafeMod Disc .nl ∧ ¬ blockComment.CertifiedCo Disc .nl ∧
      ¬ blockComment.CertifiedMod Disc .nl :=
  blockComment_cut

/-! ## Section 9: Limitations and future work -/

/-- **Section 9, a scan begun in a live state**. A candidate scan begun in a live state cannot emit
a token crossing the cut immediately before a certified occurrence: an accepting run from a live
state consumes a certified symbol only as its first symbol, and only from `q₀`. -/
theorem section_9_candidate_scan {b : α} (hb : A.Certified b) {q : σ} (hq : A.Live q) {u v : List α}
    {qa : σ} (h : A.run q (u ++ b :: v) = some qa) (ha : A.Accepting qa) :
    u = [] ∧ q = A.init :=
  hb.not_inside_from hq h ha

end Modulo

end Manuscript

end SplitPoints
