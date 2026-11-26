module

public import SplitWindows.Armed
public import SplitWindows.Bounds
public import SplitWindows.Chosen
public import SplitWindows.Codes
public import SplitWindows.Contexts
public import SplitWindows.Counts
public import SplitWindows.Dense
public import SplitWindows.ExactBound
public import SplitWindows.ExactExamples
public import SplitWindows.Examples
public import SplitWindows.Existence
public import SplitWindows.FactorGraph
public import SplitWindows.GapFamilies
public import SplitWindows.GapReduction
public import SplitWindows.GivenWindow
public import SplitWindows.GivenWindowCoded
public import SplitWindows.GivenWindowLive
public import SplitWindows.Labels
public import SplitWindows.MarkedGraph
public import SplitWindows.Observer
public import SplitWindows.PlainCoded
public import SplitWindows.Profile
public import SplitWindows.ProfileDecision
public import SplitWindows.Quadratic
public import SplitWindows.QuadraticCoded
public import SplitWindows.Reach
public import SplitWindows.Reduction
public import SplitWindows.Remarks
public import SplitWindows.Restart
public import SplitWindows.SemanticLength
public import SplitWindows.SharedTable
public import SplitWindows.SmallExamples
public import SplitWindows.Specialization
public import SplitWindows.Synthesis
public import SplitWindows.TwoBytes
public import SplitWindows.Unroll

/-!
# The statements of the split-windows paper

The statements of "Certified Split Windows for Parallel Lexing: Recovering Boundaries Where No Byte
Certifies" (arXiv:2608.09761v4), under the paper's labels and numbering.

Every item carries a docstring that opens with its label in bold; `scripts/coverage.py` reads those
labels to generate `COVERAGE.md` and `Audit.lean`. An occurrence of a window `W` at offset `t` of an
input is written `u ++ W ++ v` with `|u| = t`; the origin `before` is `none`; `A.Covers x s p` says
that the token of the scan of `x` that contains offset `p` begins at `s`.
-/

@[expose] public section

namespace SplitWindows

namespace Manuscript

open SplitPoints SplitPoints.Automaton

universe u v w

variable {α : Type u} {σ : Type v} {τ : Type w} (A : Automaton α σ τ)

/-! ## Section 2: Preliminaries -/

/-- **Lemma 1** (Positive-width equivalent). Let `A'` be `A` with a fresh start state that carries
`q₀`'s outgoing transitions and does not accept. Then the maximal-munch scans of `A` and `A'` agree
on every input, `A'` accepts exactly the nonempty words `A` accepts, each as the same token, and no
transition of `A'` enters its start. -/
theorem lemma_1 :
    (∀ w, A.unroll.tok w = A.tok w) ∧
      (∀ f t, (∃ q, A.unroll.run A.unroll.init f = some q ∧ A.unroll.accept q = some t) ↔
        f ≠ [] ∧ ∃ q, A.run A.init f = some q ∧ A.accept q = some t) ∧
      ∀ q a, A.unroll.step q a ≠ some A.unroll.init :=
  A.unroll_positive_width

/-- **Definition 1** (Certified split window). `(W, o)` with `o ∈ {0, …, k - 1}` is a certified
split window when, for every completely tokenizable input containing `W` at offset `t`, the token of
the maximal-munch tokenization that contains the byte at offset `t + k - 1` begins at `t + o`. -/
theorem definition_1 (W : List α) (o : ℕ) :
    A.CertifiedWindow W o ↔
      o < W.length ∧ ∀ u v : List α, A.Complete (u ++ W ++ v) →
        ∃ k, A.offs (u ++ W ++ v) k = u.length + o ∧ u.length + o ≤ u.length + W.length - 1 ∧
          u.length + W.length - 1 < A.offs (u ++ W ++ v) (k + 1) :=
  Iff.rfl

/-- **Definition 2** (Witnessed window). A certified split window is witnessed when some completely
tokenizable input contains `W`. -/
theorem definition_2 (W : List α) (o : ℕ) :
    A.Witnessed W o ↔ A.CertifiedWindow W o ∧ ∃ u v : List α, A.Complete (u ++ W ++ v) :=
  Iff.rfl

open SplitWindows.Examples SplitWindows.Examples.Sym in
/-- **Section 2, the vacuous window**. Over `{0, 00, 01}` the model certifies the window `1001` at
origin 2, yet no completely tokenizable input contains `1001`; the word `01001` factors into tokens
as `01`, `0`, `01`, contains the window at offset 1, and is not completely tokenizable. -/
theorem section_2_vacuous_window :
    vacuous.ModelCertifies [n1, n0, n0, n1] 2 ∧ ¬ vacuous.Occurs [n1, n0, n0, n1] ∧
      (∀ f ∈ [[n0, n1], [n0], [n0, n1]], vacuous.Word f) ∧
      [[n0, n1], [n0], [n0, n1]].flatten = [n0, n1, n0, n0, n1] ∧
      [n0, n1, n0, n0, n1] = [n0] ++ [n1, n0, n0, n1] ++ [] ∧
        ¬ vacuous.Complete [n0, n1, n0, n0, n1] :=
  ⟨vacuous_certifies, vacuous_not_occurs, vacuous_factorization⟩

open SplitWindows.Examples SplitWindows.Examples.Sym in
/-- **Section 2, three guarantees**. Over `{a, ab, b}` at `ab` the covering origin is fixed, at 0,
yet the model refuses the window. Over `{a, abx, b, x}` at `ab` the byte `a` always begins a token,
so offset 0 is a fixed safe boundary, yet the covering token's origin is not fixed: the final `b`
begins its own token in the input `ab` and belongs to `abx` in the input `abx`, and no origin makes
`ab` a certified split window. -/
theorem section_2_three_guarantees :
    (strictOne.CertifiedWindow [a, b] 0 ∧ ¬ ∃ o, strictOne.ModelCertifies [a, b] o) ∧
      (∀ u v : List Sym, anchored.Complete (u ++ [a, b] ++ v) →
        anchored.Boundary (u ++ [a, b] ++ v) u.length) ∧
      (anchored.Complete [a, b] ∧ anchored.Covers [a, b] 1 1 ∧
        anchored.Complete [a, b, x] ∧ anchored.Covers [a, b, x] 0 1) ∧
      ¬ ∃ o, anchored.CertifiedWindow [a, b] o :=
  ⟨⟨strictOne_certifiedWindow, strictOne_refused⟩, fun _ _ hx ↦
    anchored_boundary hx, anchored_covers,
    anchored_not_certifiedWindow⟩

/-! ## Section 3: The model -/

/-- **Section 3, the model**. The initial cloud is every live state paired with `before`. Reading
byte `b` at offset `|W|` maps the cloud of `W` to the cloud of `W b` by the direct step, with the
rename where a pair steps from a non-re-entrant `q₀`, and by the acceptance-gated seed. -/
theorem section_3_model (W : List α) (b : α) (p : σ × Option ℕ) :
    (p ∈ A.cloud [] ↔ A.Live p.1 ∧ p.2 = none) ∧
      (p ∈ A.cloud (W ++ [b]) ↔
        (∃ q ω, (q, ω) ∈ A.cloud W ∧ A.step q b = some p.1 ∧ A.Live p.1 ∧
            (((q = A.init ∧ ¬ A.ReEntrant) ∧ p.2 = some W.length) ∨
              (¬ (q = A.init ∧ ¬ A.ReEntrant) ∧ p.2 = ω))) ∨
          ((∃ c ∈ A.cloud W, A.Accepting c.1) ∧ A.step A.init b = some p.1 ∧
            A.Live p.1 ∧ p.2 = some W.length)) :=
  ⟨Iff.rfl, by rw [cloud_snoc]; exact Iff.rfl⟩

/-- **Section 3, certified at an origin**. The window is certified at origin `o` when the cloud is
non-empty and there is an `o ∈ {0, …, k - 1}` with `ω = o` for every pair. The empty cloud is
absorbing. -/
theorem section_3_certified (W : List α) (o : ℕ) (b : α) (j : ℕ) :
    (A.ModelCertifies W o ↔ (A.cloud W).Nonempty ∧ o < W.length ∧ ∀ p ∈ A.cloud W, p.2 = some o) ∧
      A.cloudStep ∅ b j = ∅ :=
  ⟨Iff.rfl, cloudStep_empty b j⟩

open SplitWindows.Examples SplitWindows.Examples.Sym in
/-- **Section 3, the discarded predecessor**. Over `{a, abc, bx, x}` the input `abx` is completely
tokenizable as `a` followed by `bx`, so the token covering its final byte begins at offset 1 and
`(abx, 2)`, which the restarting variant certifies, is not a certified split window; the repaired
model certifies `abx` at origin 1. -/
theorem section_3_discarded_predecessor :
    (discarded.tok [a, b, x] = [([a], 1), ([b, x], 2)] ∧ discarded.Complete [a, b, x] ∧
        discarded.Covers [a, b, x] 1 2) ∧
      ¬ discarded.CertifiedWindow [a, b, x] 2 ∧ discarded.ModelCertifies [a, b, x] 1 :=
  ⟨discarded_scan, discarded_not_certifiedWindow, discarded_certifies⟩

/-- **Section 3, the restarting variant, its rules**. The variant starts from the model's initial
cloud and reads the window byte by byte. Reading byte `b` at offset `j`, a pair whose state consumes
`b` into a live state moves there, renamed to `j` when it steps from a `q₀` that is not re-entrant
and with its origin unchanged otherwise, as in the model. There is no acceptance-gated seed: when
some pair's state cannot consume `b` into a live state, the pair `(δ(q₀, b), j)` takes its place,
provided that target is live. The variant certifies `(W, o)` when its cloud after `W` is non-empty
and every pair carries the origin `o < |W|`. -/
theorem section_3_restarting_variant_rules (C : Set (σ × Option ℕ)) (b : α) (j : ℕ)
    (p : σ × Option ℕ) (W : List α) (o : ℕ) :
    (p ∈ A.restartStep C b j ↔
        (∃ q ω, (q, ω) ∈ C ∧ A.step q b = some p.1 ∧ A.Live p.1 ∧
            (((q = A.init ∧ ¬ A.ReEntrant) ∧ p.2 = some j) ∨
              (¬ (q = A.init ∧ ¬ A.ReEntrant) ∧ p.2 = ω))) ∨
          ((∃ q ω, (q, ω) ∈ C ∧ ¬ ∃ q', A.step q b = some q' ∧ A.Live q') ∧
            A.step A.init b = some p.1 ∧ A.Live p.1 ∧ p.2 = some j)) ∧
      A.restartCloud [] = {p | A.Live p.1 ∧ p.2 = none} ∧
      A.restartCloud (W ++ [b]) = A.restartStep (A.restartCloud W) b W.length ∧
      (A.RestartCertifies W o ↔
        (A.restartCloud W).Nonempty ∧ o < W.length ∧ ∀ p ∈ A.restartCloud W, p.2 = some o) :=
  ⟨Iff.rfl, rfl, restartCloud_snoc W b, Iff.rfl⟩

open SplitWindows.Examples SplitWindows.Examples.Sym in
/-- **Section 3, the restarting variant**. Over `{a, abc, bx, x}` and the window `abx`, the
variant's cloud after `ab` is the single pair carrying origin 0 toward `abc`. The byte `x` kills
that trajectory, the restart replaces it with a token beginning at offset 2, nothing else survives,
and the variant certifies `(abx, 2)`. That pair is not a certified split window, although `abx` is
itself completely tokenizable, so the variant is unsound. The repaired model certifies `abx` at
origin 1: its cloud after `ab` holds, beside the pair toward `abc`, the pair of the token `bx` at
origin 1, the acceptance-gated seed behind the accepting `a`, in place of which the variant
restarts. -/
theorem section_3_restarting_variant :
    discarded.restartCloud [a, b] = {p | p ∈ [(([a, b] : List Sym), some 0)]} ∧
      discarded.cloud [a, b] = {p | p ∈ [(([a, b] : List Sym), some 0), ([b], some 1)]} ∧
      (¬ ∃ q', discarded.step [a, b] x = some q' ∧ discarded.Live q') ∧
      discarded.restartCloud [a, b, x] = {p | p ∈ [(([x] : List Sym), some 2)]} ∧
      discarded.RestartCertifies [a, b, x] 2 ∧
      ¬ discarded.CertifiedWindow [a, b, x] 2 ∧ discarded.Complete [a, b, x] ∧
      discarded.ModelCertifies [a, b, x] 1 :=
  ⟨discarded_restart_ab, discarded_cloud_ab, discarded_restart_dead,
    discarded_restart_abx, discarded_restartCertifies,
    discarded_not_certifiedWindow, discarded_scan.2.1, discarded_certifies⟩

open SplitWindows.Examples SplitWindows.Examples.Sym in
/-- **Section 3, the restarting variant, an instance**. The paper has no example here: this item
instantiates the rules of the variant stated above where they agree with the model. On the window
`a` over `{a, abc, bx, x}`, and on the window `abc` over the prefix code `{ab, c}`, the variant and
the model have the same cloud, a single pair, and issue the same certificate. -/
theorem section_3_restarting_variant_agreement :
    (discarded.restartCloud [a] = discarded.cloud [a] ∧
        discarded.cloud [a] = {p | p ∈ [(([a] : List Sym), some 0)]} ∧
        discarded.RestartCertifies [a] 0 ∧ discarded.ModelCertifies [a] 0) ∧
      ((trie [[a, b], [c]]).restartCloud [a, b, c] = (trie [[a, b], [c]]).cloud [a, b, c] ∧
        (trie [[a, b], [c]]).cloud [a, b, c] = {p | p ∈ [(([c] : List Sym), some 2)]} ∧
        (trie [[a, b], [c]]).RestartCertifies [a, b, c] 2 ∧
          (trie [[a, b], [c]]).ModelCertifies [a, b, c] 2) :=
  ⟨discarded_restart_a, prefixCode_restart_abc⟩

/-! ## Section 4: Soundness -/

/-- **Lemma 2** (Representation). Fix a completely tokenizable input `u W v`. For every `j ∈ 1..k`,
let `σ_j` be the start of the token that contains the byte at `|u| + j - 1`, `ρ_j` that token's
state after that byte, and `ω_j = σ_j - |u|`, or `before` when `σ_j < |u|`. Then `(ρ_j, ω_j)` is in
`C_j`, the cloud of the first `j` bytes of the window. -/
theorem lemma_2 {u W v : List α} (hx : A.Complete (u ++ W ++ v)) {j : ℕ} (hj1 : 1 ≤ j)
    (hjk : j ≤ W.length) :
    ∃ s ρ, A.Covers (u ++ W ++ v) s (u.length + j - 1) ∧
      A.run A.init ((u ++ W.take j).drop s) = some ρ ∧
      (ρ, if s < u.length then none else some (s - u.length)) ∈ A.cloud (W.take j) := by
  have hne : W.take j ≠ [] := by
    intro h
    have := congrArg List.length h
    rw [List.length_take, List.length_nil] at this
    omega
  have hsplit : u ++ W ++ v = u ++ W.take j ++ (W.drop j ++ v) := by
    rw [List.append_assoc, List.append_assoc, ← List.append_assoc (W.take j), List.take_append_drop]
  have hlen : (W.take j).length = j := by rw [List.length_take]; omega
  obtain ⟨s, ρ, hcov, hrun, hmem⟩ := representation hne (hsplit ▸ hx)
  rw [← hsplit, hlen] at hcov
  exact ⟨s, ρ, hcov, hrun, hmem⟩

/-- **Theorem 1** (Soundness). If `C_k` is non-empty and every pair of `C_k` carries the same origin
`o`, not `before`, then `(W, o)` is a certified split window. -/
theorem theorem_1 {W : List α} {o : ℕ} (hne : (A.cloud W).Nonempty) (ho : o < W.length)
    (hall : ∀ p ∈ A.cloud W, p.2 = some o) : A.CertifiedWindow W o :=
  ModelCertifies.certifiedWindow ⟨hne, ho, hall⟩

/-! ## Section 5: The finite quotient and the decision procedure -/

open SplitWindows.Examples SplitWindows.Examples.Sym in
/-- **Section 5, the two illustrations**. Over `a⁺` the automaton accepts after every byte and
origins accumulate without bound: after `aⁿ` the accepting state carries every origin below `n`.
Over `{a⁺, b}`, after `aa` the `a`-state carries two in-window origins as well as `before`, and on
`b` the cloud is unanimous at origin 2: a state holding two origins can still precede unanimity. -/
theorem section_5_illustrations :
    (∀ n o : ℕ, (Q.q1, some o) ∈ plus.cloud (List.replicate n a) ↔ o < n) ∧
      plusB.cloud [a, a] = {p | p ∈ [(Q.q1, none), (Q.q1, some 0), (Q.q1, some 1)]} ∧
      plusB.ModelCertifies [a, a, b] 2 :=
  ⟨plus_cloud, plusB_cloud, plusB_certifies⟩

/-- **Invariant 1** (Single occupancy). In every reachable cloud, each surviving in-window origin
occupies at most one state. -/
theorem invariant_1 {W : List α} {q q' : σ} {o : ℕ} (h : (q, some o) ∈ A.cloud W)
    (h' : (q', some o) ∈ A.cloud W) :
    q = q' :=
  single_occupancy h h'

/-- **Lemma 3** (Congruence, depth-aligned). The key of a cloud is `κ(C) = (B, m)`, with `B` the
states carrying `before` and `m(q)` the number of in-window origins at `q`, saturated at two. Let
`C_u` and `C_v` be the clouds after words `u` and `v` with equal keys. Then for every byte `b` the
successors, stepped at the depths `|u|` and `|v|`, are both empty or both non-empty, their keys
agree, and the certification verdict agrees. -/
theorem lemma_3 {u v : List α} (h : key (A.cloud u) = key (A.cloud v)) (b : α) :
    (key (A.cloud u) =
      ({q | (q, none) ∈ A.cloud u}, fun q ↦ min 2 {o | (q, some o) ∈ A.cloud u}.ncard)) ∧
      ((A.cloud (u ++ [b])).Nonempty ↔ (A.cloud (v ++ [b])).Nonempty) ∧
      key (A.cloud (u ++ [b])) = key (A.cloud (v ++ [b])) ∧
      ((∃ o, A.ModelCertifies (u ++ [b]) o) ↔ ∃ o, A.ModelCertifies (v ++ [b]) o) :=
  ⟨rfl, congruence h b⟩

/-- **Lemma 3, the key predicate**. Certification of the full window is the key predicate `B = ∅`
with total count exactly one: one state of count one and every other state of count zero. -/
theorem lemma_3_verdict (W : List α) :
    (∃ o, A.ModelCertifies W o) ↔
      (key (A.cloud W)).1 = ∅ ∧ ∃ q, (key (A.cloud W)).2 q = 1 ∧ ∀ q',
        q' ≠ q → (key (A.cloud W)).2 q' = 0 :=
  exists_modelCertifies_iff_key W

/-- **Lemma 3, fresh offsets suffice**. For successor-key equality alone, it is enough that both
clouds have single occupancy and that the inserted offsets be fresh, exceeding every in-window
origin of their respective clouds. -/
theorem lemma_3_fresh {C D : Set (σ × Option ℕ)} {j j' : ℕ}
    (hC1 : ∀ q q' o, (q, some o) ∈ C → (q', some o) ∈ C → q = q')
    (hC2 : ∀ q o, (q, some o) ∈ C → o < j)
    (hD1 : ∀ q q' o, (q, some o) ∈ D → (q', some o) ∈ D → q = q')
    (hD2 : ∀ q o, (q, some o) ∈ D → o < j') (h : key C = key D) (b : α) :
    key (A.cloudStep C b j) = key (A.cloudStep D b j') :=
  key_cloudStep_congr ⟨fun {_ _ _} ↦ hC1 _ _ _, fun {_ _} ↦ hC2 _ _⟩
    ⟨fun {_ _ _} ↦ hD1 _ _ _, fun {_ _} ↦ hD2 _ _⟩ h b

open SplitWindows.Examples SplitWindows.Examples.Sym in
/-- **Lemma 3, freshness is not decorative**. Over `{a⁺, b}` the cloud after `a` carries origin 0,
and stepping on `a` with offset 0 merges the seed into that origin while offset 1 creates a second
one, so the same key has two different successors under arbitrary offsets. -/
theorem lemma_3_freshness_example :
    plusB.cloud [a] = {p | p ∈ [(Q.q1, none), (Q.q1, some 0)]} ∧
      plusB.cloudStep (plusB.cloud [a]) a 0 = {p | p ∈ [(Q.q1, none), (Q.q1, some 0)]} ∧
      plusB.cloudStep (plusB.cloud [a]) a 1 =
        {p | p ∈ [(Q.q1, none), (Q.q1, some 0), (Q.q1, some 1)]} ∧
      key (plusB.cloudStep (plusB.cloud [a]) a 0) ≠ key (plusB.cloudStep (plusB.cloud [a]) a 1) :=
  ⟨plusB_cloud_a, plusB_step_stale.trans plusB_cloud_a, plusB_step_fresh.1, plusB_step_fresh.2⟩

open SplitWindows.Examples SplitWindows.Examples.Sym in
/-- **Lemma 3, the rename example**. Over the single-token set `{a}`, stepping `C₀` on `a` renames
the `before` origin of `q₀` to 0, so the new `before` support is empty, where the image of `B` with
nothing excluded would retain `δ(q₀, a)`: a state of `C₀` carrying `before` moves on `a` into the
live state `a`. -/
theorem lemma_3_rename_example :
    single.cloud [a] = {p | p ∈ [([a], some 0)]} ∧ {q | (q, none) ∈ single.cloud [a]} = ∅ ∧
      ∃ q, (q, none) ∈ single.cloud [] ∧ single.step q a = some [a] ∧ single.Live [a] := by
  obtain ⟨h₁, h₂, hl, q, hq, hs⟩ := single_rename
  exact ⟨h₁, h₂, q, hq, hs, hl⟩

/-- **Theorem 2** (Decision procedure), correctness of the deduplication. Clouds with equal keys
have, after every common suffix, equal keys and the same certification verdict, so a search over
windows that keeps one representative per key misses no certifying continuation; and over `n` live
states at most `6 ^ n` keys occur. -/
theorem theorem_2 [Finite σ] :
    (∀ (u v : List α), key (A.cloud u) = key (A.cloud v) → ∀ z : List α,
        key (A.cloud (u ++ z)) = key (A.cloud (v ++ z)) ∧
          ((∃ o, A.ModelCertifies (u ++ z) o) ↔ ∃ o, A.ModelCertifies (v ++ z) o)) ∧
      (Set.range fun W : List α ↦ key (A.cloud W)).ncard ≤ 6 ^ {q | A.Live q}.ncard :=
  ⟨fun _ _ h z ↦ ⟨key_append_congr h z, congruence_append h z⟩, ncard_keys_le⟩

/-! ## Section 6: Smaller searches and the complexity of the model -/

/-- **Theorem 3** (Three-status quotient). A live state is single when exactly one pair occupies it
and that pair carries an in-window origin, and blocked when it carries `before` or at least two
in-window origins; the key is `κ₃(C) = (S, B)`. Clouds after `u` and `v` with equal three-status
keys have, for every byte, successors that are both empty or both non-empty with equal keys, and the
same holds after every common suffix with the same certification verdict. A reachable cloud is
certified exactly when `B = ∅` and `|S| = 1`. At most `3 ^ n` keys occur. -/
theorem theorem_3 [Finite σ] :
    (∀ C : Set (σ × Option ℕ), key₃ C =
        ({q | ∃ o, ∀ ω, (q, ω) ∈ C ↔ ω = some o},
          {q | (q, none) ∈ C} ∪ {q | ∃ o o', o ≠ o' ∧ (q, some o) ∈ C ∧ (q, some o') ∈ C})) ∧
      (∀ (u v : List α), key₃ (A.cloud u) = key₃ (A.cloud v) → ∀ b : α,
        ((A.cloud (u ++ [b])).Nonempty ↔ (A.cloud (v ++ [b])).Nonempty) ∧
          key₃ (A.cloud (u ++ [b])) = key₃ (A.cloud (v ++ [b]))) ∧
      (∀ (u v : List α), key₃ (A.cloud u) = key₃ (A.cloud v) → ∀ z : List α,
        key₃ (A.cloud (u ++ z)) = key₃ (A.cloud (v ++ z)) ∧
          ((∃ o, A.ModelCertifies (u ++ z) o) ↔ ∃ o, A.ModelCertifies (v ++ z) o)) ∧
      (∀ W : List α, (∃ o, A.ModelCertifies W o) ↔
        (key₃ (A.cloud W)).2 = ∅ ∧ ∃ q, (key₃ (A.cloud W)).1 = {q}) ∧
      (Set.range fun W : List α ↦ key₃ (A.cloud W)).ncard ≤ 3 ^ {q | A.Live q}.ncard :=
  ⟨fun _ ↦ rfl, fun _ _ h b ↦ ⟨(congruence₃ h b).1, (congruence₃ h b).2.1⟩,
    fun _ _ h z ↦
      ⟨key₃_append_congr h z, congruence₃_append h z⟩,
        exists_modelCertifies_iff_key₃, ncard_keys₃_le⟩

/-- **Section 6.2, the state U(∅)**. The state `U(∅)` accepts nothing and has no successor, and no
transition enters it, so it is reached only as the initial state of a token set with no live state.
-/
theorem section_6_2_empty_support :
    (∀ (W : List α) (ts : List (ChosenState σ)) (q : σ),
        ¬ A.ChosenRun (ChosenState.U ∅) W ts (ChosenState.V ∅ q)) ∧
      (∀ (b : α) (t : ChosenState σ), ¬ A.ChosenStep (ChosenState.U ∅) b t) ∧
      (∀ (s : ChosenState σ) (b : α), ¬ A.ChosenStep s b (ChosenState.U ∅)) ∧
      ∀ (W : List α) (ts : List (ChosenState σ)),
        A.ChosenRun (ChosenState.U {q | A.Live q}) W ts (ChosenState.U ∅) ↔
          W = [] ∧ ts = [] ∧ ∀ q, ¬ A.Live q :=
  ⟨fun _ _ _ h ↦ (nomatch h.of_U_empty.2.2), not_chosenStep_U_empty, not_chosenStep_to_U_empty,
    fun _ _ ↦ chosenRun_init_U_empty⟩

/-- **Theorem 4** (Chosen-origin automaton). The automaton of Section 6.2, with states `U(S)` and
`V(S, q)`, initial state `U(Q⁺)`, accepting states `V(∅, q)` and the transitions `ChosenStep`,
accepts exactly the windows the model certifies. It is unambiguous: a certified window has exactly
one accepting run, which chooses the window's origin at that origin's birth, being in a `U` state
exactly before the byte at the origin is read. It has at most `2 ^ n + n 2 ^ (n - 1)` states, and at
most two successors per state and byte. -/
theorem theorem_4 [Finite σ] :
    (∀ W : List α, (∃ ts q, A.ChosenRun (ChosenState.U {q | A.Live q}) W ts (ChosenState.V ∅ q)) ↔
        ∃ o, A.ModelCertifies W o) ∧
      (∀ (W : List α) (o : ℕ), A.ModelCertifies W o →
        (∃! ts, ∃ q, A.ChosenRun (ChosenState.U {q | A.Live q}) W ts (ChosenState.V ∅ q)) ∧
          ∀ ts q, A.ChosenRun (ChosenState.U {q | A.Live q}) W ts (ChosenState.V ∅ q) →
            ∀ i, i < W.length → ((∃ S, ts[i]? = some (ChosenState.U S)) ↔ i < o)) ∧
      {t | ∃ W ts, A.ChosenRun (ChosenState.U {q | A.Live q}) W ts t}.ncard ≤
        2 ^ {q | A.Live q}.ncard + {q | A.Live q}.ncard * 2 ^ ({q | A.Live q}.ncard - 1) ∧
      ∀ (s : ChosenState σ) (b : α), ∃ t₁ t₂, ∀ t, A.ChosenStep s b t → t = t₁ ∨ t = t₂ :=
  ⟨chosenAccepts_iff, fun _ _ hc ↦
    ⟨existsUnique_chosenRun hc, fun _ _ h _ hi ↦ (h.leaves_U_at_origin hc hi).2⟩,
    ncard_chosenReachable_le, chosenStep_two⟩

/-- **Corollary 1** (Shortest window), the length bound. If a certified window exists, one of length
at most `K - 1` exists, with `K = 2 ^ n + n 2 ^ (n - 1)`. -/
theorem corollary_1 [Finite σ] (h : ∃ W o, A.ModelCertifies W o) :
    ∃ W o, A.ModelCertifies W o ∧
      W.length ≤
        2 ^ {q | A.Live q}.ncard + {q | A.Live q}.ncard * 2 ^ ({q | A.Live q}.ncard - 1) - 1 :=
  exists_short_modelCertifies h

/-- **Remark 1**. After a word whose cloud is non-empty with three-status key `(S, B)`, the set of
states the chosen-origin automaton reaches is `U(S ∪ B)`, where the run that chose nothing survives,
together with `V((S ∪ B) \ {q}, q)` for every `q ∈ S`. A non-empty word that empties the cloud
leaves no run alive. The subset construction therefore stays within subsets that the three-status
key determines. -/
theorem remark_1 (W : List α) :
    ((A.cloud W).Nonempty →
        {t | ∃ ts, A.ChosenRun (ChosenState.U {q | A.Live q}) W ts t} =
          insert (ChosenState.U ((key₃ (A.cloud W)).1 ∪ (key₃ (A.cloud W)).2))
            {t | ∃ q ∈ (key₃ (A.cloud W)).1,
              t = ChosenState.V (((key₃ (A.cloud W)).1 ∪ (key₃ (A.cloud W)).2) \ {q}) q}) ∧
      (W ≠ [] → A.cloud W = ∅ → ∀ ts t, ¬ A.ChosenRun (ChosenState.U {q | A.Live q}) W ts t) := by
  refine ⟨fun hne ↦ ?_, not_chosenRun_of_cloud_empty⟩
  have h := chosenReached_eq hne
  rw [occ_eq_single_union_blocked] at h
  exact h

open SplitWindows.Reduction in
/-- **Theorem 5** (PSPACE-completeness), the token set of the reduction. In the token automaton
built from `m` complete source automata over two letters, with one token kind over five symbols,
nothing enters the root, so the start state is not re-entrant; the root does not accept and every
other state accepts; and every state is live when every source state is reachable. -/
theorem theorem_5_token_set {m : ℕ} (S : Sources m) :
    (∀ p p' b, (aut S).step p b = some p' → p' ≠ St.root) ∧ ¬ (aut S).ReEntrant ∧
      (∀ q, (aut S).Accepting q ↔ q ≠ St.root) ∧
      ((∀ i q, ∃ w, S.srun i (S.s i) w = q) → ∀ q, (aut S).Live q) :=
  ⟨fun _ _ _ h ↦ step_ne_root S h, not_reEntrant S, fun _ ↦
    accepting_iff S, fun hS q ↦ live_all S hS q⟩

open SplitWindows.Reduction in
/-- **Theorem 5** (PSPACE-completeness), the state count. The construction has `Σ |Q_i| + 2m + 6`
states. -/
theorem theorem_5_state_count {m : ℕ} (S : Sources m) [∀ i, Finite (S.Q i)] :
    Nat.card (St S) = ∑ i, Nat.card (S.Q i) + 2 * m + 6 :=
  card_st S

open SplitWindows.Reduction in
/-- **Lemma 4** (Common word to window). If every source accepts `w`, then `W = r^(m+1) t w #` is
certified at origin `|W| - 1`. Moreover `W` is itself completely tokenizable, with its final byte a
token of its own. -/
theorem lemma_4 {m : ℕ} (S : Sources m) {w : List Bool} (hw : ∀ i, S.Acc i w) :
    block (m + 1) w = List.replicate (m + 1) Sym.r ++ [Sym.t] ++ w.map Sym.x ++ [Sym.hash] ∧
      (aut S).ModelCertifies (block (m + 1) w) ((block (m + 1) w).length - 1) ∧
      (aut S).Complete (block (m + 1) w) ∧
      (aut S).tok (block (m + 1) w) = [((), (block (m + 1) w).length - 1), ((), 1)] :=
  ⟨block_eq _ _, common_word_to_window S hw, complete_block S w, tok_block S w⟩

open SplitWindows.Reduction in
/-- **Lemma 5** (Window to common word). Suppose the model certifies some window. Then it certifies
a prefix of it of the form `P r^L t w #` at its last byte, with `L ≥ m + 1` and `w` a word over the
two source letters accepted by every source. -/
theorem lemma_5 {m : ℕ} (S : Sources m) {W : List Sym} (h : ∃ o, (aut S).ModelCertifies W o) :
    ∃ (P : List Sym) (L : ℕ) (w : List Bool),
      P ++ (List.replicate L Sym.r ++ [Sym.t] ++ w.map Sym.x ++ [Sym.hash]) <+: W ∧
        (aut S).ModelCertifies
          (P ++ (List.replicate L Sym.r ++ [Sym.t] ++ w.map Sym.x ++ [Sym.hash]))
          ((P ++ (List.replicate L Sym.r ++ [Sym.t] ++ w.map Sym.x ++ [Sym.hash])).length - 1) ∧
        m + 1 ≤ L ∧ ∀ i, S.Acc i w := by
  obtain ⟨P, L, w, h1, h2, h3, h4⟩ := window_to_common_word S h
  rw [block_eq] at h1 h2
  exact ⟨P, L, w, h1, h2, h3, h4⟩

open SplitWindows.Reduction in
/-- **Theorem 5** (PSPACE-completeness), correctness of the reduction. The constructed token set
admits a model certificate exactly when some word is accepted by every source, and it admits a
witnessed one under the same condition. -/
theorem theorem_5_reduction {m : ℕ} (S : Sources m) :
    ((∃ W o, (aut S).ModelCertifies W o) ↔ ∃ w, ∀ i, S.Acc i w) ∧
      ((∃ W o, (aut S).ModelCertifies W o ∧ (aut S).Occurs W) ↔ ∃ w, ∀ i, S.Acc i w) :=
  ⟨exists_modelCertifies_iff S, exists_witnessed_iff S⟩

open SplitWindows.Reduction in
/-- **Corollary 2** (Minimum length). Let `ℓ` be the length of a shortest word every source accepts.
Then a shortest model-certified window of the constructed token set has length `ℓ + m + 3`, and so
does a shortest witnessed one. -/
theorem corollary_2 {m : ℕ} (S : Sources m) {ℓ : ℕ}
    (hℓ : IsLeast {n | ∃ w, (∀ i, S.Acc i w) ∧ w.length = n} ℓ) :
    IsLeast {n | ∃ W o, (aut S).ModelCertifies W o ∧ W.length = n} (ℓ + m + 3) ∧
      IsLeast {n | ∃ W o, (aut S).ModelCertifies W o ∧
        (aut S).Occurs W ∧ W.length = n} (ℓ + m + 3) :=
  minimum_length S hℓ

/-! ## Section 6.4: Shortest windows can be long -/

open SplitWindows.Reduction in
/-- **Theorem 6** (Long windows), the cycle family. With source `i`, for `i = 1, …, m`, a cycle of
`i` states that accepts exactly the words of length `-1` modulo `i`, a word every source accepts has
length `-1` modulo `L_m = lcm(1, …, m)`, a shortest certified window of the token set, plain or
witnessed, has length `R_m = L_m + m + 2`, and `L_m ≥ 2^m / (m + 1)`. The constructed automaton is
not minimal: its states `E` and `Y` are different, accept the same token and have the same
transitions. -/
theorem theorem_6_cycle_family (m : ℕ) :
    (∀ (i : Fin m) (w : List Bool), (cycle m).Acc i w ↔ (i : ℕ) + 1 ∣ w.length + 1) ∧
      (∀ w : List Bool, (∀ i, (cycle m).Acc i w) ↔ Nat.lcmUpto m ∣ w.length + 1) ∧
      IsLeast {n | ∃ W o, (aut (cycle m)).ModelCertifies W o ∧
        W.length = n} (Nat.lcmUpto m + m + 2) ∧
      IsLeast {n | ∃ W o, (aut (cycle m)).ModelCertifies W o ∧
        (aut (cycle m)).Occurs W ∧ W.length = n}
        (Nat.lcmUpto m + m + 2) ∧
      2 ^ m ≤ (m + 1) * Nat.lcmUpto m ∧
      ((St.E : St (cycle m)) ≠ St.Y ∧ (aut (cycle m)).accept St.E = (aut (cycle m)).accept St.Y ∧
        ∀ c, (aut (cycle m)).step St.E c = (aut (cycle m)).step St.Y c) :=
  ⟨cycle_acc m, cycle_common m, (cycle_minimum_length m).1,
    (cycle_minimum_length m).2, two_pow_le_mul_lcmUpto m,
    by simp, rfl, fun c ↦ by cases c <;> rfl⟩

open SplitWindows.Reduction in
/-- **Theorem 6** (Long windows), the state count. The token set of the cycle family has
`n_m = (m² + 5m + 12) / 2` states in its constructed automaton, and all of them are live. -/
theorem theorem_6_state_count (m : ℕ) :
    2 * Nat.card (St (cycle m)) = m ^ 2 + 5 * m + 12 ∧ (∀ q, (aut (cycle m)).Live q) ∧
      {q | (aut (cycle m)).Live q}.Finite ∧
        2 * {q | (aut (cycle m)).Live q}.ncard = m ^ 2 + 5 * m + 12 :=
  ⟨card_st_cycle m, live_all _ (cycle_trim m), finite_live_cycle m, ncard_live_cycle m⟩

open SplitWindows.Reduction in
/-- **Theorem 6** (Long windows), the shortest windows. In the cycle family the window
`r^(m+1) t a^(L_m - 1) #`, with `a` the first source letter, has the least length `L_m + m + 2`, is
model-certified at its last byte, and is completely tokenizable as two tokens, the second its final
byte. Every model-certified window of that least length is `r^(m+1) t w #` for a word `w` of
`L_m - 1` letters that every source accepts, so it is certified at its last byte, and at no other
origin, and scans as two tokens. -/
theorem theorem_6_shortest_windows (m : ℕ) :
    (block (m + 1) (List.replicate (Nat.lcmUpto m - 1) false) =
        List.replicate (m + 1) Sym.r ++ [Sym.t] ++
          (List.replicate (Nat.lcmUpto m - 1) false).map Sym.x ++
          [Sym.hash] ∧
      (block (m + 1) (List.replicate (Nat.lcmUpto m - 1) false)).length = Nat.lcmUpto m + m + 2 ∧
      (aut (cycle m)).ModelCertifies (block (m + 1) (List.replicate (Nat.lcmUpto m - 1) false))
        ((block (m + 1) (List.replicate (Nat.lcmUpto m - 1) false)).length - 1) ∧
      (aut (cycle m)).Complete (block (m + 1) (List.replicate (Nat.lcmUpto m - 1) false)) ∧
      (aut (cycle m)).tok (block (m + 1) (List.replicate (Nat.lcmUpto m - 1) false)) =
        [((), (block (m + 1) (List.replicate (Nat.lcmUpto m - 1) false)).length - 1), ((), 1)]) ∧
      ∀ W o, (aut (cycle m)).ModelCertifies W o → W.length = Nat.lcmUpto m + m + 2 →
        ∃ w : List Bool, (∀ i, (cycle m).Acc i w) ∧ w.length + 1 = Nat.lcmUpto m ∧
          W = List.replicate (m + 1) Sym.r ++ [Sym.t] ++ w.map Sym.x ++
            [Sym.hash] ∧ o = W.length - 1 ∧
          (aut (cycle m)).ModelCertifies W (W.length - 1) ∧ (aut (cycle m)).Complete W ∧
          (aut (cycle m)).tok W = [((), W.length - 1), ((), 1)] := by
  refine ⟨⟨block_eq _ _, (cycle_window m).2, (cycle_window m).1, complete_block _ _, tok_block _ _⟩,
    fun W o h hlen ↦ ?_⟩
  obtain ⟨w, hw, hl, rfl, ho⟩ := cycle_shortest_window m h hlen
  exact ⟨w, hw, hl, block_eq _ _, ho, common_word_to_window _ hw, complete_block _ _, tok_block _ _⟩

open SplitWindows.Reduction in
/-- **Table 2** (The long-window family). On every row `(m, n_m, L_m, R_m)` of the table, the
constructed automaton has `n_m` states, `L_m` is `lcm(1, …, m)`, and `R_m` is the length of a
shortest certified window, plain or witnessed. -/
theorem table_2 :
    ∀ row ∈ [(1, 9, 1, 4), (2, 13, 2, 6), (3, 18, 6, 11), (4, 24, 12, 18),
      (5, 31, 60, 67), (6, 39, 60, 68),
        (7, 48, 420, 429), (8, 58, 840, 850), ((9 : ℕ), (69 : ℕ), (2520 : ℕ), (2531 : ℕ))],
      Nat.card (St (cycle row.1)) = row.2.1 ∧ Nat.lcmUpto row.1 = row.2.2.1 ∧
        IsLeast {n | ∃ W o, (aut (cycle row.1)).ModelCertifies W o ∧ W.length = n} row.2.2.2 ∧
        IsLeast {n | ∃ W o, (aut (cycle row.1)).ModelCertifies W o ∧
          (aut (cycle row.1)).Occurs W ∧ W.length = n}
          row.2.2.2 := by
  intro row hrow
  obtain ⟨h₁, h₂, h₃⟩ := table2_rows row hrow
  refine ⟨Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2)
    ((card_st_cycle _).trans h₁.symm), h₂.symm, ?_, ?_⟩
  · rw [h₃]
    exact (cycle_minimum_length _).1
  · rw [h₃]
    exact (cycle_minimum_length _).2

open SplitWindows.Reduction in
/-- **Table 2, the density of the family**. The sizes `n_m = (m² + 5m + 12) / 2` of the cycle family
satisfy `n_(m+1) - n_m = m + 3 ≤ n_m`, and for every `n ≥ 9` the member with the largest `n_m ≤ n`,
which has `m ≥ 1` and `n_m ≤ n < n_(m+1)`, has `n < 2 n_m`. -/
theorem table_2_density :
    (∀ m, 2 * Nat.card (St (cycle m)) = m ^ 2 + 5 * m + 12) ∧
      (∀ m, Nat.card (St (cycle (m + 1))) - Nat.card (St (cycle m)) = m + 3) ∧
      (∀ m, m + 3 ≤ Nat.card (St (cycle m))) ∧
      ∀ n, 9 ≤ n → ∃ m, 1 ≤ m ∧ Nat.card (St (cycle m)) ≤ n ∧ n < Nat.card (St (cycle (m + 1))) ∧
        (∀ m', Nat.card (St (cycle m')) ≤ n → m' ≤ m) ∧ n < 2 * Nat.card (St (cycle m)) :=
  ⟨card_st_cycle, fun m ↦ by rw [card_st_cycle_succ]; omega,
    add_three_le_card_st_cycle, fun _ hn ↦ by
    obtain ⟨m, hm, hle, hlt, h2⟩ := exists_cycle_dense hn
    exact ⟨m, hm, hle, hlt, fun _ h ↦ le_of_card_st_cycle_le hlt h, h2⟩⟩

open SplitWindows.Reduction in
/-- **Theorem 6** (Long windows), the shared table. Let `B = (Q, δ)` be a complete deterministic
automaton over two letters, with states `s_1, …, s_m` and `f`, and take the sources
`A_i = (Q, δ, s_i, {f})`. The token automaton of Section 6.3 that holds `Q` once in place of its `m`
copies, with `#` undefined at `f` alone and `t` leading from the headers to the `s_i`, accepts the
words the automaton of Table 1 accepts over these sources, so the model has the same certificates.
Lemmas 4 and 5 hold for it: if `w` sends every `s_i` to `f`, the window `r^(m+1) t w #` is
model-certified at its last byte, and it scans as two tokens, the second its final byte; and a
model-certified window has a model-certified prefix `P r^L t w #` with `L ≥ m + 1` and `w` a word
that sends every `s_i` to `f`. Hence a model-certified window exists, plain or witnessed, exactly
when some word sends every `s_i` to `f`, and when `ℓ` is the length of a shortest such word, a
shortest model-certified window, plain or witnessed, has `ℓ + m + 3` bytes. The automaton has
`|Q| + 2m + 6` states, and every state is live when `B` is strongly connected and `m ≥ 1`. -/
theorem theorem_6_shared_table {Q : Type} {m : ℕ} (δ : Q → Bool → Q) (s : Fin m → Q) (f : Q) :
    (∀ g, (aut (shared δ s f)).Word g ↔ (taut δ s f).Word g) ∧
      (∀ W o, (taut δ s f).ModelCertifies W o ↔ (aut (shared δ s f)).ModelCertifies W o) ∧
      (∀ w : List Bool, (∀ i, w.foldl δ (s i) = f) →
        (taut δ s f).ModelCertifies
          (List.replicate (m + 1) Sym.r ++ [Sym.t] ++ w.map Sym.x ++ [Sym.hash])
          ((List.replicate (m + 1) Sym.r ++ [Sym.t] ++ w.map Sym.x ++ [Sym.hash]).length - 1)) ∧
      (∀ w : List Bool,
        (taut δ s f).tok (List.replicate (m + 1) Sym.r ++ [Sym.t] ++ w.map Sym.x ++ [Sym.hash]) =
          [((), (List.replicate (m + 1) Sym.r ++ [Sym.t] ++ w.map Sym.x ++
            [Sym.hash]).length - 1), ((), 1)]) ∧
      (∀ W, (∃ o, (taut δ s f).ModelCertifies W o) →
        ∃ (P : List Sym) (L : ℕ) (w : List Bool),
          P ++ (List.replicate L Sym.r ++ [Sym.t] ++ w.map Sym.x ++ [Sym.hash]) <+: W ∧
            (taut δ s f).ModelCertifies
              (P ++ (List.replicate L Sym.r ++ [Sym.t] ++ w.map Sym.x ++ [Sym.hash]))
              ((P ++ (List.replicate L Sym.r ++ [Sym.t] ++ w.map Sym.x ++ [Sym.hash])).length - 1) ∧
            m + 1 ≤ L ∧ ∀ i, w.foldl δ (s i) = f) ∧
      ((∃ W o, (taut δ s f).ModelCertifies W o) ↔ ∃ w : List Bool, ∀ i, w.foldl δ (s i) = f) ∧
      ((∃ W o, (taut δ s f).ModelCertifies W o ∧ (taut δ s f).Occurs W) ↔
        ∃ w : List Bool, ∀ i, w.foldl δ (s i) = f) ∧
      (∀ ℓ, IsLeast {n | ∃ w : List Bool, (∀ i, w.foldl δ (s i) = f) ∧ w.length = n} ℓ →
        IsLeast {n | ∃ W o, (taut δ s f).ModelCertifies W o ∧ W.length = n} (ℓ + m + 3) ∧
          IsLeast {n | ∃ W o, (taut δ s f).ModelCertifies W o ∧
            (taut δ s f).Occurs W ∧ W.length = n}
            (ℓ + m + 3)) ∧
      (∀ [Finite Q], Nat.card (TSt Q m) = Nat.card Q + 2 * m + 6) ∧
      ((∀ p q : Q, ∃ w : List Bool, w.foldl δ p = q) → 1 ≤ m → ∀ q, (taut δ s f).Live q) := by
  refine ⟨word_shared δ s f, modelCertifies_shared δ s f, fun w hw ↦ ?_, fun w ↦ ?_, fun W h ↦ ?_,
    exists_modelCertifies_iff_shared δ s f, exists_witnessed_iff_shared δ s f,
    fun _ hℓ ↦ minimum_length_shared δ s f hℓ, card_tSt, live_all_shared δ s f⟩
  · rw [← block_eq]
    exact common_word_to_window_shared δ s f hw
  · rw [← block_eq]
    exact tok_block_shared δ s f w
  · obtain ⟨P, L, w, h1, h2, h3, h4⟩ := window_to_common_word_shared δ s f h
    rw [block_eq] at h1 h2
    exact ⟨P, L, w, h1, h2, h3, h4⟩

open SplitPoints.MarkedGraph in
/-- **Theorem 6** (Long windows), the upper bounds. No larger order is possible: over `n` live
states a shortest model-certified window has fewer than `K = 2 ^ n + n 2 ^ (n - 1)` bytes, by
Corollary 1, and a shortest witnessed one fewer than `K (n + 1) 2 ^ n`, the size of the product of
Theorem 10. -/
theorem theorem_6_upper_bounds [Finite σ] :
    ((∃ W o, A.ModelCertifies W o) → ∃ W o, A.ModelCertifies W o ∧
        W.length <
          2 ^ {q | A.Live q}.ncard + {q | A.Live q}.ncard * 2 ^ ({q | A.Live q}.ncard - 1)) ∧
      ((∃ W o, A.ModelCertifies W o ∧ A.Occurs W) → ∃ W o, A.ModelCertifies W o ∧ A.Occurs W ∧
        W.length <
          (2 ^ {q | A.Live q}.ncard + {q | A.Live q}.ncard * 2 ^ ({q | A.Live q}.ncard - 1)) *
          (({q | A.Live q}.ncard + 1) * 2 ^ {q | A.Live q}.ncard)) :=
  shortest_window_upper_bounds

/-! ## Section 7: Specializations -/

/-- **Theorem 7** (Specialization). For every byte `b`, the model certifies `(b, 0)` if and only if
`is_split_point(b)` holds: `b` is useful, no live state other than `q₀` has a `b`-transition into a
live state, and `q₀` is not re-entrant. -/
theorem theorem_7 (b : α) :
    A.ModelCertifies [b] 0 ↔
      (∃ q', A.step A.init b = some q' ∧ A.Live q') ∧
        (∀ q, A.Live q → (∃ q', A.step q b = some q' ∧ A.Live q') → q = A.init) ∧ ¬ A.ReEntrant :=
  modelCertifies_singleton

/-- **Theorem 7, the published certificate**. The predicate is the certificate of the split-points
paper, Definition 2, with the vacuously certified bytes withheld. -/
theorem theorem_7_predicate (b : α) :
    A.ModelCertifies [b] 0 ↔ A.Certified b ∧ ∃ q', A.step A.init b = some q' ∧ A.Live q' :=
  modelCertifies_singleton.trans isSplitPoint_iff

/-- **Section 7.1, the two quantifier readings**. A transition target that is co-accessible makes
its source co-accessible, so "reachable state with a live-target `b`-transition" and "live state
with a live-target `b`-transition" name the same states. -/
theorem section_7_1_quantifier_readings (q : σ) (b : α) :
    ((∃ u, A.run A.init u = some q) ∧ ∃ q', A.step q b = some q' ∧ A.Live q') ↔
      A.Live q ∧ ∃ q', A.step q b = some q' ∧ A.Live q' :=
  reachable_liveDefined_iff

/-- **Proposition 1** (Prefix codes), part 1. Let `X` be a prefix code read as a token set, and let
`W` be a window occurring in some word of `X*`, with origin `o`. Then `(W, o)` is certified if and
only if the split at the origin is synchronizing, every occurrence of `W` in a word of `X*` having a
factorization boundary there, and `W[o ..)` is a prefix of some codeword. -/
theorem proposition_1_part_1 (h : ∀ f g : List α, A.Word f → A.Word g → f <+: g → f = g)
    {W : List α} {o : ℕ}
    (hocc : ∃ (u v : List α) (fs : List (List α)), (∀ f ∈ fs, A.Word f) ∧ fs.flatten = u ++ W ++ v)
    (ho : o < W.length) :
    A.CertifiedWindow W o ↔
      (∀ (u v : List α) (fs : List (List α)), (∀ f ∈ fs, A.Word f) → fs.flatten = u ++ W ++ v →
          ∃ k, (fs.take k).flatten.length = u.length + o) ∧
        ∃ c, A.Word (W.drop o ++ c) :=
  PrefixCode.certifiedWindow_iff h hocc ho

/-- **Proposition 1** (Prefix codes), part 2. If `(y, z)` is a synchronizing pair with `z` nonempty
and `z = c₁ ⋯ c_m` its factorization into codewords, then `(y z, |y| + |c₁ ⋯ c_{m-1}|)` is
certified. Conversely, if `(W, o)` is certified, then `(W[0, o), W[o ..))` satisfies the
synchronizing-pair condition. -/
theorem proposition_1_part_2 (h : ∀ f g : List α, A.Word f → A.Word g → f <+: g → f = g) :
    (∀ (y cm : List α) (cs : List (List α)),
        (∀ u v : List α, A.InStar (u ++ y ++ (cs.flatten ++ cm) ++ v) →
          A.InStar (u ++ y) ∧ A.InStar ((cs.flatten ++ cm) ++ v)) →
        (∀ c ∈ cs, A.Word c) → A.Word cm →
        A.CertifiedWindow (y ++ (cs.flatten ++ cm)) (y.length + cs.flatten.length)) ∧
      ∀ (W : List α) (o : ℕ), A.CertifiedWindow W o →
        ∀ u v : List α, A.InStar (u ++ W.take o ++ W.drop o ++ v) →
          A.InStar (u ++ W.take o) ∧ A.InStar (W.drop o ++ v) :=
  ⟨fun _ _ _ hpair hcs hcm ↦ PrefixCode.certifiedWindow_of_syncPair h hpair hcs hcm,
    fun _ _ hcw ↦ PrefixCode.syncPair_of_certifiedWindow h hcw⟩

/-! ## Section 8: Strictness of the model -/

open SplitWindows.Examples SplitWindows.Examples.Sym in
/-- **Section 8, example one**. Over `{a, ab, b}` the window `ab` is a certified split window at
origin 0, witnessed, and the model refuses it: after `a` the cloud is the single pair carrying
origin 0, and after `ab` it holds the pair of `ab` at origin 0 and a competing pair at origin 1, the
segmentation `a`, `b` that greedy scanning never chooses. -/
theorem section_8_example_one :
    strictOne.Witnessed [a, b] 0 ∧ (¬ ∃ o, strictOne.ModelCertifies [a, b] o) ∧
      strictOne.cloud [a] = {p | p ∈ [([a], some 0)]} ∧
      strictOne.cloud [a, b] = {p | p ∈ [([a, b], some 0), ([b], some 1)]} :=
  ⟨strictOne_witnessed, strictOne_refused, trie_cloud_eq (by decide), strictOne_cloud⟩

open SplitWindows.Examples SplitWindows.Examples.Sym in
/-- **Section 8, example two**. Over `{ab, abc, c}` the window `abc` is a certified split window at
origin 0, witnessed, and the model refuses it: the competing origin arrives two bytes in, where the
accepting proper prefix `ab` seeds `c`. -/
theorem section_8_example_two :
    strictTwo.Witnessed [a, b, c] 0 ∧ (¬ ∃ o, strictTwo.ModelCertifies [a, b, c] o) ∧
      strictTwo.cloud [a, b, c] = {p | p ∈ [([a, b, c], some 0), ([c], some 2)]} :=
  ⟨strictTwo_witnessed, strictTwo_refused, strictTwo_cloud⟩

/-- **Corollary 3** (Non-vacuous strictness begins at length two). Let `b` be a byte occurring in
some completely tokenizable input. If the model refuses `(b, 0)`, then `(b, 0)` is not a certified
split window. -/
theorem corollary_3 {b : α} (hocc : ∃ u v : List α, A.Complete (u ++ [b] ++ v))
    (h : ¬ A.ModelCertifies [b] 0) :
    ¬ A.CertifiedWindow [b] 0 :=
  not_certifiedWindow_of_refused hocc h

/-- **Corollary 3, the occurrence hypothesis is necessary**. A byte no completely tokenizable input
contains satisfies Definition 1 vacuously while the model refuses its emptied cloud. -/
theorem corollary_3_vacuous {b : α} (h : ¬ ∃ u v : List α, A.Complete (u ++ [b] ++ v)) :
    A.CertifiedWindow [b] 0 ∧ ¬ A.ModelCertifies [b] 0 :=
  vacuous_byte h

/-! ## Section 9: What the cloud represents -/

/-- **Theorem 8** (Factorization semantics), first claim. For every non-empty window, `C_k = F(W)`:
a pair `(q, ω)` is in the cloud exactly when some word `x = u W v` has a factorization into words of
`X`, written `pre`, `f`, `post`, whose factor `f` covers the byte at `|u| + k - 1`, starts at
`s = |pre|`, has state `q` after the window's last byte, and `ω` is `before` when `s < |u|` and
`s - |u|` otherwise. -/
theorem theorem_8 {W : List α} (hW : W ≠ []) (p : σ × Option ℕ) :
    p ∈ A.cloud W ↔
      ∃ (u v : List α) (pre : List (List α)) (f : List α) (post : List (List α)),
        (∀ g ∈ pre ++ f :: post, A.Word g) ∧ (pre ++ f :: post).flatten = u ++ W ++ v ∧
          pre.flatten.length ≤ u.length + W.length - 1 ∧
            u.length + W.length - 1 < pre.flatten.length + f.length ∧
          A.run A.init ((u ++ W).drop pre.flatten.length) = some p.1 ∧
          p.2 = if pre.flatten.length < u.length then none else
            some (pre.flatten.length - u.length) :=
  mem_cloud_iff_inF hW

/-- **Theorem 8** (Factorization semantics), second claim. Over `n` live states, every pair of `C_k`
is realized by some `x = u W v` with `|u| ≤ n` and `|v| ≤ n - 1`. -/
theorem theorem_8_bounds (hfin : {q | A.Live q}.Finite) {W : List α} (hW : W ≠ [])
    {p : σ × Option ℕ} (hp : p ∈ A.cloud W) :
    ∃ u v : List α, u.length ≤ {q | A.Live q}.ncard ∧ v.length ≤ {q | A.Live q}.ncard - 1 ∧
      ∃ (pre : List (List α)) (f : List α) (post : List (List α)),
        (∀ g ∈ pre ++ f :: post, A.Word g) ∧ (pre ++ f :: post).flatten = u ++ W ++ v ∧
          pre.flatten.length ≤ u.length + W.length - 1 ∧
            u.length + W.length - 1 < pre.flatten.length + f.length ∧
          A.run A.init ((u ++ W).drop pre.flatten.length) = some p.1 ∧
          p.2 = if pre.flatten.length < u.length then none else
            some (pre.flatten.length - u.length) :=
  exists_realizedBy_of_mem_cloud hfin hW hp

/-- **Theorem 8** (Factorization semantics), third claim. `C_k` is non-empty exactly when `W` is a
factor of a word of `X*`. -/
theorem theorem_8_nonempty {W : List α} (hW : W ≠ []) :
    (A.cloud W).Nonempty ↔
      ∃ (u v : List α) (fs : List (List α)), (∀ f ∈ fs, A.Word f) ∧ fs.flatten = u ++ W ++ v :=
  cloud_nonempty_iff hW

/-- **Corollary 4** (What certification decides). Let `W` be a factor of a word of `X*`. The model
certifies `(W, o)` exactly when, in every factorization of every word of `X*` containing `W`, the
factor covering the occurrence's last byte begins `o` bytes into it. -/
theorem corollary_4 {W : List α} {o : ℕ}
    (hW : ∃ (u v : List α) (fs : List (List α)), (∀ f ∈ fs, A.Word f) ∧ fs.flatten = u ++ W ++ v) :
    A.ModelCertifies W o ↔
      o < W.length ∧
        ∀ (u v : List α) (fs : List (List α)), (∀ f ∈ fs, A.Word f) → fs.flatten = u ++ W ++ v →
        ∃ pre f post, fs = pre ++ f :: post ∧ pre.flatten.length = u.length + o ∧
          u.length + o ≤ u.length + W.length - 1 ∧
            u.length + W.length - 1 < u.length + o + f.length :=
  modelCertifies_iff_factorizations hW

/-- **Corollary 5** (Token kinds are immaterial). Two automata with the same token language `X`
give, on every window, clouds with the same set of origins. Hence they give the same certificates
and the same origins, and so the same shortest certified length. -/
theorem corollary_5 {σ' : Type*} {τ' : Type*} (B : Automaton α σ' τ')
    (h : ∀ f, A.Word f ↔ B.Word f) :
    (∀ (W : List α), W ≠ [] → ∀ ω : Option ℕ, (∃ q, (q, ω) ∈ A.cloud W) ↔ ∃ q, (q, ω) ∈ B.cloud W) ∧
      ∀ (W : List α) (o : ℕ), A.ModelCertifies W o ↔ B.ModelCertifies W o :=
  ⟨fun _ hW ω ↦ origins_eq_of_word_iff h hW ω, fun _ _ ↦ modelCertifies_congr h⟩

open SplitWindows.Examples in
/-- **Corollary 5, the example**. Give every binary word of length `k` its own token kind. The
automaton that keeps the kinds, with a state for every prefix, has `2 ^ (k + 1) - 1` live states,
some word tells any two of them apart, and it is minimal among those that keep the kinds: every
automaton with finitely many states that accepts the same words, each as the same kind, has at least
`2 ^ (k + 1) - 1` live states. The Boolean recognizer of the words of length `k` has `k + 1` live
states. Both have the same token language, and both give the same certificates. -/
theorem corollary_5_example (k : ℕ) :
    (∀ f, (kinds k).Word f ↔ (counter k).Word f) ∧
      ({q | (kinds k).Live q}.Finite ∧ {q | (kinds k).Live q}.ncard = 2 ^ (k + 1) - 1) ∧
      ({q | (counter k).Live q}.Finite ∧ {q | (counter k).Live q}.ncard = k + 1) ∧
      (∀ w, w.length = k → (kinds k).accept w = some w) ∧
      (∀ p p', (kinds k).Live p → (kinds k).Live p' → p ≠ p' →
        ∃ z, ((kinds k).run p z).bind (kinds k).accept ≠
          ((kinds k).run p' z).bind (kinds k).accept) ∧
      (∀ (σ' : Type v) (B : Automaton Bool σ' (List Bool)) [Finite σ'],
        (∀ w, (B.run B.init w).bind B.accept =
          ((kinds k).run (kinds k).init w).bind (kinds k).accept) →
        2 ^ (k + 1) - 1 ≤ {q | B.Live q}.ncard) ∧
      ∀ W o, (kinds k).ModelCertifies W o ↔ (counter k).ModelCertifies W o :=
  ⟨(kinds_counter k).1, ⟨(kinds_counter_finite k).1, (kinds_counter k).2.1⟩,
    ⟨(kinds_counter_finite k).2, (kinds_counter k).2.2.1⟩,
      (kinds_counter k).2.2.2.1, (kinds_counter k).2.2.2.2.1,
    fun _ B _ hB ↦ kinds_minimal k B hB, (kinds_counter k).2.2.2.2.2⟩

/-! ## Section 9.2: Where the model is exact -/

/-- **Corollary 6** (Exactness). Suppose every word of `X*` has exactly one factorization and every
word of `X*` is completely tokenizable. Then for every window the origins of the cloud are exactly
the covering origins over the completely tokenizable occurrences of `W`, with `before` standing for
every origin outside the window; the model certifies every witnessed certificate, and on an
occurring window it certifies nothing else. -/
theorem corollary_6
    (huniq : ∀ fs fs' : List (List α), (∀ f ∈ fs, A.Word f) →
    (∀ f ∈ fs', A.Word f) → fs.flatten = fs'.flatten →
      fs = fs')
    (hstar : ∀ fs : List (List α), (∀ f ∈ fs, A.Word f) → A.Complete fs.flatten) :
    (∀ (W : List α), W ≠ [] → ∀ ω : Option ℕ,
        (∃ q, (q, ω) ∈ A.cloud W) ↔
          ∃ (u v : List α) (s : ℕ), A.Complete (u ++ W ++ v) ∧
            A.Covers (u ++ W ++ v) s (u.length + W.length - 1) ∧
            ω = if s < u.length then none else some (s - u.length)) ∧
      (∀ (W : List α) (o : ℕ), A.Witnessed W o → A.ModelCertifies W o) ∧
      ∀ (W : List α) (o : ℕ), A.Occurs W → (A.ModelCertifies W o ↔ A.Witnessed W o) := by
  have hSE : A.ScanExact :=
    scanExact_iff_unique.2 ⟨huniq, by rintro x ⟨fs, hfs, rfl⟩; exact hstar fs hfs⟩
  exact ⟨fun _ hW ω ↦ hSE.origins hW ω, fun _ _ ↦
    hSE.modelCertifies, fun _ _ ↦ hSE.modelCertifies_iff⟩

/-- **Corollary 6, prefix codes**. Every prefix code satisfies the hypotheses. -/
theorem corollary_6_prefix_codes (h : ∀ f g : List α, A.Word f → A.Word g → f <+: g → f = g) :
    (∀ fs fs' : List (List α), (∀ f ∈ fs, A.Word f) →
      (∀ f ∈ fs', A.Word f) → fs.flatten = fs'.flatten →
        fs = fs') ∧
      ∀ fs : List (List α), (∀ f ∈ fs, A.Word f) → A.Complete fs.flatten := by
  obtain ⟨huniq, hstar⟩ := scanExact_iff_unique.1 (PrefixCode.noOverlap h).scanExact
  exact ⟨huniq, fun fs hfs ↦ hstar _ ⟨fs, hfs, rfl⟩⟩

open SplitWindows.Examples SplitWindows.Examples.Sym in
/-- **Corollary 6, the two examples**. `{a, ab}` and `ab*` satisfy the hypotheses and are not prefix
codes. -/
theorem corollary_6_examples :
    (exactOne.UniqueFactorization ∧ exactOne.StarComplete) ∧ ¬ exactOne.PrefixCode ∧
      (∀ f : List Sym, abStar.Word f ↔ ∃ n, f = a :: List.replicate n b) ∧
      (abStar.UniqueFactorization ∧ abStar.StarComplete) ∧ ¬ abStar.PrefixCode :=
  ⟨exactOne_hypotheses, exactOne_not_prefixCode, fun _ ↦
    abStar_word, abStar_hypotheses, abStar_not_prefixCode⟩

open SplitWindows.Examples SplitWindows.Examples.Sym in
/-- **Section 9.2, unique factorization alone is not enough**. Over `{a, ab, bb}` every word of `X*`
has one factorization. The window `ab` is a certified split window at origin 0, witnessed by the
input `ab`; yet `abb` factors as `a`, `bb`, covering the window's last byte with a factor beginning
at offset 1, so the model refuses the window, and `abb` is in `X*` and not completely tokenizable.
The set `{a, ab, b}` fails the other hypothesis, since `ab` has two factorizations. -/
theorem section_9_2_unique_not_enough :
    suffixOne.UniqueFactorization ∧ suffixOne.Witnessed [a, b] 0 ∧
      (suffixOne.Factors [[a], [b, b]] ∧ [[a], [b, b]].flatten = [] ++ [a, b] ++ [b] ∧
        FactorAt [[a], [b, b]] 1 1 ∧ ¬ suffixOne.Complete ([] ++ [a, b] ++ [b])) ∧
      (¬ ∃ o, suffixOne.ModelCertifies [a, b] o) ∧ ¬ suffixOne.StarComplete ∧
        ¬ strictOne.UniqueFactorization :=
  ⟨suffixOne_unique, suffixOne_witnessed, suffixOne_factorization,
    suffixOne_refused, suffixOne_not_starComplete,
    strictOne_not_unique⟩

/-- **Theorem 9** (The exact class), the equivalence. The following are equivalent for a token
language `X`: (1) every factorization of every word of `X*` is the scan of that word, which
succeeds, the scan emitting one token per factor, of the factor's length; (2) every word of `X*` has
exactly one factorization and every word of `X*` is completely tokenizable; (3) no word of `X` is a
word of `X` followed by a non-empty prefix of a word of `X*`. -/
theorem theorem_9 :
    ((∀ fs : List (List α), (∀ f ∈ fs, A.Word f) →
      (A.tok fs.flatten).map Prod.snd = fs.map List.length) ↔
        (∀ fs fs' : List (List α), (∀ f ∈ fs, A.Word f) →
          (∀ f ∈ fs', A.Word f) → fs.flatten = fs'.flatten →
          fs = fs') ∧
        ∀ x : List α,
          (∃ fs : List (List α), (∀ f ∈ fs, A.Word f) ∧ fs.flatten = x) → A.Complete x) ∧
      ((∀ fs : List (List α), (∀ f ∈ fs, A.Word f) →
        (A.tok fs.flatten).map Prod.snd = fs.map List.length) ↔
        ∀ u r z : List α, A.Word u → r ≠ [] → A.Word (u ++ r) →
          ¬ ∃ fs : List (List α), (∀ f ∈ fs, A.Word f) ∧ fs.flatten = r ++ z) :=
  ⟨scanExact_iff_unique, scanExact_iff_noOverlap⟩

/-- **Theorem 9** (The exact class), the obstruction. When condition (3) fails at `u ∈ X`, a
non-empty `r` with `u r ∈ X`, and `z` with `r z ∈ X*`, the word `u r z` is in `X*`, and its
factorization beginning with `u` is not its scan. -/
theorem theorem_9_obstruction {u r z : List α} {gs : List (List α)} (hu : A.Word u) (hr : r ≠ [])
    (hur : A.Word (u ++ r)) (hgs : ∀ g ∈ gs, A.Word g) (hflat : gs.flatten = r ++ z) :
    (∀ g ∈ u :: gs, A.Word g) ∧ (u :: gs).flatten = u ++ r ++ z ∧
      (A.tok (u :: gs).flatten).map Prod.snd ≠ (u :: gs).map List.length := by
  refine ⟨fun g hg ↦
    ?_, by rw [List.flatten_cons, hflat, List.append_assoc], not_isScan_of_overlap hu hr hur hflat⟩
  rcases List.mem_cons.1 hg with rfl | hg
  · exact hu
  · exact hgs g hg

/-- **Theorem 9** (The exact class), the automaton for `Pref₊(X*)`. A word is a non-empty prefix of
a word of `X*` exactly when it is non-empty and spelled by a path from `q₀` of the nondeterministic
automaton `P` over the live states, which follows `δ` and may reset to `q₀` before any byte read
from an accepting state: `A.PPath p r p'` is a path of `P` from `p` to `p'` that spells `r`. -/
theorem theorem_9_prefix_automaton (r : List α) :
    (r ≠ [] ∧ ∃ (z : List α) (fs : List (List α)), (∀ f ∈ fs, A.Word f) ∧ fs.flatten = r ++ z) ↔
      r ≠ [] ∧ ∃ p, A.PPath A.init r p :=
  prefPlus_iff

/-- **Theorem 9** (The exact class), the path steps of the automaton for `Pref₊(X*)`. A path of `P`
is empty, or begins with a transition of `δ` into a live state, or begins at an accepting state with
a transition of `δ` from `q₀` into a live state. -/
theorem theorem_9_prefix_automaton_steps (p p' : σ) (b : α) (r : List α) :
    (A.PPath p [] p' ↔ p = p') ∧
      (A.PPath p (b :: r) p' ↔
        ∃ p₁, A.Live p₁ ∧ A.PPath p₁ r p' ∧
          (A.step p b = some p₁ ∨ (A.Accepting p ∧ A.step A.init b = some p₁))) :=
  ⟨pPath_nil_iff, pPath_cons_iff⟩

/-- **Theorem 9** (The exact class), the returned words. Let the token automaton have `n` live
states and a start state that does not accept. When condition (3) fails there are `u ∈ X`, a
non-empty `r` with `u r ∈ X`, and `z` with `r z ∈ X*`, of total length at most `n² + 2n - 2`. -/
theorem theorem_9_returned_words (hfin : {q | A.Live q}.Finite) (h0 : ¬ A.Accepting A.init)
    (h : ¬ ∀ u r z : List α, A.Word u → r ≠ [] → A.Word (u ++ r) → ¬ A.InStar (r ++ z)) :
    ∃ u r z : List α, A.Word u ∧ r ≠ [] ∧ A.Word (u ++ r) ∧ A.InStar (r ++ z) ∧
      u.length + r.length + z.length ≤ {q | A.Live q}.ncard ^ 2 + 2 * {q | A.Live q}.ncard - 2 :=
  exists_overlap_le hfin h0 h

/-- **Theorem 9** (The exact class), the returned words one by one. With `n` live states, when
condition (3) fails the three words can be chosen with `|u| ≤ n`, with `|u| ≤ n - 1` when the start
state does not accept, with `|r| ≤ n²` and with `|z| ≤ n - 1`. With a start state that accepts the
total is at most `n² + 2n - 1`. -/
theorem theorem_9_returned_words_parts (hfin : {q | A.Live q}.Finite)
    (h : ¬ ∀ u r z : List α, A.Word u → r ≠ [] → A.Word (u ++ r) → ¬ A.InStar (r ++ z)) :
    ∃ u r z : List α, A.Word u ∧ r ≠ [] ∧ A.Word (u ++ r) ∧ A.InStar (r ++ z) ∧
      u.length ≤ {q | A.Live q}.ncard ∧ (¬ A.Accepting A.init → u.length < {q | A.Live q}.ncard) ∧
      r.length ≤ {q | A.Live q}.ncard ^ 2 ∧ z.length < {q | A.Live q}.ncard :=
  exists_overlap_parts hfin h

open SplitWindows.Examples SplitWindows.Examples.Sym in
/-- **Theorem 9, the obstructions of the examples**. The set `{a, ab, bb}` is outside the exact
class with the obstruction `abb`, `{a, ab, b}` with `ab`, and `{0, 00, 01}` with `00`, whose
factorization `0`, `0` the scan does not take. Each obstruction is a word `u` of `X`, a longer word
`u r` of `X`, and a factorization of `r z`: `bb` for `abb`, `b` for `ab`, and `0` for `00`. -/
theorem theorem_9_examples :
    (suffixOne.Word [a] ∧ suffixOne.Word ([a] ++ [b]) ∧ (∀ f ∈ [[b, b]], suffixOne.Word f) ∧
        ¬ ∀ fs : List (List Sym), (∀ f ∈ fs, suffixOne.Word f) →
          (suffixOne.tok fs.flatten).map Prod.snd = fs.map List.length) ∧
      (strictOne.Word [a] ∧ strictOne.Word ([a] ++ [b]) ∧ (∀ f ∈ [[b]], strictOne.Word f) ∧
        ¬ ∀ fs : List (List Sym), (∀ f ∈ fs, strictOne.Word f) →
          (strictOne.tok fs.flatten).map Prod.snd = fs.map List.length) ∧
      (vacuous.Word [n0] ∧ vacuous.Word ([n0] ++ [n0]) ∧ (∀ f ∈ [[n0]], vacuous.Word f) ∧
        (∀ f ∈ [[n0], [n0]], vacuous.Word f) ∧
        (vacuous.tok [[n0], [n0]].flatten).map Prod.snd ≠ [[n0], [n0]].map List.length ∧
        ¬ ∀ fs : List (List Sym), (∀ f ∈ fs, vacuous.Word f) →
          (vacuous.tok fs.flatten).map Prod.snd = fs.map List.length) :=
  ⟨⟨suffixOne_obstruction.1, suffixOne_obstruction.2.1, by decide, suffixOne_obstruction.2.2.2.2⟩,
    ⟨strictOne_obstruction.1, strictOne_obstruction.2.1, by decide, strictOne_obstruction.2.2.2.2⟩,
    ⟨vacuous_obstruction.1, vacuous_obstruction.2.1, by decide, vacuous_obstruction.2.2.2.2.2.1,
      vacuous_obstruction.2.2.2.2.2.2, vacuous_obstruction.2.2.2.2.1⟩⟩

/-- **Theorem 9, the comment obstruction**. A token set with a comment opener `s s`, comments that
run through the byte `t`, and a word of `X*` that begins with `t`, is outside the exact class: the
opener followed by `t` is a comment and a prefix of a whitespace run, which the scan reads as one
comment. With `s` the slash and `t` the tab this is the obstruction of a C-like token set with line
comments and whitespace runs. -/
theorem theorem_9_comment_obstruction {s t : α} {z : List α} {gs : List (List α)}
    (h₁ : A.Word [s, s]) (h₂ : A.Word [s, s, t]) (hgs : ∀ g ∈ gs, A.Word g)
    (hflat : gs.flatten = [t] ++ z) :
    (¬ ∀ fs : List (List α), (∀ f ∈ fs, A.Word f) →
      (A.tok fs.flatten).map Prod.snd = fs.map List.length) ∧
      (∀ g ∈ [s, s] :: gs, A.Word g) ∧ ([s, s] :: gs).flatten = [s, s] ++ [t] ++ z ∧
      (A.tok ([s, s] :: gs).flatten).map Prod.snd ≠ ([s, s] :: gs).map List.length := by
  obtain ⟨-, h, hf, hs⟩ := comment_obstruction h₁ h₂ hgs hflat
  exact ⟨h, hf, by rw [List.flatten_cons, hflat, List.append_assoc], hs⟩

/-! ## Section 9.3: A shortest witnessed window -/

open SplitPoints.MarkedGraph in
/-- **Lemma 6** (Factors), the segmentations. An input is completely tokenizable exactly when it
segments into accepted words such that no committed word extends, within the input, to a longer
accepted word from the same start. -/
theorem lemma_6_segmentation (x : List α) :
    A.Complete x ↔ ∃ fs : List (List α), fs.flatten = x ∧
      (∀ f ∈ fs, f ≠ [] ∧ ∃ q, A.run A.init f = some q ∧ A.Accepting q) ∧
      ∀ k f, fs[k]? = some f → ∀ g, g ≠ [] → f ++ g <+: (fs.drop k).flatten →
        ¬ (f ++ g ≠ [] ∧ ∃ q, A.run A.init (f ++ g) = some q ∧ A.Accepting q) :=
  complete_iff_exists_segmentation

open SplitPoints.MarkedGraph in
/-- **Lemma 6** (Factors), the armed-run automaton. Its states are a current token state or a fresh
boundary, together with the set of armed states. From `(c, S)` on the byte `b` the armed states move
in the live part of the token automaton to `S' = δ⁺(S, b)`, and the move is rejected when an armed
run accepts again; the current component, read from `q₀` at the fresh boundary, moves to a live
`q' = δ(c, b)`; the edge is marked exactly when it leaves the fresh boundary; and the successor is
`(q', S')` or, when `q'` accepts, the fresh boundary with `q'` armed. The initial state is the fresh
boundary with nothing armed, and the final states are those at the fresh boundary. -/
theorem lemma_6_automaton :
    (∀ (c : Option σ) (S : Set σ) (b : α) (m : Bool) (t : Option σ × Set σ),
      A.armed.Edge (c, S) b m t ↔
        (∀ a', A.Live a' → (∃ a ∈ S, A.step a b = some a') → ¬ A.Accepting a') ∧
          ∃ q', A.step (c.getD A.init) b = some q' ∧ A.Live q' ∧ m = c.isNone ∧
            (t = (some q', {a' | A.Live a' ∧ ∃ a ∈ S, A.step a b = some a'}) ∨
              (A.Accepting q' ∧
                t = (none, insert q' {a' | A.Live a' ∧ ∃ a ∈ S, A.step a b = some a'})))) ∧
      (∀ s, A.armed.Init s ↔ s = (none, ∅)) ∧ ∀ s, A.armed.Final s ↔ s.1 = none :=
  ⟨fun _ _ _ _ _ ↦ armed_edge_iff, fun _ ↦ Iff.rfl, fun _ ↦ Iff.rfl⟩

open SplitPoints.MarkedGraph in
/-- **Lemma 6** (Factors), the automaton recognizes exactly `𝒢`. A path from the initial state to a
final state spells `x` with the marks `ms` exactly when `x` is completely tokenizable and, for every
offset `i` of `x`, the edge at byte `i` is marked exactly when `i` is a token boundary of the scan
of `x`, that is, when a token begins just before that byte. So the accepted words are the completely
tokenizable inputs, and the marks of an accepting path are determined by the word it spells. -/
theorem lemma_6_recognizes (x : List α) (ms : List Bool) :
    ((∃ s t, s = ((none : Option σ), (∅ : Set σ)) ∧ t.1 = none ∧ A.armed.Path s x ms t) ↔
        A.Complete x ∧ ms.length = x.length ∧ ∀ i, i < x.length →
          (ms[i]? = some true ↔ A.Boundary x i)) ∧
      ((∃ ms', A.armed.Accepts x ms') ↔ A.Complete x) ∧
      ∀ ms', A.armed.Accepts x ms → A.armed.Accepts x ms' → ms = ms' :=
  ⟨armed_accepts_iff_forall, armed_acceptsWord_iff, fun _ ↦ armed_accepts_unique⟩

open SplitPoints.MarkedGraph in
/-- **Lemma 6** (Factors), the states. For `n` live states there are exactly `(n + 1) 2 ^ n` pairs
of a live state or the fresh boundary with a set of live states; every edge of the automaton enters
such a pair, so the automaton reaches at most `(n + 1) 2 ^ n` states and its trim `Z` has at most
that many. -/
theorem lemma_6_state_count [Finite σ] :
    {s : Option σ × Set σ | (∀ q, s.1 = some q → A.Live q) ∧ s.2 ⊆ {q | A.Live q}}.Finite ∧
      {s : Option σ × Set σ | (∀ q, s.1 = some q → A.Live q) ∧ s.2 ⊆ {q | A.Live q}}.ncard =
        ({q | A.Live q}.ncard + 1) * 2 ^ {q | A.Live q}.ncard ∧
      (∀ s b m t, A.armed.Edge s b m t → (∀ q, t.1 = some q → A.Live q) ∧ t.2 ⊆ {q | A.Live q}) ∧
      {s | ∃ i W ms, A.armed.Init i ∧ A.armed.Path i W ms s}.Finite ∧
      {s | ∃ i W ms, A.armed.Init i ∧ A.armed.Path i W ms s}.ncard ≤
        ({q | A.Live q}.ncard + 1) * 2 ^ {q | A.Live q}.ncard ∧
      {s | A.armed.Retained s}.Finite ∧
      {s | A.armed.Retained s}.ncard ≤ ({q | A.Live q}.ncard + 1) * 2 ^ {q | A.Live q}.ncard :=
  ⟨Set.toFinite _, ncard_armedStates, fun _ _ _ _ ↦
    armed_edge_mem, Set.toFinite _, ncard_armed_reach_le,
    Set.toFinite _, ncard_armed_retained_le⟩

open SplitPoints.MarkedGraph in
/-- **Lemma 6** (Factors). Let `Z` be the armed-run automaton trimmed to the states reachable from
its start and co-accessible to its accepting states, and `Fact(Z)` be `Z` with every retained state
initial and accepting. Then `Fact(Z)` accepts exactly the factors of completely tokenizable inputs.
-/
theorem lemma_6 (W : List α) :
    ((∃ ms, A.armed.fact.Accepts W ms) ↔ ∃ u v : List α, A.Complete (u ++ W ++ v)) ∧
      ∀ ms, A.armed.fact.Accepts W ms ↔
        ∃ s t, A.armed.Retained s ∧ A.armed.Retained t ∧ A.armed.Path s W ms t :=
  ⟨armed_fact_acceptsWord_iff, fun _ ↦ fact_accepts⟩

open SplitPoints.MarkedGraph in
/-- **Lemma 6** (Factors), with the marks. A path of `Z` between retained states spells `W` with the
marks `ms`, from a state at the fresh boundary or not as `e₀` says to one at the fresh boundary or
not as `e₁` says, exactly when some completely tokenizable input `u W v` has, at that occurrence, a
token boundary at gap `g` of `W` exactly when `ms` marks byte `g`, for every gap `g` before the
last, a boundary at gap `0` or not as `e₀` says, and a boundary at gap `|W|` or not as `e₁` says. -/
theorem lemma_6_marks (W : List α) (ms : List Bool) (e₀ e₁ : Bool) :
    (∃ s t, A.armed.Retained s ∧ A.armed.Retained t ∧ A.armed.Path s W ms t ∧ s.1.isNone = e₀ ∧
        t.1.isNone = e₁) ↔
      ∃ u v : List α, A.Complete (u ++ W ++ v) ∧
        (ms.length = W.length ∧ ∀ g, g < W.length →
          (ms[g]? = some true ↔ A.Boundary (u ++ W ++ v) (u.length + g))) ∧
        (e₀ = true ↔ A.Boundary (u ++ W ++ v) u.length) ∧
        (e₁ = true ↔ A.Boundary (u ++ W ++ v) (u.length + W.length)) :=
  armed_spelled_ends_iff_forall

open SplitPoints.MarkedGraph in
/-- **Lemma 6** (Factors), the last marked edge. On an accepting path that spells `u W v`, with `W`
non-empty, the last marked edge of the sub-path over `W` locates the start of the token covering the
last byte of the occurrence: the edge at byte `o` of `W` is marked and no later edge of the sub-path
is, exactly when that token begins at gap `o`. -/
theorem lemma_6_origin (u W v : List α) (ms : List Bool) (h : A.armed.Accepts (u ++ W ++ v) ms)
    (hW : W ≠ []) (o : ℕ) :
    (((ms.drop u.length).take W.length)[o]? = some true ∧
        ∀ j, o < j → ((ms.drop u.length).take W.length)[j]? ≠ some true) ↔
      A.Covers (u ++ W ++ v) (u.length + o) (u.length + W.length - 1) :=
  armed_hasOrigin_iff h hW o

open SplitPoints.MarkedGraph in
/-- **Lemma 6** (Factors), the general form. In every marked graph, a path between states retained
by the trim spells `W` with the marks `ms` exactly when `W` is a factor of an accepted word and `ms`
are the marks of the middle of an accepting path; and the trim accepts what the graph accepts. -/
theorem lemma_6_general {μ : Type*} {ι : Type*} (G : MarkedGraph α μ ι) (W : List α) (ms : List μ) :
    ((∃ s t, G.Retained s ∧ G.Retained t ∧ G.Path s W ms t) ↔
        ∃ U V mu mv, mu.length = U.length ∧ ms.length = W.length ∧
          G.Accepts (U ++ W ++ V) (mu ++ ms ++ mv)) ∧
      (G.trim.Accepts W ms ↔ G.Accepts W ms) :=
  ⟨spelled_iff, trim_accepts⟩

open SplitPoints.MarkedGraph in
/-- **Theorem 10** (Witnessed synthesis), the two components. The chosen-origin automaton of Theorem
4 is read as a graph whose edges are its transitions, with the initial state `U(Q⁺)` and the final
states `V(∅, q)`; its paths are the runs of the automaton. `Fact(Z)` is the armed-run automaton
trimmed, with every retained state initial and final. The product reads one byte in both. -/
theorem theorem_10_product :
    (∀ (s t : ChosenState σ) (b : α) (m : Unit), A.chosenGraph.Edge s b m t ↔ A.ChosenStep s b t) ∧
      (∀ s, A.chosenGraph.Init s ↔ s = ChosenState.U {q | A.Live q}) ∧
      (∀ s, A.chosenGraph.Final s ↔ ∃ q, s = ChosenState.V ∅ q) ∧
      (∀ (s t : ChosenState σ) (W : List α) (ms : List Unit),
        A.chosenGraph.Path s W ms t ↔ ms.length = W.length ∧ ∃ ts, A.ChosenRun s W ts t) ∧
      (∀ s, A.armed.fact.Init s ↔ A.armed.Retained s) ∧
        (∀ s, A.armed.fact.Final s ↔ A.armed.Retained s) ∧
      (∀ s b m t, A.armed.fact.Edge s b m t ↔
        A.armed.Retained s ∧ A.armed.Edge s b m t ∧ A.armed.Retained t) ∧
      A.synth = A.chosenGraph.prod A.armed.fact :=
  ⟨fun _ _ _ _ ↦ Iff.rfl, fun _ ↦ Iff.rfl, fun _ ↦ Iff.rfl, fun _ _ _ _ ↦
    chosenGraph_path_iff, fun _ ↦ Iff.rfl,
    fun _ ↦ Iff.rfl, fun _ _ _ _ ↦ Iff.rfl, rfl⟩

open SplitPoints.MarkedGraph in
/-- **Theorem 10** (Witnessed synthesis). The product of the chosen-origin automaton with `Fact(Z)`
accepts exactly the witnessed model certificates: the windows the model certifies that occur in a
completely tokenizable input. An accepted window has one certified origin and a completely
tokenizable input `u W v` in which the token covering the last byte of the occurrence begins at that
origin. With `n` live states and `K = 2 ^ n + n 2 ^ (n - 1)`, the product reaches at most
`K (n + 1) 2 ^ n` states. If a witnessed model certificate exists, a shortest one exists, with its
origin and such an input, and it has fewer than `K (n + 1) 2 ^ n` bytes; and if no window below that
length is a witnessed model certificate, none is at any length. -/
theorem theorem_10 [Finite σ] :
    (∀ W : List α, (A.chosenGraph.prod A.armed.fact).AcceptsWord W ↔
      (∃ o, A.ModelCertifies W o) ∧ A.Occurs W) ∧
      (∀ W : List α, (A.chosenGraph.prod A.armed.fact).AcceptsWord W →
        ∃ o, A.ModelCertifies W o ∧ (∀ o', A.ModelCertifies W o' → o' = o) ∧
          ∃ u v : List α, A.Complete (u ++ W ++ v) ∧
            A.Covers (u ++ W ++ v) (u.length + o) (u.length + W.length - 1)) ∧
      {s | (A.chosenGraph.prod A.armed.fact).Reach s}.Finite ∧
      {s | (A.chosenGraph.prod A.armed.fact).Reach s}.ncard ≤
        (2 ^ {q | A.Live q}.ncard + {q | A.Live q}.ncard * 2 ^ ({q | A.Live q}.ncard - 1)) *
          (({q | A.Live q}.ncard + 1) * 2 ^ {q | A.Live q}.ncard) ∧
      ((∃ W o, A.ModelCertifies W o ∧ A.Occurs W) →
        ∃ (W : List α) (o : ℕ) (u v : List α), A.ModelCertifies W o ∧ A.Complete (u ++ W ++ v) ∧
          A.Covers (u ++ W ++ v) (u.length + o) (u.length + W.length - 1) ∧
          (∀ W' o', A.ModelCertifies W' o' → A.Occurs W' → W.length ≤ W'.length) ∧
          W.length <
            (2 ^ {q | A.Live q}.ncard + {q | A.Live q}.ncard * 2 ^ ({q | A.Live q}.ncard - 1)) *
            (({q | A.Live q}.ncard + 1) * 2 ^ {q | A.Live q}.ncard)) ∧
      ((∀ W o, W.length <
            (2 ^ {q | A.Live q}.ncard + {q | A.Live q}.ncard * 2 ^ ({q | A.Live q}.ncard - 1)) *
            (({q | A.Live q}.ncard + 1) * 2 ^ {q | A.Live q}.ncard) →
          ¬ (A.ModelCertifies W o ∧ A.Occurs W)) →
        ∀ W o, ¬ (A.ModelCertifies W o ∧ A.Occurs W)) :=
  ⟨fun _ ↦ synth_acceptsWord_iff, fun _ ↦
    synth_acceptsWord_data, Set.toFinite _, ncard_synth_reach_le,
    exists_shortest_witnessed_modelCertifies, not_witnessed_modelCertifies_of_short⟩

open SplitPoints.MarkedGraph in
/-- **Theorem 10** (Witnessed synthesis), the origin. The chosen-origin component gives the origin:
on an accepting path of the product over a window certified at `o`, that component is in a `U` state
after the byte at offset `i` exactly when `i` lies before `o`, so it leaves `U` on the byte at the
origin. -/
theorem theorem_10_origin (W : List α) (o : ℕ) (hc : A.ModelCertifies W o)
    (s r t : ChosenState σ × (Option σ × Set σ)) (ms : List (Unit × Bool)) (i : ℕ)
    (hi : i < W.length) (hs : (A.chosenGraph.prod A.armed.fact).Init s)
    (ht : (A.chosenGraph.prod A.armed.fact).Final t)
    (h₁ : (A.chosenGraph.prod A.armed.fact).Path s (W.take (i + 1)) (ms.take (i + 1)) r)
    (h₂ : (A.chosenGraph.prod A.armed.fact).Path r (W.drop (i + 1)) (ms.drop (i + 1)) t) :
    (∃ S, r.1 = ChosenState.U S) ↔ i < o :=
  synth_path_origin hc hi hs ht h₁ h₂

open SplitPoints.MarkedGraph SplitWindows.Examples SplitWindows.Examples.Sym in
/-- **Theorem 10, an instance**. The paper has no example here: this item instantiates the
statements above over `{0, 00, 01}`, the token set of the vacuous window of Section 2. The product
accepts the window `10`. The chosen-origin automaton accepts `1001`, which the model certifies, and
the product rejects it: no completely tokenizable input contains it. -/
theorem theorem_10_example :
    (vacuous.chosenGraph.prod vacuous.armed.fact).AcceptsWord [n1, n0] ∧
      vacuous.chosenGraph.AcceptsWord [n1, n0, n0, n1] ∧
      ¬ (vacuous.chosenGraph.prod vacuous.armed.fact).AcceptsWord [n1, n0, n0, n1] :=
  vacuous_synth

/-! ## Section 9.4: Whether the model misses a certificate -/

/-- **Theorem 11** (Global completeness), the characterization in semantic terms. The model misses
`(W, o)`, a witnessed certificate it refuses, exactly when `W` occurs in a completely tokenizable
input, every such occurrence has origin `o`, and some factorization of a word of `X*` covers the
last byte of an occurrence of `W` from another origin. -/
theorem theorem_11_characterization {W : List α} {o : ℕ} :
    (A.Witnessed W o ∧ ¬ A.ModelCertifies W o) ↔
      A.Occurs W ∧ A.CertifiedWindow W o ∧ ∃ p, A.InF W p ∧ p.2 ≠ some o :=
  missed_iff

open SplitPoints.MarkedGraph in
/-- **Theorem 11** (Global completeness), the candidates of `Z`. A path spelling `W` has origin `o`
when its edge at byte `o` is marked and no later edge is; `Occ_Z` holds the candidates `(W, o)` some
path of `Z` spells and `Bad_Z` those some path of `Z` spells without having origin `o`. A candidate
is in `Occ_Z` and outside `Bad_Z` exactly when it is a witnessed certificate: `W` occurs in some
completely tokenizable input and every occurrence has origin `o`. -/
theorem theorem_11_occ_bad_Z (W : List α) (o : ℕ) :
    ((o < W.length ∧ ∃ ms s t, A.armed.Retained s ∧ A.armed.Retained t ∧ A.armed.Path s W ms t) ∧
        ¬ (o < W.length ∧
          ∃ ms, (∃ s t, A.armed.Retained s ∧ A.armed.Retained t ∧ A.armed.Path s W ms t) ∧
          ¬ (ms[o]? = some true ∧ ∀ j, o < j → ms[j]? ≠ some true))) ↔
      (o < W.length ∧ ∀ u v : List α, A.Complete (u ++ W ++ v) →
        A.Covers (u ++ W ++ v) (u.length + o) (u.length + W.length - 1)) ∧
      ∃ u v : List α, A.Complete (u ++ W ++ v) :=
  armed_occ_and_not_bad_iff

open SplitPoints.MarkedGraph in
/-- **Theorem 11** (Global completeness), the graph `Φ`. Its states are the live states and a fresh
boundary. It has an unmarked edge from a live `p` on `b` to `δ(p, b)` for every live transition and,
for every byte `b` with `δ(q₀, b)` live, a marked edge to `δ(q₀, b)` from every accepting live state
and from the fresh boundary. Its initial state is the fresh boundary and its final states are the
accepting live states. -/
theorem theorem_11_phi :
    (∀ (s : Option σ) (b : α) (m : Bool) (t : Option σ),
      A.phi.Edge s b m t ↔ ∃ q, A.Live q ∧ t = some q ∧
        ((m = false ∧ ∃ p, s = some p ∧ A.Live p ∧ A.step p b = some q) ∨
          (m = true ∧ A.step A.init b = some q ∧
            (s = none ∨ ∃ p, s = some p ∧ A.Live p ∧ A.Accepting p)))) ∧
      (∀ s, A.phi.Init s ↔ s = none) ∧ ∀ s,
        A.phi.Final s ↔ ∃ p, s = some p ∧ A.Live p ∧ A.Accepting p :=
  ⟨fun _ _ _ _ ↦ Iff.rfl, fun _ ↦ Iff.rfl, fun _ ↦ Iff.rfl⟩

open SplitPoints.MarkedGraph in
/-- **Theorem 11** (Global completeness), the accepting paths of `Φ`. They are exactly the
factorizations of the non-empty words of `X*`: a path from the fresh boundary to a final state
spells `x` with the marks `ms` exactly when `x` is not empty and some factorization of `x` into
words of `X` has a factor beginning at byte `g` exactly when `ms` marks byte `g`, for every byte `g`
of `x`. -/
theorem theorem_11_phi_accepting (x : List α) (ms : List Bool) :
    (∃ s t, A.phi.Init s ∧ A.phi.Final t ∧ A.phi.Path s x ms t) ↔
      x ≠ [] ∧ ∃ fs : List (List α), (∀ f ∈ fs, A.Word f) ∧ fs.flatten = x ∧ ms.length = x.length ∧
        ∀ g, g < x.length → (ms[g]? = some true ↔ FactorAt fs g g) :=
  phi_accepts_iff_forall

open SplitPoints.MarkedGraph in
/-- **Theorem 11** (Global completeness), the paths of the trimmed `Φ`. Its paths between retained
states are exactly the factors of the non-empty words of `X*`, with the factor starts they contain
marked: such a path spells `W` with the marks `ms` exactly when some non-empty factorization of a
word `u W v` into words of `X` has a factor beginning at byte `g` of the occurrence exactly when
`ms` marks byte `g`, for every byte `g` of `W`. -/
theorem theorem_11_phi_factors (W : List α) (ms : List Bool) :
    (∃ s t, A.phi.Retained s ∧ A.phi.Retained t ∧ A.phi.Path s W ms t) ↔
      ∃ (u v : List α) (fs : List (List α)), fs ≠ [] ∧
        (∀ f ∈ fs, A.Word f) ∧ fs.flatten = u ++ W ++ v ∧
        ms.length = W.length ∧
        ∀ g, g < W.length → (ms[g]? = some true ↔ FactorAt fs (u.length + g) (u.length + g)) :=
  phi_spelled_iff_forall

open SplitPoints.MarkedGraph in
/-- **Theorem 11** (Global completeness), the state count of `Φ`. For `n` live states the trimmed
`Φ` has at most `n + 1` states, and the trimmed `Z` at most `(n + 1) 2 ^ n`. -/
theorem theorem_11_state_counts [Finite σ] :
    ({s | A.phi.Retained s}.Finite ∧ {s | A.phi.Retained s}.ncard ≤ {q | A.Live q}.ncard + 1) ∧
      {s | A.armed.Retained s}.Finite ∧
      {s | A.armed.Retained s}.ncard ≤ ({q | A.Live q}.ncard + 1) * 2 ^ {q | A.Live q}.ncard :=
  ⟨⟨Set.toFinite _, ncard_phi_retained_le⟩, Set.toFinite _, ncard_armed_retained_le⟩

open SplitPoints.MarkedGraph in
/-- **Theorem 11** (Global completeness), the candidates of `Φ`. A candidate `(W, o)` is in `Bad_Φ`,
some path of the trimmed `Φ` spells `W` without having origin `o`, exactly when `o` is an offset of
`W` and some factorization of a word of `X*` that contains `W` covers the last byte of the
occurrence by a factor that does not begin `o` bytes into it, which by Theorem 8 says that the cloud
of `W` carries an origin other than `o`. -/
theorem theorem_11_bad_phi (W : List α) (o : ℕ) :
    (A.phi.Bad W o ↔
      o < W.length ∧ ∃ ms, (∃ s t, A.phi.Retained s ∧ A.phi.Retained t ∧ A.phi.Path s W ms t) ∧
        ¬ (ms[o]? = some true ∧ ∀ j, o < j → ms[j]? ≠ some true)) ∧
      (A.phi.Bad W o ↔ o < W.length ∧ ∃ (u v : List α) (fs : List (List α)), (∀ f ∈ fs, A.Word f) ∧
        fs.flatten = u ++ W ++ v ∧ ¬ FactorAt fs (u.length + o) (u.length + W.length - 1)) ∧
      (A.phi.Bad W o ↔ o < W.length ∧ ∃ p ∈ A.cloud W, p.2 ≠ some o) :=
  ⟨Iff.rfl, phi_bad_iff, phi_bad_iff_cloud⟩

open SplitPoints.MarkedGraph in
/-- **Theorem 11** (Global completeness), the characterization. The model misses `(W, o)`, a
witnessed certificate it refuses, exactly when `(W, o)` is in `Occ_Z`, in `Bad_Φ` and outside
`Bad_Z`. -/
theorem theorem_11_missed (W : List α) (o : ℕ) :
    (A.Witnessed W o ∧ ¬ A.ModelCertifies W o) ↔
      A.armed.Occ W o ∧ A.phi.Bad W o ∧ ¬ A.armed.Bad W o :=
  missed_iff_occ_bad

open SplitPoints.MarkedGraph in
/-- **Theorem 11** (Global completeness), the observer. It reads a window with one byte marked and
holds, before the mark, one set of states per graph, initially every retained state, moved along
every edge of the trimmed graph that reads the byte; at the marked byte an edge from the set goes to
the right set when marked and to the wrong set otherwise; after it the new right set is the set of
ends of the unmarked edges from the right set, and the new wrong set is the set of ends of all edges
from the wrong set together with the ends of the marked edges from the right set. -/
theorem theorem_11_observer {ι κ : Type*} (G : MarkedGraph α Bool ι) (H : MarkedGraph α Bool κ) :
    obsInit G H = .inl ({s | G.Retained s}, {s | H.Retained s}) ∧
      (∀ (S : Set ι × Set κ) (b : α), obsStep G H (.inl S) b false =
        .inl ({t | ∃ s ∈ S.1, ∃ m, G.trim.Edge s b m t},
          {t | ∃ s ∈ S.2, ∃ m, H.trim.Edge s b m t})) ∧
      (∀ (S : Set ι × Set κ) (b : α), obsStep G H (.inl S) b true =
        .inr (({t | ∃ s ∈ S.1, G.trim.Edge s b true t}, {t | ∃ s ∈ S.1, G.trim.Edge s b false t}),
          ({t | ∃ s ∈ S.2, H.trim.Edge s b true t}, {t | ∃ s ∈ S.2, H.trim.Edge s b false t}))) ∧
      (∀ (P : (Set ι × Set ι) × (Set κ × Set κ)) (b : α) (m : Bool), obsStep G H (.inr P) b m =
        .inr (({t | ∃ s ∈ P.1.1, G.trim.Edge s b false t},
            {t | ∃ s ∈ P.1.2, ∃ m, G.trim.Edge s b m t} ∪
              {t | ∃ s ∈ P.1.1, G.trim.Edge s b true t}),
          ({t | ∃ s ∈ P.2.1, H.trim.Edge s b false t},
            {t | ∃ s ∈ P.2.2, ∃ m, H.trim.Edge s b m t} ∪
              {t | ∃ s ∈ P.2.1, H.trim.Edge s b true t}))) ∧
      (∀ (w₁ : List α) (b : α) (w₂ : List α), observe G H (w₁ ++ b :: w₂) w₁.length =
        w₂.foldl (fun st c ↦ obsStep G H st c false)
          (obsStep G H (w₁.foldl (fun st c ↦ obsStep G H st c false) (obsInit G H)) b true)) ∧
      ∀ (W : List α) (o : ℕ), W.length ≤ o →
        observe G H W o = W.foldl (fun st c ↦ obsStep G H st c false) (obsInit G H) :=
  ⟨rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ obsRun_append_cons _ _ _ _,
    fun _ _ h ↦ obsRun_of_le _ h⟩

open SplitPoints.MarkedGraph in
/-- **Theorem 11** (Global completeness), the observer's sets. Before the mark the observer holds,
for each graph, the ends of the paths between retained states that spell the word read so far. After
the mark it holds the right set, the ends of the paths that spell the word read so far and have
origin `o`, and the wrong set, the ends of those that do not. -/
theorem theorem_11_observer_invariant {ι κ : Type*} (G : MarkedGraph α Bool ι)
    (H : MarkedGraph α Bool κ) (W : List α) (o : ℕ) :
    (W.length ≤ o → observe G H W o =
        .inl ({t | ∃ s ms, G.Retained s ∧ G.Retained t ∧ G.Path s W ms t},
          {t | ∃ s ms, H.Retained s ∧ H.Retained t ∧ H.Path s W ms t})) ∧
      (o < W.length → observe G H W o =
        .inr (({t | ∃ s ms, G.Retained s ∧ G.Retained t ∧ G.Path s W ms t ∧ HasOrigin ms o},
            {t | ∃ s ms, G.Retained s ∧ G.Retained t ∧ G.Path s W ms t ∧ ¬ HasOrigin ms o}),
          ({t | ∃ s ms, H.Retained s ∧ H.Retained t ∧ H.Path s W ms t ∧ HasOrigin ms o},
            {t | ∃ s ms, H.Retained s ∧ H.Retained t ∧ H.Path s W ms t ∧ ¬ HasOrigin ms o}))) :=
  ⟨observe_of_le, observe_of_lt⟩

open SplitPoints.MarkedGraph in
/-- **Theorem 11** (Global completeness), the observer's acceptance. At the end of the window,
`(W, o)` is missed exactly when the observer of `Z` and `Φ` is past the mark with the right set of
`Z` not empty, the wrong set of `Z` empty and the wrong set of `Φ` not empty. -/
theorem theorem_11_observer_accepts (W : List α) (o : ℕ) :
    (∃ P : (Set (Option σ × Set σ) × Set (Option σ × Set σ)) × (Set (Option σ) × Set (Option σ)),
        observe A.armed A.phi W o = .inr P ∧ P.1.1.Nonempty ∧ P.1.2 = ∅ ∧ P.2.2.Nonempty) ↔
      A.Witnessed W o ∧ ¬ A.ModelCertifies W o :=
  observer_accepts_iff

open SplitPoints.MarkedGraph in
/-- **Theorem 11** (Global completeness), the observer's states. A state of the observer is one
subset of the retained states of each graph or two of each. With `N` and `f` retained states of `Z`
and `Φ` there are exactly `2 ^ (N + f) + 4 ^ (N + f)` such states, the observer is in one of them
after every window, and so the states it can be in are finitely many and number at most that, and at
most the same with `(n + 1) 2 ^ n` for `N` and `n + 1` for `f`, for `n` live states. -/
theorem theorem_11_observer_states [Finite σ] :
    (Sum.inl '' (𝒫 {s | A.armed.Retained s} ×ˢ 𝒫 {s | A.phi.Retained s}) ∪
        Sum.inr '' ((𝒫 {s | A.armed.Retained s} ×ˢ 𝒫 {s | A.armed.Retained s}) ×ˢ
          (𝒫 {s | A.phi.Retained s} ×ˢ 𝒫 {s | A.phi.Retained s})) :
        Set (ObsState (Option σ × Set σ) (Option σ))).Finite ∧
      (Sum.inl '' (𝒫 {s | A.armed.Retained s} ×ˢ 𝒫 {s | A.phi.Retained s}) ∪
        Sum.inr '' ((𝒫 {s | A.armed.Retained s} ×ˢ 𝒫 {s | A.armed.Retained s}) ×ˢ
          (𝒫 {s | A.phi.Retained s} ×ˢ 𝒫 {s | A.phi.Retained s})) :
        Set (ObsState (Option σ × Set σ) (Option σ))).ncard =
        2 ^ ({s | A.armed.Retained s}.ncard + {s | A.phi.Retained s}.ncard) +
          4 ^ ({s | A.armed.Retained s}.ncard + {s | A.phi.Retained s}.ncard) ∧
      (∀ W o, observe A.armed A.phi W o ∈
        (Sum.inl '' (𝒫 {s | A.armed.Retained s} ×ˢ 𝒫 {s | A.phi.Retained s}) ∪
          Sum.inr '' ((𝒫 {s | A.armed.Retained s} ×ˢ 𝒫 {s | A.armed.Retained s}) ×ˢ
            (𝒫 {s | A.phi.Retained s} ×ˢ 𝒫 {s | A.phi.Retained s})) :
          Set (ObsState (Option σ × Set σ) (Option σ)))) ∧
      {st | ∃ W o, observe A.armed A.phi W o = st}.Finite ∧
      {st | ∃ W o, observe A.armed A.phi W o = st}.ncard ≤
        2 ^ ({s | A.armed.Retained s}.ncard + {s | A.phi.Retained s}.ncard) +
          4 ^ ({s | A.armed.Retained s}.ncard + {s | A.phi.Retained s}.ncard) ∧
      {st | ∃ W o, observe A.armed A.phi W o = st}.ncard ≤
        2 ^ (({q | A.Live q}.ncard + 1) * 2 ^ {q | A.Live q}.ncard + ({q | A.Live q}.ncard + 1)) +
          4 ^ (({q | A.Live q}.ncard + 1) * 2 ^ {q | A.Live q}.ncard +
            ({q | A.Live q}.ncard + 1)) :=
  ⟨Set.toFinite _, ncard_observer_states.1, ncard_observer_states.2,
    Set.toFinite _, ncard_observer_le,
    ncard_observer_le_liveBound⟩

open SplitPoints.MarkedGraph in
/-- **Theorem 11** (Global completeness), the decision. Every missed window has a missed window of
fewer bytes than the observer has states, so the model is globally complete exactly when it misses
no window of length below `2 ^ (N + f) + 4 ^ (N + f)`, and exactly when it misses none of length
below the same bound with `(n + 1) 2 ^ n` for `N` and `n + 1` for `f`. -/
theorem theorem_11_decision [Finite σ] :
    (∀ W o, A.Witnessed W o ∧ ¬ A.ModelCertifies W o →
        ∃ W' o', (A.Witnessed W' o' ∧ ¬ A.ModelCertifies W' o') ∧
          W'.length < 2 ^ ({s | A.armed.Retained s}.ncard + {s | A.phi.Retained s}.ncard) +
            4 ^ ({s | A.armed.Retained s}.ncard + {s | A.phi.Retained s}.ncard)) ∧
      ((∀ W o, A.Witnessed W o → A.ModelCertifies W o) ↔
        ∀ W o, W.length < 2 ^ ({s | A.armed.Retained s}.ncard + {s | A.phi.Retained s}.ncard) +
            4 ^ ({s | A.armed.Retained s}.ncard + {s | A.phi.Retained s}.ncard) →
          ¬ (A.Witnessed W o ∧ ¬ A.ModelCertifies W o)) ∧
      ((∀ W o, A.Witnessed W o → A.ModelCertifies W o) ↔
        ∀ W o, W.length <
            2 ^ (({q | A.Live q}.ncard + 1) * 2 ^
              {q | A.Live q}.ncard + ({q | A.Live q}.ncard + 1)) +
              4 ^ (({q | A.Live q}.ncard + 1) * 2 ^
                {q | A.Live q}.ncard + ({q | A.Live q}.ncard + 1)) →
          ¬ (A.Witnessed W o ∧ ¬ A.ModelCertifies W o)) :=
  ⟨fun _ _ h ↦
    Missed.exists_short h, globallyComplete_iff_short, globallyComplete_iff_short_liveBound⟩

open SplitPoints.MarkedGraph in
/-- **Theorem 11** (Global completeness), the shortest missed window. When the model is not globally
complete, some missed window `W` with origin `o` is a shortest one; it has at least two bytes and
fewer than `2 ^ (N + f) + 4 ^ (N + f)`; some completely tokenizable input contains it, with the
token that covers the last byte of the occurrence beginning at `o`; and some factorization of a word
of `X*` that contains it covers the last byte of the occurrence by a factor that begins elsewhere.
-/
theorem theorem_11_shortest [Finite σ] (h : ¬ ∀ W o, A.Witnessed W o → A.ModelCertifies W o) :
    ∃ W o, (A.Witnessed W o ∧ ¬ A.ModelCertifies W o) ∧
      IsLeast {n | ∃ W' o',
        (A.Witnessed W' o' ∧ ¬ A.ModelCertifies W' o') ∧ W'.length = n} W.length ∧
      2 ≤ W.length ∧
      W.length < 2 ^ ({s | A.armed.Retained s}.ncard + {s | A.phi.Retained s}.ncard) +
        4 ^ ({s | A.armed.Retained s}.ncard + {s | A.phi.Retained s}.ncard) ∧
      o < W.length ∧
      (∃ u v : List α, A.Complete (u ++ W ++ v) ∧
        A.Covers (u ++ W ++ v) (u.length + o) (u.length + W.length - 1)) ∧
      ∃ (u v : List α) (fs : List (List α)) (s : ℕ),
        (∀ f ∈ fs, A.Word f) ∧ fs.flatten = u ++ W ++ v ∧
        FactorAt fs s (u.length + W.length - 1) ∧ s ≠ u.length + o :=
  exists_shortest_missed h

open SplitPoints.MarkedGraph in
/-- **Theorem 11** (Global completeness), the data of a missed window. Every missed `(W, o)` comes
with a completely tokenizable input that contains `W`, with the token that covers the last byte of
the occurrence beginning at `o`, and with a factorization of a word of `X*` that contains `W` and
covers the last byte of the occurrence by a factor that begins elsewhere. -/
theorem theorem_11_data (W : List α) (o : ℕ) (h : A.Witnessed W o ∧ ¬ A.ModelCertifies W o) :
    o < W.length ∧
      (∃ u v : List α, A.Complete (u ++ W ++ v) ∧
        A.Covers (u ++ W ++ v) (u.length + o) (u.length + W.length - 1)) ∧
      ∃ (u v : List α) (fs : List (List α)) (s : ℕ),
        (∀ f ∈ fs, A.Word f) ∧ fs.flatten = u ++ W ++ v ∧
        FactorAt fs s (u.length + W.length - 1) ∧ s ≠ u.length + o :=
  Missed.data h

open SplitPoints.MarkedGraph in
open SplitWindows.Examples SplitWindows.Examples.Sym in
/-- **Theorem 11, the examples after it**, through the two graphs. Over `{a, ab, b}` and over
`{a, ab, bb}` the candidate `(ab, 0)` is in `Occ_Z`, in `Bad_Φ` and outside `Bad_Z`, the observer
accepts it, and `2` is the least length of a missed window. Over `{a}` and over `{a, ab}` no
candidate is in the three sets and the observer accepts none. Over `{a, ab, b}` the graph `Φ`
accepts `ab` with the marks of the factorization `a`, `b` and with those of the factorization `ab`,
and with no other marks. -/
theorem theorem_11_examples_graphs :
    (strictOne.armed.Occ [a, b] 0 ∧ strictOne.phi.Bad [a, b] 0 ∧ ¬ strictOne.armed.Bad [a, b] 0 ∧
        ObsAccepts (observe strictOne.armed strictOne.phi [a, b] 0) ∧
        IsLeast {n | ∃ W o,
          (strictOne.Witnessed W o ∧ ¬ strictOne.ModelCertifies W o) ∧ W.length = n} 2) ∧
      (suffixOne.armed.Occ [a, b] 0 ∧ suffixOne.phi.Bad [a, b] 0 ∧ ¬ suffixOne.armed.Bad [a, b] 0 ∧
        ObsAccepts (observe suffixOne.armed suffixOne.phi [a, b] 0) ∧
        IsLeast {n | ∃ W o,
          (suffixOne.Witnessed W o ∧ ¬ suffixOne.ModelCertifies W o) ∧ W.length = n} 2) ∧
      ((∀ W o, ¬ (single.armed.Occ W o ∧ single.phi.Bad W o ∧ ¬ single.armed.Bad W o)) ∧
        ∀ W o, ¬ ObsAccepts (observe single.armed single.phi W o)) ∧
      ((∀ W o, ¬ (exactOne.armed.Occ W o ∧ exactOne.phi.Bad W o ∧ ¬ exactOne.armed.Bad W o)) ∧
        ∀ W o, ¬ ObsAccepts (observe exactOne.armed exactOne.phi W o)) ∧
      strictOne.phi.Accepts [a, b] [true, true] ∧ strictOne.phi.Accepts [a, b] [true, false] ∧
      ∀ ms, strictOne.phi.Accepts [a, b] ms → ms = [true, true] ∨ ms = [true, false] :=
  ⟨strictOne_observer, suffixOne_observer, ⟨single_observer.1, single_observer.2.1⟩,
    ⟨exactOne_observer.1, exactOne_observer.2.1⟩, strictOne_phi_accepts⟩

open SplitWindows.Examples SplitWindows.Examples.Sym in
/-- **Theorem 11, the examples after it**. Over `{a, ab, b}` the shortest missed window is `ab` at
origin 0, with the completely tokenizable input `ab` and the factorization `a`, `b` of the same
word, which covers the last byte from origin 1. Over `{a, ab, bb}` it is the same window and input,
with the factorization `a`, `bb` of `abb`. The model is globally complete over `{a}` and over
`{a, ab}`. -/
theorem theorem_11_examples :
    ((strictOne.Witnessed [a, b] 0 ∧ ¬ strictOne.ModelCertifies [a, b] 0) ∧
        (∀ W o, strictOne.Witnessed W o → ¬ strictOne.ModelCertifies W o → 2 ≤ W.length) ∧
        strictOne.Complete [a, b] ∧ (∀ f ∈ [[a], [b]], strictOne.Word f) ∧
        [[a], [b]].flatten = [] ++ [a, b] ++ [] ∧ FactorAt [[a], [b]] 1 1) ∧
      ((suffixOne.Witnessed [a, b] 0 ∧ ¬ suffixOne.ModelCertifies [a, b] 0) ∧
        (∀ W o, suffixOne.Witnessed W o → ¬ suffixOne.ModelCertifies W o → 2 ≤ W.length) ∧
        suffixOne.Complete [a, b] ∧ (∀ f ∈ [[a], [b, b]], suffixOne.Word f) ∧
        [[a], [b, b]].flatten = [] ++ [a, b] ++ [b] ∧ FactorAt [[a], [b, b]] 1 1) ∧
      (∀ W o, single.Witnessed W o → single.ModelCertifies W o) ∧
      ∀ W o, exactOne.Witnessed W o → exactOne.ModelCertifies W o :=
  ⟨⟨strictOne_missed.1, fun W o hw hn ↦ (strictOne_missed.2.1 W o ⟨hw, hn⟩), strictOne_missed.2.2⟩,
    ⟨suffixOne_missed.1, fun W o hw hn ↦ (suffixOne_missed.2.1 W o ⟨hw, hn⟩), suffixOne_missed.2.2⟩,
    single_globallyComplete.1, exactOne_globallyComplete.1⟩

/-! ## Section 11: Boundary profiles -/

/-- **Definition 3** (Boundary profile). At an occurrence `u W v` in a completely tokenizable input,
gap `g` is a boundary when a token begins at `|u| + g` or `|u| + g` is the input's length. The gap
is forced when it is a boundary at every occurrence, crossed when it is a boundary at none, and open
when both happen. -/
theorem definition_3 (W : List α) (g : ℕ) :
    (∀ x : List α, A.Complete x → ∀ i, A.Boundary x i ↔ A.Covers x i i ∨ i = x.length) ∧
      (A.Forced W g ↔
        ∀ u v : List α, A.Complete (u ++ W ++ v) → A.Boundary (u ++ W ++ v) (u.length + g)) ∧
      (A.Crossed W g ↔
        ∀ u v : List α, A.Complete (u ++ W ++ v) → ¬ A.Boundary (u ++ W ++ v) (u.length + g)) ∧
      (A.Open W g ↔
        (∃ u v : List α, A.Complete (u ++ W ++ v) ∧ A.Boundary (u ++ W ++ v) (u.length + g)) ∧
          ∃ u v : List α, A.Complete (u ++ W ++ v) ∧ ¬ A.Boundary (u ++ W ++ v) (u.length + g)) :=
  ⟨fun _ hx _ ↦ boundary_iff_begins hx, Iff.rfl, Iff.rfl, Iff.rfl⟩

/-- **Definition 3, one verdict**. A window no completely tokenizable input contains is forced and
crossed at every gap, both vacuously, while for an occurring window each gap has exactly one
verdict. -/
theorem definition_3_verdicts (W : List α) (g : ℕ) :
    (¬ A.Occurs W → A.Forced W g ∧ A.Crossed W g) ∧
      (A.Occurs W →
        (A.Forced W g ∧ ¬ A.Crossed W g ∧ ¬ A.Open W g) ∨
          (¬ A.Forced W g ∧ A.Crossed W g ∧ ¬ A.Open W g) ∨
          (¬ A.Forced W g ∧ ¬ A.Crossed W g ∧ A.Open W g)) :=
  ⟨fun h ↦ forced_and_crossed_of_not_occurs h g, fun h ↦ verdict_of_occurs h g⟩

/-- **Remark 2**. The pair `(W, o)` is a certified split window exactly when gap `o` is forced and
gaps `o + 1, …, k - 1` are crossed; a certified split point of the predecessor is the case `k = 1`
with gap `0` forced. -/
theorem remark_2 (W : List α) (o : ℕ) (b : α) :
    (A.CertifiedWindow W o ↔
      o < W.length ∧ A.Forced W o ∧ ∀ g, o < g → g < W.length → A.Crossed W g) ∧
      (A.Forced [b] 0 ↔ A.Certified b) :=
  ⟨certifiedWindow_iff_profile, forced_singleton_iff⟩

open SplitWindows.Examples SplitWindows.Examples.Sym in
/-- **Section 11, the profile example**. Over `{0, 1, x, 001x, 011x}` the window `0011` has gaps 0
and 1 forced. Gaps 2 to 4 are open, crossed in the input `0011x`, which tokenizes as `0` and `011x`,
and boundaries in `0011`, which tokenizes byte by byte; the covering token's origin is 1 in one
input and 3 in the other. No substring of the window is a certified split window at any origin. -/
theorem section_11_profile_example :
    (profile.Forced [n0, n0, n1, n1] 0 ∧ profile.Forced [n0, n0, n1, n1] 1) ∧
      (profile.tok [n0, n0, n1, n1, x] = [([n0], 1), ([n0, n1, n1, x], 4)] ∧
        profile.tok [n0, n0, n1, n1] = [([n0], 1), ([n0], 1), ([n1], 1), ([n1], 1)]) ∧
      (∀ g ∈ [2, 3, 4], profile.Open [n0, n0, n1, n1] g) ∧
      (profile.Covers [n0, n0, n1, n1] 3 3 ∧ profile.Covers [n0, n0, n1, n1, x] 1 3) ∧
      ∀ S : List Sym, S <:+: [n0, n0, n1, n1] → ∀ o, ¬ profile.CertifiedWindow S o := by
  refine ⟨⟨fun u v hx ↦ (profile_forced hx).1, fun u v hx ↦
    (profile_forced hx).2⟩, profile_scans, ?_,
    profile_covers, fun S hS o ↦ profile_no_substring hS o⟩
  intro g hg
  obtain ⟨h1, h2, h3⟩ := profile_open
  exact ⟨⟨[], [], h1, by simpa using (h3 g hg).1⟩, ⟨[], [x], h2, by simpa using (h3 g hg).2⟩⟩

/-- **Proposition 2** (Local maximality). A cut rule is a set of pairs of a window and one of its
gaps; on an input it cuts at every position `t + g` such that the window of the pair occurs at `t`,
each piece between consecutive cuts is scanned from `q₀` on its own, and the rule is sound when on
every completely tokenizable input the concatenated token streams are the input's tokenization. A
cut rule is sound if and only if every gap it cuts at is forced. -/
theorem proposition_2 {R : Set (List α × ℕ)} (hR : ∀ W g, (W, g) ∈ R → g ≤ W.length) :
    (∀ (x : List α) (cs : List ℕ), A.Complete x →
        (cs.Pairwise (· < ·) ∧ cs.head? = some 0 ∧ cs.getLast? = some x.length) →
        (∀ c, 0 < c → c < x.length →
          (c ∈ cs ↔ ∃ (W : List α) (g : ℕ) (u v : List α), (W, g) ∈ R ∧
            x = u ++ W ++ v ∧ c = u.length + g)) →
        A.tok x = ((slices x cs).map A.tok).flatten) ↔
      ∀ W g, (W, g) ∈ R → A.Forced W g :=
  soundRule_iff hR

/-- **Proposition 2, the remarks after it**. An occurring window has at most one certified origin.
The gap `k` after the window is the member no origin can name: it is forced exactly when `(W c, k)`
is a certificate for every byte `c`, one byte later. -/
theorem proposition_2_remarks (W : List α) :
    (∀ o o', (∃ u v : List α, A.Complete (u ++ W ++ v)) →
      A.CertifiedWindow W o → A.CertifiedWindow W o' →
        o = o') ∧
      (A.Forced W W.length ↔ ∀ c, A.CertifiedWindow (W ++ [c]) W.length) :=
  ⟨fun _ _ hocc h h' ↦ h.origin_unique hocc h', forced_length_iff⟩

/-! ## Section 11: decidability of the profile -/

open SplitPoints.MarkedGraph in
/-- **Section 11, decidability, the two questions**. Gap `g` is not forced exactly when some
completely tokenizable input has an occurrence of `W` that a token crosses at `g`, and not crossed
exactly when some has an occurrence cut there. -/
theorem section_11_decidability_questions (W : List α) (g : ℕ) :
    (¬ A.Forced W g ↔
      ∃ u v : List α, A.Complete (u ++ W ++ v) ∧ ¬ A.Boundary (u ++ W ++ v) (u.length + g)) ∧
      (¬ A.Crossed W g ↔
        ∃ u v : List α, A.Complete (u ++ W ++ v) ∧ A.Boundary (u ++ W ++ v) (u.length + g)) :=
  ⟨not_forced_iff, not_crossed_iff⟩

open SplitPoints.MarkedGraph in
/-- **Section 11, decidability, the path questions**. Each question asks for a path of the trimmed
armed-run automaton, between retained states, that spells `W` with, or without, a mark at gap `g`.
For a gap `g < k` the mark is that of the edge reading `W[g]`. For the gap `k` after the window the
end-of-input closure counts as a mark: the question is whether the path ends at a fresh-boundary
state. -/
theorem section_11_decidability_paths (W : List α) (g : ℕ) :
    (g < W.length →
        (¬ A.Forced W g ↔
          ∃ s t ms, A.armed.Retained s ∧ A.armed.Retained t ∧ A.armed.Path s W ms t ∧
          ms[g]? = some false) ∧
        (¬ A.Crossed W g ↔
          ∃ s t ms, A.armed.Retained s ∧ A.armed.Retained t ∧ A.armed.Path s W ms t ∧
          ms[g]? = some true)) ∧
      (¬ A.Forced W W.length ↔
        ∃ s t ms, A.armed.Retained s ∧ A.armed.Retained t ∧
          A.armed.Path s W ms t ∧ t.1.isNone = false) ∧
      (¬ A.Crossed W W.length ↔
        ∃ s t ms, A.armed.Retained s ∧ A.armed.Retained t ∧
          A.armed.Path s W ms t ∧ t.1.isNone = true) :=
  ⟨fun hg ↦ ⟨(not_forced_and_not_crossed_iff_spelled hg).1.trans
      ⟨fun ⟨ms, ⟨s, t, hs, ht, hp⟩, hm⟩ ↦ ⟨s, t, ms, hs, ht, hp, hm⟩,
        fun ⟨s, t, ms, hs, ht, hp, hm⟩ ↦ ⟨ms, ⟨s, t, hs, ht, hp⟩, hm⟩⟩,
    (not_forced_and_not_crossed_iff_spelled hg).2.trans
      ⟨fun ⟨ms, ⟨s, t, hs, ht, hp⟩, hm⟩ ↦ ⟨s, t, ms, hs, ht, hp, hm⟩,
        fun ⟨s, t, ms, hs, ht, hp, hm⟩ ↦ ⟨ms, ⟨s, t, hs, ht, hp⟩, hm⟩⟩⟩,
    not_forced_and_not_crossed_end_iff_path.1, not_forced_and_not_crossed_end_iff_path.2⟩

open SplitPoints.MarkedGraph in
/-- **Section 11, decidability, bounded inputs**. For a window of `k` bytes over `n` live states,
with `N = 3 (k + 1) (n + 1) 2 ^ n`, every verdict of a gap `g ≤ k` is determined by the completely
tokenizable inputs of fewer than `N` bytes: the gap is forced exactly when it is a boundary at every
occurrence in such an input, crossed exactly when it is a boundary at none, and open exactly when it
is a boundary at one and not at another; and the window occurs exactly when it occurs in such an
input. -/
theorem section_11_decidability_bounded [Finite σ] (W : List α) (g : ℕ) (hg : g ≤ W.length) :
    (A.Forced W g ↔ ∀ u v : List α, A.Complete (u ++ W ++ v) →
        (u ++ W ++ v).length <
          3 * (W.length + 1) * (({q | A.Live q}.ncard + 1) * 2 ^ {q | A.Live q}.ncard) →
        A.Boundary (u ++ W ++ v) (u.length + g)) ∧
      (A.Crossed W g ↔ ∀ u v : List α, A.Complete (u ++ W ++ v) →
        (u ++ W ++ v).length <
          3 * (W.length + 1) * (({q | A.Live q}.ncard + 1) * 2 ^ {q | A.Live q}.ncard) →
        ¬ A.Boundary (u ++ W ++ v) (u.length + g)) ∧
      (A.Open W g ↔
        (∃ u v : List α, A.Complete (u ++ W ++ v) ∧ A.Boundary (u ++ W ++ v) (u.length + g) ∧
          (u ++ W ++ v).length <
            3 * (W.length + 1) * (({q | A.Live q}.ncard + 1) * 2 ^ {q | A.Live q}.ncard)) ∧
        ∃ u v : List α, A.Complete (u ++ W ++ v) ∧ ¬ A.Boundary (u ++ W ++ v) (u.length + g) ∧
          (u ++ W ++ v).length <
            3 * (W.length + 1) * (({q | A.Live q}.ncard + 1) * 2 ^ {q | A.Live q}.ncard)) ∧
      (A.Occurs W ↔ ∃ u v : List α, A.Complete (u ++ W ++ v) ∧
        (u ++ W ++ v).length <
          3 * (W.length + 1) * (({q | A.Live q}.ncard + 1) * 2 ^ {q | A.Live q}.ncard)) :=
  ⟨forced_iff_short hg, crossed_iff_short hg, open_iff_short hg, occurs_iff_short⟩

open SplitPoints.MarkedGraph in
/-- **Section 11, decidability, a shortest counterexample**. When a gap `g ≤ k` is not forced, a
shortest completely tokenizable input with an occurrence of `W` that a token crosses at `g` exists,
and it has fewer than `3 (k + 1) (n + 1) 2 ^ n` bytes; when it is not crossed, a shortest one with
an occurrence cut at `g` exists, below the same bound. -/
theorem section_11_decidability_shortest [Finite σ] (W : List α) (g : ℕ) (hg : g ≤ W.length) :
    (¬ A.Forced W g →
        ∃ u v : List α, A.Complete (u ++ W ++ v) ∧ ¬ A.Boundary (u ++ W ++ v) (u.length + g) ∧
          (u ++ W ++ v).length <
            3 * (W.length + 1) * (({q | A.Live q}.ncard + 1) * 2 ^ {q | A.Live q}.ncard) ∧
          ∀ u' v' : List α, A.Complete (u' ++ W ++ v') →
            ¬ A.Boundary (u' ++ W ++ v') (u'.length + g) →
            (u ++ W ++ v).length ≤ (u' ++ W ++ v').length) ∧
      (¬ A.Crossed W g →
        ∃ u v : List α, A.Complete (u ++ W ++ v) ∧ A.Boundary (u ++ W ++ v) (u.length + g) ∧
          (u ++ W ++ v).length <
            3 * (W.length + 1) * (({q | A.Live q}.ncard + 1) * 2 ^ {q | A.Live q}.ncard) ∧
          ∀ u' v' : List α, A.Complete (u' ++ W ++ v') →
            A.Boundary (u' ++ W ++ v') (u'.length + g) →
            (u ++ W ++ v).length ≤ (u' ++ W ++ v').length) :=
  ⟨exists_shortest_crossing_of_not_forced hg, exists_shortest_boundary_of_not_crossed hg⟩

open SplitPoints.MarkedGraph in
/-- **Section 11, decidability, the bounds of Lemma 7**. For an occurrence and for a crossing Lemma
7 gives a far smaller bound: over `n` states, a gap `g ≤ k` is forced exactly when it is a boundary
at every occurrence of `W` in a completely tokenizable input of at most `k + 2n` bytes, and `W`
occurs exactly when it occurs in such an input. -/
theorem section_11_decidability_short_contexts [Finite σ] (W : List α) (g : ℕ) (hg : g ≤ W.length) :
    (A.Forced W g ↔ ∀ u v : List α, A.Complete (u ++ W ++ v) →
        (u ++ W ++ v).length ≤ W.length + 2 * Nat.card σ →
          A.Boundary (u ++ W ++ v) (u.length + g)) ∧
      (A.Occurs W ↔
        ∃ u v : List α, A.Complete (u ++ W ++ v) ∧
        (u ++ W ++ v).length ≤ W.length + 2 * Nat.card σ) :=
  ⟨forced_iff_short_contexts hg, occurs_iff_short_contexts⟩

/-! ## Section 11: gap verdicts, Theorem 12 and Corollary 7 -/

open SplitWindows.GapReduction in
/-- **Theorem 12** (Gap verdicts), the token set of the reduction. In the token automaton built from
`m` complete deterministic automata over two letters, with the five symbols `0`, `1`, `x`, `#`, `$`
and one token kind, the root does not accept and nothing enters it, so it is not re-entrant, and the
accepting states are the first level state and `D`. -/
theorem theorem_12_token_set {m : ℕ} (S : Reduction.Sources m) :
    (∀ p p' c, (aut S).step p c = some p' → p' ≠ St.root) ∧
      ¬ (aut S).Accepting St.root ∧ ¬ (aut S).ReEntrant ∧
      (∀ q, (aut S).Accepting q ↔ q = St.V ⟨0, Nat.succ_pos m⟩ ∨ q = St.D) :=
  ⟨fun _ _ _ h ↦ step_ne_root S h, not_accepting_root S, not_reEntrant S, fun _ ↦ accepting_iff S⟩

open SplitWindows.GapReduction in
/-- **Theorem 12** (Gap verdicts), the state count. The construction has `Σ |Q_i| + m + 4` states.
-/
theorem theorem_12_state_count {m : ℕ} (S : Reduction.Sources m) [∀ i, Finite (S.Q i)] :
    Nat.card (St S) = ∑ i, Nat.card (S.Q i) + m + 4 :=
  card_st S

open SplitWindows.GapReduction in
/-- **Theorem 12** (Gap verdicts), the tokens. The tokens are the single byte `x`, the words
`x # y $` for every word `y` over the two letters, and for `d = 2, …, m + 1` the words `x^d # y $`
with `y` not accepted by the source `A_(d-1)`, which is source `i = d - 2` here. -/
theorem theorem_12_tokens {m : ℕ} (S : Reduction.Sources m) (f : List Sym) :
    (aut S).Word f ↔
      f = [Sym.x] ∨ (∃ y : List Bool, f = [Sym.x, Sym.hash] ++ y.map Sym.b ++ [Sym.dollar]) ∨
      ∃ (i : Fin m) (y : List Bool),
        f = List.replicate (i + 2) Sym.x ++ [Sym.hash] ++
          y.map Sym.b ++ [Sym.dollar] ∧ ¬ S.Acc i y :=
  word_iff_explicit S

open SplitWindows.GapReduction in
/-- **Theorem 12** (Gap verdicts), the function `λ`. For a word `y` over the two letters, `λ(y)` is
the largest `d ∈ {2, …, m + 1}` with `y` not accepted by `A_(d-1)`, and `1` when every source
accepts `y`: it lies between `1` and `m + 1`, it is `1` exactly when every source accepts `y`, and
it is `i + 2` exactly when source `i` rejects `y` and every later source accepts it. -/
theorem theorem_12_lambda {m : ℕ} (S : Reduction.Sources m) (y : List Bool) :
    (1 ≤ lam S y ∧ lam S y ≤ m + 1) ∧ (lam S y = 1 ↔ ∀ i, S.Acc i y) ∧
      ∀ i : Fin m, lam S y = i + 2 ↔ ¬ S.Acc i y ∧ ∀ j : Fin m, i < j → S.Acc j y :=
  ⟨⟨one_le_lam S y, lam_le S y⟩, lam_eq_one_iff S, lam_eq_iff S⟩

open SplitWindows.GapReduction in
/-- **Theorem 12** (Gap verdicts), the first observation. The window is `W = x^(m+1) #`. At every
occurrence of `W` in a completely tokenizable input, a word `y $` follows the window and a token
begins at the window's first byte. -/
theorem theorem_12_first_observation {m : ℕ} (S : Reduction.Sources m) {u v : List Sym}
    (hz : (aut S).Complete (u ++ (List.replicate (m + 1) Sym.x ++ [Sym.hash]) ++ v)) :
    ∃ (y : List Bool) (v' : List Sym), v = y.map Sym.b ++ Sym.dollar :: v' ∧
      (aut S).Boundary (u ++ (List.replicate (m + 1) Sym.x ++ [Sym.hash]) ++ v) u.length :=
  occurrence_shape S hz

open SplitWindows.GapReduction in
/-- **Theorem 12** (Gap verdicts), the second observation. A scan standing at a boundary followed by
`x^(m+1) # y $` commits `m + 1 - λ(y)` single bytes `x` and then the token of level `λ(y)`, of
`λ(y) + |y| + 2` bytes, and goes on after the `$`. At the start of an input this is the token
sequence of the scan. In the middle of an input, after a prefix `u` at whose end a token boundary
lies, the boundaries from there up to the closing `$` are the offsets `0, …, m + 1 - λ(y)` and the
offset after the `$`. In particular `x^(m+1) # y $` is completely tokenizable for every `y`,
whatever the sources are. -/
theorem theorem_12_second_observation {m : ℕ} (S : Reduction.Sources m) (y : List Bool)
    (rest : List Sym) :
    (aut S).tok
      (List.replicate (m + 1) Sym.x ++ Sym.hash :: (y.map Sym.b ++ [Sym.dollar]) ++ rest) =
        List.replicate (m + 1 - lam S y) ((), 1) ++
          ((), lam S y + y.length + 2) :: (aut S).tok rest ∧
      (∀ u : List Sym,
        (aut S).Boundary
          (u ++ (List.replicate (m + 1) Sym.x ++ Sym.hash :: (y.map Sym.b ++ [Sym.dollar]) ++ rest))
          u.length →
        ∀ i, i ≤ m + 1 + y.length + 2 →
          ((aut S).Boundary
              (u ++ (List.replicate (m + 1) Sym.x ++ Sym.hash ::
                (y.map Sym.b ++ [Sym.dollar]) ++ rest))
              (u.length + i) ↔
            i + lam S y ≤ m + 1 ∨ i = m + 1 + y.length + 2)) ∧
      (aut S).Complete
        (List.replicate (m + 1) Sym.x ++ Sym.hash :: (y.map Sym.b ++ [Sym.dollar])) :=
  ⟨tok_top S y rest, fun u hu i hi ↦ boundary_top_at S u y rest hu i hi, complete_top S y⟩

open SplitWindows.GapReduction in
/-- **Theorem 12** (Gap verdicts), the third observation. At an occurrence of `W` at offset `|u|` in
a completely tokenizable input, followed by `y $`, the token holding the `#`, the window's last
byte, begins at gap `m + 1 - λ(y)`; a gap `g ≤ m + 2` is a boundary exactly when `g ≤ m + 1 - λ(y)`;
and gap `m` is a boundary exactly when every source accepts `y`. -/
theorem theorem_12_third_observation {m : ℕ} (S : Reduction.Sources m) {u v' : List Sym}
    {y : List Bool}
    (hz : (aut S).Complete
      (u ++ (List.replicate (m + 1) Sym.x ++ [Sym.hash]) ++ (y.map Sym.b ++ Sym.dollar :: v'))) :
    (aut S).Covers
      (u ++ (List.replicate (m + 1) Sym.x ++ [Sym.hash]) ++ (y.map Sym.b ++ Sym.dollar :: v'))
        (u.length + (m + 1 - lam S y)) (u.length + (m + 1)) ∧
      (∀ g, g ≤ m + 2 →
        ((aut S).Boundary
          (u ++ (List.replicate (m + 1) Sym.x ++ [Sym.hash]) ++ (y.map Sym.b ++ Sym.dollar :: v'))
          (u.length + g) ↔ g + lam S y ≤ m + 1)) ∧
      ((aut S).Boundary
        (u ++ (List.replicate (m + 1) Sym.x ++ [Sym.hash]) ++ (y.map Sym.b ++ Sym.dollar :: v'))
        (u.length + m) ↔ ∀ i, S.Acc i y) :=
  ⟨(occurrence_at S hz).2, (occurrence_at S hz).1, boundary_m_iff S hz⟩

open SplitWindows.GapReduction in
/-- **Theorem 12** (Gap verdicts), the reduction. For the window `W = x^(m+1) #` and its gap `m`:
the window occurs in a completely tokenizable input whatever the sources are; gap `m` is a boundary
at some occurrence of `W` in a completely tokenizable input if and only if some word is accepted by
every source; the gap is crossed if and only if no word is; a token crosses it at some occurrence if
and only if some source rejects some word; and it is open if and only if some word is accepted by
every source and some source rejects some word. -/
theorem theorem_12_reduction {m : ℕ} (S : Reduction.Sources m) :
    (aut S).Occurs (List.replicate (m + 1) Sym.x ++ [Sym.hash]) ∧
      ((∃ u v : List Sym,
          (aut S).Complete (u ++ (List.replicate (m + 1) Sym.x ++ [Sym.hash]) ++ v) ∧
          (aut S).Boundary
            (u ++ (List.replicate (m + 1) Sym.x ++ [Sym.hash]) ++ v) (u.length + m)) ↔
        ∃ w, ∀ i, S.Acc i w) ∧
      ((aut S).Crossed (List.replicate (m + 1) Sym.x ++ [Sym.hash]) m ↔ ¬ ∃ w, ∀ i, S.Acc i w) ∧
      ((∃ u v : List Sym,
          (aut S).Complete (u ++ (List.replicate (m + 1) Sym.x ++ [Sym.hash]) ++ v) ∧
          ¬ (aut S).Boundary
            (u ++ (List.replicate (m + 1) Sym.x ++ [Sym.hash]) ++ v) (u.length + m)) ↔
        ∃ (i : Fin m) (w : List Bool), ¬ S.Acc i w) ∧
      ((aut S).Open (List.replicate (m + 1) Sym.x ++ [Sym.hash]) m ↔
        (∃ w, ∀ i, S.Acc i w) ∧ ∃ (i : Fin m) (w : List Bool), ¬ S.Acc i w) :=
  ⟨occurs_window S, exists_boundary_iff S, crossed_iff S, exists_crossing_m_iff S, open_iff S⟩

open SplitWindows.GapReduction in
/-- **Theorem 12, the fixed instance**. Over the single source that accepts only the empty word, gap
`1` of the window `x x #` is open. Over a single source that accepts no word the gap is crossed and
the window occurs, and over a single source that accepts every word the gap is forced. -/
theorem theorem_12_instances :
    (aut onlyEmpty).Open [Sym.x, Sym.x, Sym.hash] 1 ∧
      ((aut noWord).Crossed [Sym.x, Sym.x, Sym.hash] 1 ∧
        (aut noWord).Occurs [Sym.x, Sym.x, Sym.hash]) ∧
      (aut everyWord).Forced [Sym.x, Sym.x, Sym.hash] 1 :=
  ⟨open_onlyEmpty, crossed_noWord, forced_everyWord⟩

open SplitWindows.GapReduction in
/-- **Theorem 12, the remarks after it**. For `1 ≤ j ≤ m` a token crosses gap `j` of the window at
some occurrence in a completely tokenizable input exactly when one of the sources
`A_(m+1-j), …, A_m` rejects some word, which here are the sources `i` with `m ≤ i + j`. Gap `0` is
forced and gaps `m + 1` and `m + 2` are crossed whatever the sources are. -/
theorem theorem_12_crossing_existence {m : ℕ} (S : Reduction.Sources m) :
    (∀ j, 1 ≤ j → j ≤ m →
      ((∃ u v : List Sym,
          (aut S).Complete (u ++ (List.replicate (m + 1) Sym.x ++ [Sym.hash]) ++ v) ∧
          ¬ (aut S).Boundary
            (u ++ (List.replicate (m + 1) Sym.x ++ [Sym.hash]) ++ v) (u.length + j)) ↔
        ∃ i : Fin m, m ≤ i + j ∧ ∃ w, ¬ S.Acc i w)) ∧
      (aut S).Forced (List.replicate (m + 1) Sym.x ++ [Sym.hash]) 0 ∧
      (aut S).Crossed (List.replicate (m + 1) Sym.x ++ [Sym.hash]) (m + 1) ∧
      (aut S).Crossed (List.replicate (m + 1) Sym.x ++ [Sym.hash]) (m + 2) :=
  ⟨fun _ _ hjm ↦ exists_crossing_iff S hjm, forced_zero S, crossed_succ S, crossed_succ_succ S⟩

open SplitWindows.GapReduction in
/-- **Corollary 7** (Long refutations), the length. In the token set of the reduction, suppose some
word is accepted by every source, and let `ℓ` be the length of a shortest one. A shortest completely
tokenizable input with an occurrence of `W` at which gap `m` is a boundary then has length
`ℓ + m + 3`. -/
theorem corollary_7_length {m : ℕ} (S : Reduction.Sources m) {ℓ : ℕ}
    (hℓ : IsLeast {n | ∃ w, (∀ i, S.Acc i w) ∧ w.length = n} ℓ) :
    IsLeast {n | ∃ u v : List Sym,
      (aut S).Complete (u ++ (List.replicate (m + 1) Sym.x ++ [Sym.hash]) ++ v) ∧
      (aut S).Boundary (u ++ (List.replicate (m + 1) Sym.x ++ [Sym.hash]) ++ v) (u.length + m) ∧
      (u ++ (List.replicate (m + 1) Sym.x ++ [Sym.hash]) ++ v).length = n} (ℓ + m + 3) :=
  least_refutation S hℓ

open SplitWindows.GapReduction in
/-- **Corollary 7** (Long refutations), the cycle family. For the cycle sources of Section 6.4 the
token automaton has `(m² + 3m + 8) / 2` states; when `m ≥ 2` all of them are live but one, the copy
of the single state of the first cycle; the window has `m + 2` bytes; and a shortest completely
tokenizable input with an occurrence of the window at which gap `m` is a boundary has length
`R_m = L_m + m + 2` with `L_m = lcm(1, …, m)`, where `L_m ≥ 2^m / (m + 1)`. -/
theorem corollary_7_cycle_family (m : ℕ) :
    2 * Nat.card (St (Reduction.cycle m)) = m ^ 2 + 3 * m + 8 ∧
      (∀ (hm : 2 ≤ m) (q : St (Reduction.cycle m)), (aut (Reduction.cycle m)).Live q ↔
        ∀ c : (Reduction.cycle m).Q ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hm⟩,
          q ≠ St.C ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hm⟩ c) ∧
      {q | (aut (Reduction.cycle m)).Live q}.Finite ∧
      (2 ≤ m → 2 * {q | (aut (Reduction.cycle m)).Live q}.ncard = m ^ 2 + 3 * m + 6) ∧
      (List.replicate (m + 1) Sym.x ++ [Sym.hash]).length = m + 2 ∧
      IsLeast {n | ∃ u v : List Sym,
        (aut (Reduction.cycle m)).Complete
          (u ++ (List.replicate (m + 1) Sym.x ++ [Sym.hash]) ++ v) ∧
        (aut (Reduction.cycle m)).Boundary
          (u ++ (List.replicate (m + 1) Sym.x ++ [Sym.hash]) ++ v) (u.length + m) ∧
        (u ++ (List.replicate (m + 1) Sym.x ++ [Sym.hash]) ++
          v).length = n} (Nat.lcmUpto m + m + 2) ∧
      2 ^ m ≤ (m + 1) * Nat.lcmUpto m :=
  ⟨card_st_cycle m, fun hm q ↦
    live_cycle_iff hm _ q, finite_live_cycle m, fun hm ↦ ncard_live_cycle hm,
    length_window m,
    cycle_least_refutation m, Reduction.two_pow_le_mul_lcmUpto m⟩

open SplitWindows.GapReduction in
/-- **Corollary 7** (Long refutations), the shared table. Let `B = (Q, δ)` be a complete
deterministic automaton over two letters, with states `s_1, …, s_m` and `r`, and take the sources
`A_i = (Q, δ, s_i, {r})`. The token automaton that holds `Q` once in place of its `m` copies accepts
the words the automaton of the reduction accepts over these sources, and it emits tokens of the same
lengths on every input. For it, gap `m` of the window is a boundary at some occurrence in a
completely tokenizable input exactly when some word sends every `s_i` to `r`, and when `ℓ` is the
length of a shortest such word, a shortest input of that kind has `ℓ + m + 3` bytes. The automaton
has `|Q| + m + 4` states, and every state is live when `B` is strongly connected with more than one
state and `m ≥ 1`. -/
theorem corollary_7_shared_table {Q : Type} {m : ℕ} (δ : Q → Bool → Q) (s : Fin m → Q) (r : Q) :
    (∀ f, (aut (Reduction.shared δ s r)).Word f ↔ (saut δ s r).Word f) ∧
      (∀ x, ((saut δ s r).tok x).map Prod.snd =
        ((aut (Reduction.shared δ s r)).tok x).map Prod.snd) ∧
      ((∃ u v : List Sym,
          (saut δ s r).Complete (u ++ (List.replicate (m + 1) Sym.x ++ [Sym.hash]) ++ v) ∧
          (saut δ s r).Boundary
            (u ++ (List.replicate (m + 1) Sym.x ++ [Sym.hash]) ++ v) (u.length + m)) ↔
        ∃ w : List Bool, ∀ i, w.foldl δ (s i) = r) ∧
      (∀ ℓ, IsLeast {n | ∃ w : List Bool, (∀ i, w.foldl δ (s i) = r) ∧ w.length = n} ℓ →
        IsLeast {n | ∃ u v : List Sym,
          (saut δ s r).Complete (u ++ (List.replicate (m + 1) Sym.x ++ [Sym.hash]) ++ v) ∧
          (saut δ s r).Boundary
            (u ++ (List.replicate (m + 1) Sym.x ++ [Sym.hash]) ++ v) (u.length + m) ∧
          (u ++ (List.replicate (m + 1) Sym.x ++ [Sym.hash]) ++ v).length = n} (ℓ + m + 3)) ∧
      (∀ [Finite Q], Nat.card (SSt Q m) = Nat.card Q + m + 4) ∧
      ((∀ p q : Q, ∃ w : List Bool, w.foldl δ p = q) → (∃ p q : Q, p ≠ q) →
        1 ≤ m → ∀ q, (saut δ s r).Live q) :=
  ⟨word_shared δ s r, fun x ↦
    (tok_lengths_congr (word_shared δ s r) x).symm, exists_boundary_iff_shared δ s r,
    fun _ hℓ ↦ least_refutation_shared δ s r hℓ, card_sSt, live_all_shared δ s r⟩

/-- **Corollary 7, the scan depends on the accepted words alone**. Two automata with the same token
language emit tokens of the same lengths on every input, a token being the longest accepted word
that begins where it does. They have the same completely tokenizable inputs, the same token
boundaries and covering tokens, and the same forced, crossed and open gaps and certified split
windows. -/
theorem corollary_7_scan_congruence {α : Type*} {σ : Type*} {τ : Type*} {σ' : Type*} {τ' : Type*}
    (A : Automaton α σ τ) (B : Automaton α σ' τ') (h : ∀ f, A.Word f ↔ B.Word f) :
    (∀ x, (A.tok x).map Prod.snd = (B.tok x).map Prod.snd) ∧ (∀ x, A.Complete x ↔ B.Complete x) ∧
      (∀ x i, A.Boundary x i ↔ B.Boundary x i) ∧ (∀ x s p, A.Covers x s p ↔ B.Covers x s p) ∧
      (∀ W, A.Occurs W ↔ B.Occurs W) ∧ (∀ W g, A.Forced W g ↔ B.Forced W g) ∧
      (∀ W g, A.Crossed W g ↔ B.Crossed W g) ∧ (∀ W g, A.Open W g ↔ B.Open W g) ∧
      ∀ W o, A.CertifiedWindow W o ↔ B.CertifiedWindow W o :=
  ⟨tok_lengths_congr h, complete_congr h, boundary_congr h, covers_congr h,
    occurs_congr h, forced_congr h,
    crossed_congr h, open_congr h, certifiedWindow_congr h⟩

open SplitPoints.MarkedGraph in
/-- **Theorem 12** (Gap verdicts), the configurations of the membership proof. A configuration is a
state of the armed-run automaton, untrimmed, a counter and a bit that is unset, set or clear. An
edge is an edge of the automaton together with a move of the counter and the bit on the same byte
and mark. The counter may stay at `0`, no occurrence being chosen; from `c < k` it moves to `c + 1`
on the byte `W[c]`, and the edge reading `W[g]` writes the bit, set when marked and clear when not;
at `k` it stays, and for `g = k` the first edge after the window writes the bit. The initial
configuration has the initial state, the counter `0` and the bit unset. A configuration is final
when its state is final, the counter is `k` and the bit has the value asked for, where for `g = k` a
bit still unset counts as set, the input ending there. -/
theorem theorem_12_configurations (W : List α) (g : ℕ) (want : Bool) :
    (∀ (s t : (Option σ × Set σ) × (ℕ × GapBit)) (b : α) (m : Bool),
      (A.config W g want).Edge s b m t ↔
        A.armed.Edge s.1 b m t.1 ∧
          ((s.2.1 = 0 ∧ t.2 = s.2) ∨
            (W[s.2.1]? = some b ∧ t.2 = (s.2.1 + 1, if s.2.1 = g then GapBit.ofMark m else s.2.2)) ∨
            (s.2.1 = W.length ∧
              t.2 = (W.length, if g = W.length ∧ s.2.2 = GapBit.unset then
                GapBit.ofMark m else s.2.2)))) ∧
      (∀ s, (A.config W g want).Init s ↔ s.1 = (none, ∅) ∧ s.2 = (0, GapBit.unset)) ∧
      (∀ s, (A.config W g want).Final s ↔
        s.1.1 = none ∧ s.2.1 = W.length ∧
          (if g = W.length ∧ s.2.2 = GapBit.unset then GapBit.set else
            s.2.2) = GapBit.ofMark want) ∧
      GapBit.ofMark true = GapBit.set ∧ GapBit.ofMark false = GapBit.clear ∧ Nat.card GapBit = 3 :=
  ⟨fun _ _ _ _ ↦ Iff.rfl, fun _ ↦ Iff.rfl, fun _ ↦ Iff.rfl, rfl, rfl, GapBit.card_eq⟩

open SplitPoints.MarkedGraph in
/-- **Theorem 12** (Gap verdicts), the membership proof. Let `W` be a window of `k ≥ 1` bytes and
`g ≤ k` a gap of it. Asked for a set bit, the configuration graph has an accepting path if and only
if `g` is a boundary at some occurrence of `W` in a completely tokenizable input, and asked for a
clear bit if and only if a token crosses `g` at some occurrence; the accepted inputs are exactly the
completely tokenizable inputs with such an occurrence. Over `n` live states the configurations
reached are finitely many, at most `3 (k + 1) (n + 1) 2 ^ n`, and an accepting computation need not
repeat one: an accepted input can be replaced by an accepted input of fewer bytes than that. -/
theorem theorem_12_membership [Finite σ] (W : List α) (g : ℕ) (hW : W ≠ []) (hg : g ≤ W.length) :
    ((∃ x, (A.config W g true).AcceptsWord x) ↔
        ∃ u v : List α, A.Complete (u ++ W ++ v) ∧ A.Boundary (u ++ W ++ v) (u.length + g)) ∧
      ((∃ x, (A.config W g false).AcceptsWord x) ↔
        ∃ u v : List α, A.Complete (u ++ W ++ v) ∧ ¬ A.Boundary (u ++ W ++ v) (u.length + g)) ∧
      (∀ (want : Bool) (x : List α), (A.config W g want).AcceptsWord x ↔
        A.Complete x ∧ ∃ u v : List α, x = u ++ W ++ v ∧
          (A.Boundary x (u.length + g) ↔ want = true)) ∧
      (∀ want : Bool, {s | (A.config W g want).Reach s}.Finite ∧
        {s | (A.config W g want).Reach s}.ncard ≤
          3 * (W.length + 1) * (({q | A.Live q}.ncard + 1) * 2 ^ {q | A.Live q}.ncard)) ∧
      ∀ (want : Bool) (x : List α), (A.config W g want).AcceptsWord x →
        ∃ x', (A.config W g want).AcceptsWord x' ∧
          x'.length <
            3 * (W.length + 1) * (({q | A.Live q}.ncard + 1) * 2 ^ {q | A.Live q}.ncard) :=
  ⟨config_set_iff hW hg, config_clear_iff hW hg, fun _ _ ↦ config_acceptsWord_iff hW hg,
    fun _ ↦ ⟨finite_config_reach, ncard_config_reach_le⟩, fun _ _ ↦ exists_short_config_acceptsWord⟩

open SplitPoints.MarkedGraph in
open SplitWindows.Examples SplitWindows.Examples.Sym in
/-- **Theorem 12, the membership proof, an instance**. The paper has no example here: this item
instantiates the statements above. Over `{a, ab, b}` with the window `ab` and the input `ab`: at gap
`0` the graph accepts when asked for a set bit and not when asked for a clear one, at gap `1`, which
the token `ab` crosses, it is the other way around, and at gap `2` the end of the input sets the
bit. -/
theorem theorem_12_membership_example :
    (strictOne.config [a, b] 0 true).AcceptsWord [a, b] ∧
      ¬ (strictOne.config [a, b] 0 false).AcceptsWord [a, b] ∧
      (strictOne.config [a, b] 1 false).AcceptsWord [a, b] ∧
        ¬ (strictOne.config [a, b] 1 true).AcceptsWord [a, b] ∧
      (strictOne.config [a, b] 2 true).AcceptsWord [a, b] ∧
        ¬ (strictOne.config [a, b] 2 false).AcceptsWord [a, b] :=
  strictOne_config

open SplitPoints.MarkedGraph in
/-- **Theorem 12** (Gap verdicts), the length bounds of the membership proof. A gap `g ≤ k` of a
window of `k` bytes that is a boundary at some occurrence in a completely tokenizable input is a
boundary at an occurrence in a completely tokenizable input of fewer than `3 (k + 1) (n + 1) 2 ^ n`
bytes, for `n` live states, and a gap that a token crosses at some occurrence is crossed at an
occurrence in an input below the same bound. -/
theorem theorem_12_membership_lengths [Finite σ] (W : List α) (g : ℕ) (hg : g ≤ W.length) :
    ((∃ u v : List α, A.Complete (u ++ W ++ v) ∧ A.Boundary (u ++ W ++ v) (u.length + g)) →
        ∃ u v : List α, A.Complete (u ++ W ++ v) ∧ A.Boundary (u ++ W ++ v) (u.length + g) ∧
          (u ++ W ++ v).length <
            3 * (W.length + 1) * (({q | A.Live q}.ncard + 1) * 2 ^ {q | A.Live q}.ncard)) ∧
      ((∃ u v : List α, A.Complete (u ++ W ++ v) ∧ ¬ A.Boundary (u ++ W ++ v) (u.length + g)) →
        ∃ u v : List α, A.Complete (u ++ W ++ v) ∧ ¬ A.Boundary (u ++ W ++ v) (u.length + g) ∧
          (u ++ W ++ v).length <
            3 * (W.length + 1) * (({q | A.Live q}.ncard + 1) * 2 ^ {q | A.Live q}.ncard)) :=
  ⟨exists_short_boundary_occurrence hg, exists_short_crossing_occurrence hg⟩

open SplitPoints.MarkedGraph in
/-- **Corollary 7** (Long refutations), the upper bound. No larger order is possible: a gap of a
window of `k` bytes that is a boundary at some occurrence, over a token automaton of `n` states, is
a boundary at an occurrence in an input of fewer than `3 (k + 1) (n + 1) 2 ^ n` bytes. The same
holds for a gap that a token crosses. -/
theorem corollary_7_upper_bound [Finite σ] (W : List α) (g : ℕ) (hg : g ≤ W.length) :
    ((∃ u v : List α, A.Complete (u ++ W ++ v) ∧ A.Boundary (u ++ W ++ v) (u.length + g)) →
        ∃ u v : List α, A.Complete (u ++ W ++ v) ∧ A.Boundary (u ++ W ++ v) (u.length + g) ∧
          (u ++ W ++ v).length < 3 * (W.length + 1) * ((Nat.card σ + 1) * 2 ^ Nat.card σ)) ∧
      ((∃ u v : List α, A.Complete (u ++ W ++ v) ∧ ¬ A.Boundary (u ++ W ++ v) (u.length + g)) →
        ∃ u v : List α, A.Complete (u ++ W ++ v) ∧ ¬ A.Boundary (u ++ W ++ v) (u.length + g) ∧
          (u ++ W ++ v).length < 3 * (W.length + 1) * ((Nat.card σ + 1) * 2 ^ Nat.card σ)) :=
  ⟨exists_short_boundary_occurrence_card hg, exists_short_crossing_occurrence_card hg⟩

/-! ## Section 11: a given window, Lemma 7 and Theorem 13 -/

/-- **Lemma 7** (Short contexts), the two lists. For every state `q` that some non-empty word leads
to from `q₀`, `u_q` is a shortest such word. For every state `p` and every `b` that is a state or
`⊥`, `v_{p,b}` is a shortest non-empty word such that `δ(p, v_{p,b})` accepts and `δ(b, v')` accepts
for no non-empty prefix `v'` of it, when such a word exists. `𝒰` holds the empty word and the words
`u_q`, `𝒱` the empty word and the words `v_{p,b}`, and the third set the empty word and the words
`v_{p,⊥}`. -/
theorem lemma_7_lists (C : A.ShortContexts) :
    (∀ q, (∃ w, w ≠ [] ∧ A.run A.init w = some q) →
      (C.entry q ≠ [] ∧ A.run A.init (C.entry q) = some q) ∧
        ∀ w, w ≠ [] ∧ A.run A.init w = some q → (C.entry q).length ≤ w.length) ∧
      (∀ (p : σ) (b : Option σ) (isExit : List α → Prop),
        (∀ v, isExit v ↔ v ≠ [] ∧ (∃ q, A.run p v = some q ∧ A.Accepting q) ∧
          ∀ v', v' ≠ [] → v' <+: v → ¬ ∃ q, (b.bind fun s ↦ A.run s v') = some q ∧ A.Accepting q) →
        (∃ v, isExit v) → isExit (C.exit p b) ∧ ∀ v, isExit v → (C.exit p b).length ≤ v.length) ∧
      (∀ u, u ∈ C.U ↔ u = [] ∨ ∃ q, (∃ w, w ≠ [] ∧ A.run A.init w = some q) ∧ u = C.entry q) ∧
      (∀ v, v ∈ C.V ↔ v = [] ∨ ∃ p b, (∃ w, A.Exit p b w) ∧ v = C.exit p b) ∧
      ∀ v, v ∈ C.Vbot ↔ v = [] ∨ ∃ p, (∃ w, A.Exit p none w) ∧ v = C.exit p none := by
  refine ⟨fun q hq ↦ C.entry_spec q hq, fun p b isExit his hex ↦
    ?_, fun _ ↦ Iff.rfl, fun _ ↦ Iff.rfl,
    fun _ ↦ Iff.rfl⟩
  have heq : ∀ v, isExit v ↔ A.Exit p b v := fun v ↦ (his v).trans Iff.rfl
  obtain ⟨v, hv⟩ := hex
  have hsh := C.exit_spec p b ⟨v, (heq v).1 hv⟩
  exact ⟨(heq _).2 hsh.1, fun v' hv' ↦ hsh.2 v' ((heq v').1 hv')⟩

/-- **Lemma 7** (Short contexts), the choices exist. The shortest words can be fixed for every token
automaton, so the statements about a choice of them are about something. -/
theorem lemma_7_choices : Nonempty A.ShortContexts :=
  exists_choices A

/-- **Lemma 7** (Short contexts), the lengths. Over `n` states, each word of `𝒰` has at most `n`
bytes, each word of `𝒱` at most `n²`, and those with `b = ⊥` at most `n`. -/
theorem lemma_7_lengths [Finite σ] (C : A.ShortContexts) :
    (∀ u ∈ C.U, u.length ≤ Nat.card σ) ∧ (∀ v ∈ C.V, v.length ≤ Nat.card σ ^ 2) ∧
      ∀ v ∈ C.Vbot, v.length ≤ Nat.card σ :=
  C.length_bounds

/-- **Lemma 7** (Short contexts). Let `W` be a window, `g` a gap of it and `o` an origin. If `W`
occurs in a completely tokenizable input, then `u W v` is completely tokenizable for some `u ∈ 𝒰`
and some `v` that is empty or one of the words `v_{p,⊥}`. If a token crosses gap `g` at some
occurrence of `W` in a completely tokenizable input, then such `u` and `v` can be chosen so that a
token crosses gap `g` at the occurrence at offset `|u|` in `u W v`. If at some such occurrence the
token containing the last byte of `W` does not begin at gap `o`, then the same holds at the
occurrence at offset `|u|` in `u W v` for some `u ∈ 𝒰` and `v ∈ 𝒱`. -/
theorem lemma_7 (C : A.ShortContexts) (W : List α) (g o : ℕ) (hg : g ≤ W.length) :
    ((∃ a c : List α, A.Complete (a ++ W ++ c)) →
      ∃ u ∈ C.U, ∃ v ∈ C.Vbot, A.Complete (u ++ W ++ v)) ∧
      ((∃ a c : List α, A.Complete (a ++ W ++ c) ∧ ¬ A.Boundary (a ++ W ++ c) (a.length + g)) →
        ∃ u ∈ C.U, ∃ v ∈ C.Vbot, A.Complete (u ++ W ++ v) ∧
          ¬ A.Boundary (u ++ W ++ v) (u.length + g)) ∧
      ((∃ a c : List α, A.Complete (a ++ W ++ c) ∧
          ¬ A.Covers (a ++ W ++ c) (a.length + o) (a.length + W.length - 1)) →
        ∃ u ∈ C.U, ∃ v ∈ C.V, A.Complete (u ++ W ++ v) ∧
          ¬ A.Covers (u ++ W ++ v) (u.length + o) (u.length + W.length - 1)) :=
  ⟨fun h ↦ C.occurs h, fun ⟨_, _, hx, hcross⟩ ↦ C.crossing hg hx hcross,
    fun ⟨_, _, hx, href⟩ ↦ C.refutation hx href⟩

open SplitWindows.Examples SplitWindows.Examples.Sym in
/-- **Lemma 7, an instance**. The paper has no example here: this item instantiates the statements
above. Over `{a, ab, b}`, `a` is the word `u_q` of the state reached by `a` and `b` is the word
`v_{p,⊥}` of that state; with `b` the start state that state has no word `v_{p,b}`, and the state
reached by `ab` has none for `⊥`. Over `{a, abx, b, x}` the automaton, a trie, has six live states,
the prefixes of the four words. The input `abx` is completely tokenizable and in it the token
containing the last byte of the window `ab` does not begin at gap 1, and an input shows the same
between a left context of at most 6 bytes and a right context of at most 36. -/
theorem lemma_7_examples :
    strictOne.IsShortestEntry [a] [a] ∧ strictOne.IsShortestExit [a] none [b] ∧
      (¬ ∃ v, strictOne.Exit [a] (some []) v) ∧ (¬ ∃ v, strictOne.Exit [a, b] none v) ∧
      ({q | anchored.Live q}.Finite ∧ {q | anchored.Live q}.ncard = 6) ∧
      (anchored.Complete [a, b, x] ∧ ¬ anchored.Covers [a, b, x] 1 1) ∧
      ∃ u v : List Sym, anchored.Complete (u ++ [a, b] ++ v) ∧
        ¬ anchored.Covers (u ++ [a, b] ++ v) (u.length + 1) (u.length + 2 - 1) ∧
          u.length ≤ 6 ∧ v.length ≤ 6 ^ 2 :=
  ⟨strictOne_entries.1, strictOne_exits.1, strictOne_exits.2.1,
    strictOne_exits.2.2, anchored_live_ncard,
    anchored_not_covers, anchored_short_refutation⟩

/-- **Theorem 13** (A given window), the length bounds. Over a token automaton of `n` states and a
window of `k` bytes, an occurrence of the window and a token crossing a given gap at an occurrence
are each found in an input of at most `k + 2n` bytes, and an occurrence at which the token
containing the window's last byte does not begin at a given origin in one of at most `k + n² + n`
bytes, when some completely tokenizable input has one. -/
theorem theorem_13_length_bounds [Finite σ] (W : List α) (g o : ℕ) (hg : g ≤ W.length) :
    ((∃ a c : List α, A.Complete (a ++ W ++ c)) →
        ∃ u v : List α, A.Complete (u ++ W ++ v) ∧
          (u ++ W ++ v).length ≤ W.length + 2 * Nat.card σ) ∧
      ((∃ a c : List α, A.Complete (a ++ W ++ c) ∧ ¬ A.Boundary (a ++ W ++ c) (a.length + g)) →
        ∃ u v : List α, A.Complete (u ++ W ++ v) ∧ ¬ A.Boundary (u ++ W ++ v) (u.length + g) ∧
          (u ++ W ++ v).length ≤ W.length + 2 * Nat.card σ) ∧
      ((∃ a c : List α, A.Complete (a ++ W ++ c) ∧
          ¬ A.Covers (a ++ W ++ c) (a.length + o) (a.length + W.length - 1)) →
        ∃ u v : List α, A.Complete (u ++ W ++ v) ∧
          ¬ A.Covers (u ++ W ++ v) (u.length + o) (u.length + W.length - 1) ∧
          (u ++ W ++ v).length ≤ W.length + Nat.card σ ^ 2 + Nat.card σ) :=
  ⟨fun h ↦ exists_short_occurrence h, fun ⟨_, _, hx, hcross⟩ ↦ exists_short_crossing hg hx hcross,
    fun ⟨_, _, hx, href⟩ ↦ exists_short_refutation hx href⟩

/-- **Theorem 13, the lists decide the questions**. The three questions are decided by scanning
`u W v` for the words of the lists: `W` occurs in a completely tokenizable input exactly when some
`u W v` with `u ∈ 𝒰` and `v` empty or a word `v_{p,⊥}` is completely tokenizable; a token crosses
gap `g` at some occurrence exactly when one does at offset `|u|` in such an input, so that the
verdict forced is the complement; and the token containing the last byte of `W` fails to begin at
gap `o` at some occurrence exactly when it does at offset `|u|` in a completely tokenizable `u W v`
with `u ∈ 𝒰` and `v ∈ 𝒱`. -/
theorem theorem_13_lists (C : A.ShortContexts) (W : List α) (g o : ℕ) (hg : g ≤ W.length) :
    (A.Occurs W ↔ ∃ u ∈ C.U, ∃ v ∈ C.Vbot, A.Complete (u ++ W ++ v)) ∧
      ((∃ a c : List α, A.Complete (a ++ W ++ c) ∧ ¬ A.Boundary (a ++ W ++ c) (a.length + g)) ↔
        ∃ u ∈ C.U, ∃ v ∈ C.Vbot, A.Complete (u ++ W ++ v) ∧
          ¬ A.Boundary (u ++ W ++ v) (u.length + g)) ∧
      (A.Forced W g ↔
        ∀ u ∈ C.U, ∀ v ∈ C.Vbot,
          A.Complete (u ++ W ++ v) → A.Boundary (u ++ W ++ v) (u.length + g)) ∧
      ((∃ a c : List α, A.Complete (a ++ W ++ c) ∧
          ¬ A.Covers (a ++ W ++ c) (a.length + o) (a.length + W.length - 1)) ↔
        ∃ u ∈ C.U, ∃ v ∈ C.V, A.Complete (u ++ W ++ v) ∧
          ¬ A.Covers (u ++ W ++ v) (u.length + o) (u.length + W.length - 1)) :=
  ⟨C.occurs_iff, C.exists_crossing_iff hg, C.forced_iff hg,
    ⟨fun ⟨_, _, hx, href⟩ ↦ C.refutation hx href, fun ⟨u, _, v, _, hx, href⟩ ↦ ⟨u, v, hx, href⟩⟩⟩

/-- **Theorem 13, the sizes of the lists**. Over `n` states the lists are finite: the list `𝒰` has
at most `n + 1` words and the list `𝒱` at most `n² + 1`. -/
theorem theorem_13_list_sizes [Finite σ] (C : A.ShortContexts) :
    (C.U.Finite ∧ C.U.ncard ≤ Nat.card σ + 1) ∧ C.V.Finite ∧ C.V.ncard ≤ Nat.card σ ^ 2 + 1 :=
  ⟨⟨C.finite.1, C.ncard_le.1⟩, C.finite.2, C.ncard_le.2⟩

open SplitWindows.GivenWindow in
/-- **Theorem 13** (A given window), the token sets of the reductions over two symbols. Over a graph
with `N` vertices the two token automata have the symbols `0` and `1`, one token kind, and the
`(N + 1) N + 3` states `q₀`, `Z`, `D` and `(v, j)` for every vertex `v` and every `j` from `0` to
`N`. In both nothing enters the root, the root does not accept and it is not re-entrant. In the
first `D` alone accepts, and in the second `D` and `Z` accept. -/
theorem theorem_13_hardness_token_sets {N : ℕ} (E : Fin N → Fin N → Prop) (s t : Fin N) :
    Nat.card (St N) = (N + 1) * N + 3 ∧
      ((∀ p p' c, (aut E s t).step p c = some p' → p' ≠ St.root) ∧ ¬ (aut E s t).Accepting St.root ∧
        ¬ (aut E s t).ReEntrant ∧ ∀ q, (aut E s t).Accepting q ↔ q = St.D) ∧
      ((∀ p p' c, (autOcc E s t).step p c = some p' → p' ≠ St.root) ∧
        ¬ (autOcc E s t).Accepting St.root ∧
        ¬ (autOcc E s t).ReEntrant ∧ ∀ q, (autOcc E s t).Accepting q ↔ q = St.D ∨ q = St.Z) :=
  ⟨card_st, ⟨fun _ _ _ h ↦
    step_ne_root h, not_accepting_root, not_reEntrant, fun _ ↦ accepting_iff⟩,
    ⟨fun _ _ _ h ↦ step_ne_root h, not_accepting_root, not_reEntrant, fun _ ↦ accepting_occ_iff⟩⟩

open SplitWindows.GivenWindow in
/-- **Theorem 13** (A given window), the tokens of the first reduction. The tokens are `1` and the
words `00 y 1` for `y` leading from `(s, 0)` to `(t, 0)`, and such a `y` exists exactly when a path
leads from `s` to `t`. -/
theorem theorem_13_hardness_tokens {N : ℕ} (E : Fin N → Fin N → Prop) (s t : Fin N) :
    (∀ f : List Bool, (aut E s t).Word f ↔
        f = [true] ∨
          ∃ y, f = false :: false :: (y ++ [true]) ∧
          (aut E s t).run (St.P s 0) y = some (St.P t 0)) ∧
      ((∃ y, (aut E s t).run (St.P s 0) y = some (St.P t 0)) ↔ Relation.ReflTransGen E s t) :=
  ⟨fun _ ↦ word_iff, exists_run_iff⟩

open SplitWindows.GivenWindow in
/-- **Theorem 13** (A given window), the reduction over two symbols. For the window `1`: it occurs
in a completely tokenizable input; a token crosses gap `0` at some occurrence in a completely
tokenizable input exactly when a path leads from `s` to `t`; and gap `0` is forced, the pair
`(1, 0)` is a certified split window, and the pair is a witnessed one, each exactly when no path
leads from `s` to `t`. -/
theorem theorem_13_hardness_reduction {N : ℕ} (E : Fin N → Fin N → Prop) (s t : Fin N) :
    (aut E s t).Occurs [true] ∧
      ((∃ u v : List Bool, (aut E s t).Complete (u ++ [true] ++ v) ∧
          ¬ (aut E s t).Boundary (u ++ [true] ++ v) (u.length + 0)) ↔ Relation.ReflTransGen E s t) ∧
      ((aut E s t).Forced [true] 0 ↔ ¬ Relation.ReflTransGen E s t) ∧
      ((aut E s t).CertifiedWindow [true] 0 ↔ ¬ Relation.ReflTransGen E s t) ∧
      ((aut E s t).Witnessed [true] 0 ↔ ¬ Relation.ReflTransGen E s t) :=
  ⟨occurs_one, exists_crossing_iff, forced_iff, certifiedWindow_iff, witnessed_iff⟩

open SplitWindows.GivenWindow in
/-- **Theorem 13** (A given window), the reduction for occurrence. In the second automaton, without
the transition from the root on `1` and with `Z` accepting as well, the tokens are `0` and the words
`00 y 1` for `y` leading from `(s, 0)` to `(t, 0)`, the scan of an input `00 y 1` is that one token,
and the window `1` occurs in a completely tokenizable input exactly when a path leads from `s` to
`t`. -/
theorem theorem_13_hardness_occurrence {N : ℕ} (E : Fin N → Fin N → Prop) (s t : Fin N) :
    (∀ f : List Bool, (autOcc E s t).Word f ↔
        f = [false] ∨
          ∃ y, f = false :: false :: (y ++ [true]) ∧
            (autOcc E s t).run (St.P s 0) y = some (St.P t 0)) ∧
      (∀ y, (autOcc E s t).run (St.P s 0) y = some (St.P t 0) →
        (autOcc E s t).tok (false :: false :: (y ++ [true])) = [((), y.length + 3)]) ∧
      ((autOcc E s t).Occurs [true] ↔ Relation.ReflTransGen E s t) :=
  ⟨fun _ ↦ word_occ_iff, fun _ h ↦ tok_occ_long h, occurs_occ_iff⟩

open SplitWindows.GivenWindow in
/-- **Theorem 13** (A given window), the states that are not live. These reductions do not make
every state live: in both automata a state `(v, j)` is live exactly when some word leads to it from
the root and some word leads from it to `(t, 0)`, so the states `(v, j)` from which `(t, 0)` is not
reached are not live, among them every state of a vertex `v` from which no path leads to `t`. In the
graph on two vertices with the single edge from `0` to `1`, asked for a path from `1` to `0`, the
state `(1, 0)` is reached on `00` and is not live, in both automata. -/
theorem theorem_13_hardness_not_live {N : ℕ} (E : Fin N → Fin N → Prop) (s t : Fin N) :
    (∀ (v : Fin N) (j : Fin (N + 1)),
        ((aut E s t).Live (St.P v j) ↔
          (∃ u, (aut E s t).run St.root u = some (St.P v j)) ∧
            ∃ y, (aut E s t).run (St.P v j) y = some (St.P t 0)) ∧
        ((autOcc E s t).Live (St.P v j) ↔
          (∃ u, (autOcc E s t).run St.root u = some (St.P v j)) ∧
            ∃ y, (autOcc E s t).run (St.P v j) y = some (St.P t 0)) ∧
        (¬ Relation.ReflTransGen E v t →
          ¬ (aut E s t).Live (St.P v j) ∧ ¬ (autOcc E s t).Live (St.P v j))) ∧
      ((aut OneEdge 1 0).run St.root [false, false] = some (St.P 1 0) ∧
        ¬ (aut OneEdge 1 0).Live (St.P 1 0)) ∧
      (autOcc OneEdge 1 0).run St.root [false, false] = some (St.P 1 0) ∧
        ¬ (autOcc OneEdge 1 0).Live (St.P 1 0) :=
  ⟨fun _ _ ↦ ⟨live_P_iff, live_P_iff, fun h ↦ ⟨not_live_P h, not_live_P h⟩⟩, oneEdge_not_live false,
    oneEdge_not_live true⟩

open SplitWindows.GivenWindowLive in
/-- **Theorem 13** (A given window), the token set over live automata. The token automaton has the
seven symbols `0`, `1`, `a`, `c`, `e`, `#`, `!` and one token kind. Whatever the graph is, every
state is live; nothing enters the root, the root does not accept and it is not re-entrant; and the
accepting states are `A` and `D`. -/
theorem theorem_13_live_token_set {N : ℕ} (E : Fin N → Fin N → Prop) (s t : Fin N) :
    Nat.card Sym = 7 ∧ (∀ q, (aut E s t).Live q) ∧
      (∀ p p' b, (aut E s t).step p b = some p' → p' ≠ St.root) ∧ ¬ (aut E s t).Accepting St.root ∧
      ¬ (aut E s t).ReEntrant ∧ ∀ q, (aut E s t).Accepting q ↔ q = St.A ∨ q = St.D :=
  ⟨card_sym, live_all, fun _ _ _ h ↦
    step_ne_root h, not_accepting_root, not_reEntrant, fun _ ↦ accepting_iff⟩

open SplitWindows.GivenWindowLive in
/-- **Theorem 13** (A given window), the reduction over live automata. The window `ac` occurs in a
completely tokenizable input, and the pair `(ac, 0)` is a certified split window, and a witnessed
one, exactly when no path leads from `s` to `t`. When a path leads there, along a word `y` over `0`
and `1` from `(s, 1)` to `(t, 1)`, here `P s 0` and `P t 0`, the input `a c y #` scans as `a` and
`c y #`. -/
theorem theorem_13_live_reduction {N : ℕ} (E : Fin N → Fin N → Prop) (s t : Fin N) :
    (aut E s t).Occurs [Sym.a, Sym.c] ∧
      ((aut E s t).CertifiedWindow [Sym.a, Sym.c] 0 ↔ ¬ Relation.ReflTransGen E s t) ∧
      ((aut E s t).Witnessed [Sym.a, Sym.c] 0 ↔ ¬ Relation.ReflTransGen E s t) ∧
      ∀ y : List Sym, (∀ b ∈ y, b = Sym.zero ∨ b = Sym.one) →
        (aut E s t).run (St.P s ⟨0, s.pos⟩) y = some (St.P t ⟨0, t.pos⟩) →
        (aut E s t).tok (Sym.a :: Sym.c :: (y ++ [Sym.hash])) = [((), 1), ((), y.length + 2)] :=
  ⟨occurs_ac, certifiedWindow_iff, witnessed_iff, fun _ hb hy ↦ tok_acy_hash hb hy⟩

open SplitWindows.GivenWindowLive SplitWindows.GivenWindowCoded in
/-- **Theorem 13** (A given window), the coding over three symbols. Write `a` as `2`, `c` as `1` and
`0`, `1`, `e`, `#`, `!` as `0 1^i 0` for `i = 0, …, 4`, and let every state read the codewords of
its symbols through a trie of fresh states. Every state of the coded automaton is live, nothing
enters its start state, which does not accept and is not re-entrant, the window `21` occurs in a
completely tokenizable input only as the coding of an occurrence of `ac` in a completely tokenizable
input, and the pair `(21, 0)` is a certified split window, and a witnessed one, exactly when no path
leads from `s` to `t`. -/
theorem theorem_13_three_symbols {N : ℕ} (E : Fin N → Fin N → Prop) (s t : Fin N) :
    (enc3 Sym.a = [2] ∧ enc3 Sym.c = [1] ∧ enc3 Sym.zero = [0, 0] ∧ enc3 Sym.one = [0, 1, 0] ∧
        enc3 Sym.e = [0, 1, 1, 0] ∧ enc3 Sym.hash = [0, 1, 1, 1, 0] ∧
          enc3 Sym.bang = [0, 1, 1, 1, 1, 0]) ∧
      (∀ sp, ((aut E s t).codedTrie (decOfEnc enc3)).Live sp) ∧
      (∀ sp c, ((aut E s t).codedTrie (decOfEnc enc3)).step sp c ≠
        some ((aut E s t).codedTrie (decOfEnc enc3)).init) ∧
      ¬ ((aut E s t).codedTrie (decOfEnc enc3)).Accepting
        ((aut E s t).codedTrie (decOfEnc enc3)).init ∧
      ¬ ((aut E s t).codedTrie (decOfEnc enc3)).ReEntrant ∧
      (∀ uc vc : List (Fin 3),
        ((aut E s t).codedTrie (decOfEnc enc3)).Complete (uc ++ [2, 1] ++ vc) →
        ∃ u v, uc = encode enc3 u ∧ vc = encode enc3 v ∧
          (aut E s t).Complete (u ++ [Sym.a, Sym.c] ++ v)) ∧
      (((aut E s t).codedTrie (decOfEnc enc3)).CertifiedWindow [2, 1] 0 ↔
        ¬ Relation.ReflTransGen E s t) ∧
      (((aut E s t).codedTrie (decOfEnc enc3)).Witnessed [2, 1] 0 ↔
        ¬ Relation.ReflTransGen E s t) :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, live3, coded_step_ne_init', coded_not_accepting_init,
    coded_not_reEntrant enc3_ne_nil enc3_prefix, fun _ _ hx ↦
      occurrence3 hx, certifiedWindow3_iff, witnessed3_iff⟩

open SplitWindows.GivenWindowLive SplitWindows.GivenWindowCoded in
/-- **Theorem 13** (A given window), the coding over two symbols. Write `a` as `1`, `c` as `01` and
`0`, `1`, `e`, `#`, `!` as `00 1^i 00` for `i = 0, …, 4`, and let every state read the codewords of
its symbols through a trie of fresh states. Every state of the coded automaton is live, nothing
enters its start state, which does not accept and is not re-entrant, the window `101` occurs in a
completely tokenizable input only as the coding of an occurrence of `ac` in a completely tokenizable
input, and the pair `(101, 0)` is a certified split window, and a witnessed one, exactly when no
path leads from `s` to `t`. -/
theorem theorem_13_two_symbols {N : ℕ} (E : Fin N → Fin N → Prop) (s t : Fin N) :
    (enc2 Sym.a = [true] ∧ enc2 Sym.c = [false, true] ∧
      enc2 Sym.zero = [false, false, false, false] ∧
        enc2 Sym.one = [false, false, true, false, false] ∧
        enc2 Sym.e = [false, false, true, true, false, false] ∧
        enc2 Sym.hash = [false, false, true, true, true, false, false] ∧
        enc2 Sym.bang = [false, false, true, true, true, true, false, false]) ∧
      (∀ sp, ((aut E s t).codedTrie (decOfEnc enc2)).Live sp) ∧
      (∀ sp c, ((aut E s t).codedTrie (decOfEnc enc2)).step sp c ≠
        some ((aut E s t).codedTrie (decOfEnc enc2)).init) ∧
      ¬ ((aut E s t).codedTrie (decOfEnc enc2)).Accepting
        ((aut E s t).codedTrie (decOfEnc enc2)).init ∧
      ¬ ((aut E s t).codedTrie (decOfEnc enc2)).ReEntrant ∧
      (∀ uc vc : List Bool,
        ((aut E s t).codedTrie (decOfEnc enc2)).Complete (uc ++ [true, false, true] ++ vc) →
        ∃ u v, uc = encode enc2 u ∧ vc = encode enc2 v ∧
          (aut E s t).Complete (u ++ [Sym.a, Sym.c] ++ v)) ∧
      (((aut E s t).codedTrie (decOfEnc enc2)).CertifiedWindow [true, false, true] 0 ↔
        ¬ Relation.ReflTransGen E s t) ∧
      (((aut E s t).codedTrie (decOfEnc enc2)).Witnessed [true, false, true] 0 ↔
        ¬ Relation.ReflTransGen E s t) :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, live2, coded_step_ne_init', coded_not_accepting_init,
    coded_not_reEntrant enc2_ne_nil enc2_prefix, fun _ _ hx ↦
      occurrence2 hx, certifiedWindow2_iff, witnessed2_iff⟩

open SplitWindows.GivenWindow in
/-- **Theorem 13, the hardness reductions, an instance**. The paper has no example here: this item
instantiates the statements above on a graph with a path and on one with none. In the graph on two
vertices with the single edge from `0` to `1` a path leads from `0` to `1` and none from `1` to `0`.
For the first question a token crosses gap `0` of the window `1`, the pair `(1, 0)` is not
certified, `1` occurs in the second automaton, and the pairs `(ac, 0)`, `(21, 0)` and `(101, 0)` are
not certified. For the second question gap `0` is forced, the pair `(1, 0)` is witnessed, `1` does
not occur in the second automaton, and the pairs `(ac, 0)`, `(21, 0)` and `(101, 0)` are witnessed.
-/
theorem theorem_13_hardness_instances :
    ((∃ u v : List Bool, (aut OneEdge 0 1).Complete (u ++ [true] ++ v) ∧
          ¬ (aut OneEdge 0 1).Boundary (u ++ [true] ++ v) (u.length + 0)) ∧
        ¬ (aut OneEdge 0 1).CertifiedWindow [true] 0 ∧ (autOcc OneEdge 0 1).Occurs [true] ∧
        ¬ (GivenWindowLive.aut OneEdge 0 1).CertifiedWindow
          [GivenWindowLive.Sym.a, GivenWindowLive.Sym.c] 0 ∧
        ¬ (GivenWindowCoded.aut3 OneEdge 0 1).CertifiedWindow [2, 1] 0 ∧
        ¬ (GivenWindowCoded.aut2 OneEdge 0 1).CertifiedWindow [true, false, true] 0) ∧
      (aut OneEdge 1 0).Forced [true] 0 ∧ (aut OneEdge 1 0).Witnessed [true] 0 ∧
      ¬ (autOcc OneEdge 1 0).Occurs [true] ∧
      (GivenWindowLive.aut OneEdge 1 0).Witnessed [GivenWindowLive.Sym.a, GivenWindowLive.Sym.c] 0 ∧
      (GivenWindowCoded.aut3 OneEdge 1 0).Witnessed [2, 1] 0 ∧
      (GivenWindowCoded.aut2 OneEdge 1 0).Witnessed [true, false, true] 0 :=
  ⟨⟨oneEdge_forward.1, oneEdge_forward.2.2.1, oneEdge_forward.2.2.2.2,
      GivenWindowLive.oneEdge_pair.1,
      GivenWindowCoded.oneEdge_coded.1.1, GivenWindowCoded.oneEdge_coded.2.1⟩,
    oneEdge_backward.1, oneEdge_backward.2.2.1, oneEdge_backward.2.2.2,
      GivenWindowLive.oneEdge_pair.2.2.2,
    GivenWindowCoded.oneEdge_coded.1.2.2.2, GivenWindowCoded.oneEdge_coded.2.2.2.2⟩

open SplitWindows.TwoBytes in
/-- **Theorem 13** (A given window), the pairs decided by one gap. For a window of one byte the pair
`(W, 0)` is certified exactly when gap `0` is forced, and for a window `x y` of two bytes the pair
`(x y, 1)` exactly when gap `1` is. The pair `(x y, 0)` is not certified unless gap `0` is forced.
-/
theorem theorem_13_short_windows_one_gap (b x y : α) :
    (A.CertifiedWindow [b] 0 ↔ A.Forced [b] 0) ∧ (A.CertifiedWindow [x, y] 1 ↔ A.Forced [x, y] 1) ∧
      (A.CertifiedWindow [x, y] 0 → A.Forced [x, y] 0) :=
  ⟨certifiedWindow_singleton_iff, certifiedWindow_two_bytes_one_iff, forced_zero_of_certifiedWindow⟩

open SplitWindows.TwoBytes in
/-- **Theorem 13** (A given window), the origin `0` when gap `0` is forced. Let gap `0` of `x y` be
forced. No accepted word contains `x y` after its first byte. An occurrence refutes the origin `0`
exactly when a token begins at its gap `1`, which is where the token containing `y` then begins. At
such an occurrence the scan has committed the single byte `x`, an accepted word, and the token at
gap `1` is `y` followed by the first `k` bytes `v'` of what follows the occurrence: the next token
boundary of the input after gap `1` lies `k + 1` bytes later, and `y v'` is an accepted word. The
input `x y v'`, cut down to that byte and that token, is still scanned as the two: it is completely
tokenizable with the boundaries `0`, `1` and its end. -/
theorem theorem_13_short_windows_forced (x y : α) (hf : A.Forced [x, y] 0) :
    (∀ a b : List α, a ≠ [] → ¬ A.Word (a ++ [x, y] ++ b)) ∧
      ∀ u v : List α, A.Complete (u ++ [x, y] ++ v) →
        ((¬ A.Covers (u ++ [x, y] ++ v) (u.length + 0) (u.length + [x, y].length - 1) ↔
            A.Boundary (u ++ [x, y] ++ v) (u.length + 1)) ∧
          (A.Boundary (u ++ [x, y] ++ v) (u.length + 1) ↔
            A.Covers (u ++ [x, y] ++ v) (u.length + 1) (u.length + 1)) ∧
          (A.Boundary (u ++ [x, y] ++ v) (u.length + 1) →
            ∃ k, k ≤ v.length ∧ A.Word [x] ∧ A.Word (y :: v.take k) ∧
              A.Boundary (u ++ [x, y] ++ v) (u.length + 1 + (k + 1)) ∧
              (∀ e, A.Boundary (u ++ [x, y] ++ v) e →
                e ≤ u.length + 1 ∨ u.length + 1 + (k + 1) ≤ e) ∧
              A.Complete ([x, y] ++ v.take k) ∧
              ∀ c, A.Boundary ([x, y] ++ v.take k) c ↔ c = 0 ∨ c = 1 ∨ c = k + 2)) := by
  refine ⟨fun a b ha ↦ not_word_of_forced hf ha, fun u v hz ↦
    ⟨?_, boundary_one_iff_covers hz, fun h1 ↦
    exists_cut_down hz (hf u v hz) h1⟩⟩
  have h := refutes_zero_iff_of_forced hf (u := u) (v := v)
  exact ⟨fun hno ↦ (h.1 ⟨hz, hno⟩).2, fun hb ↦ (h.2 ⟨hz, hb⟩).2⟩

open SplitWindows.TwoBytes in
/-- **Theorem 13** (A given window), the case `x ≠ y` over two symbols. Let every symbol be `x` or
`y`, with `x ≠ y`, and let gap `0` of `x y` be forced. Some completely tokenizable input has an
occurrence of `x y` at which the token containing `y` does not begin at gap `0` exactly when
`δ(q₀, x)` accepts, some word `y^j` with `j ≥ 1` is accepted, and for the least such `j` no word
`x y^l` with `1 ≤ l ≤ j` is accepted. -/
theorem theorem_13_short_windows_two_symbols (x y : α) (hxy : x ≠ y) (h2 : ∀ c : α, c = x ∨ c = y)
    (hf : A.Forced [x, y] 0) :
    (∃ u v : List α, A.Complete (u ++ [x, y] ++ v) ∧
        ¬ A.Covers (u ++ [x, y] ++ v) (u.length + 0) (u.length + [x, y].length - 1)) ↔
      A.Word [x] ∧ ∃ j, 1 ≤ j ∧ A.Word (List.replicate j y) ∧
        (∀ i, 1 ≤ i → i < j → ¬ A.Word (List.replicate i y)) ∧
        ∀ l, 1 ≤ l → l ≤ j → ¬ A.Word (x :: List.replicate l y) :=
  refuted_zero_iff_criterion hxy h2 hf

open SplitWindows.TwoBytes in
/-- **Theorem 13** (A given window), the input `x y^j`. For every automaton and all symbols `x` and
`y`: when `δ(q₀, x)` accepts, `y^j` with `j ≥ 1` is accepted with no shorter `y^i`, `i ≥ 1`,
accepted, and no word `x y^l` with `1 ≤ l ≤ j` is accepted, the input `x y^j` is scanned as `x` and
`y^j`, it refutes the origin `0` of `x y` at offset `0`, and `j ≤ n`. The parameter `j` of the
statement is that `j` minus one, so that the word `y^j` is written with `j + 1` bytes and `j ≥ 1`
needs no hypothesis. -/
theorem theorem_13_short_windows_input [Finite σ] (x y : α) (j : ℕ) (hx : A.Word [x])
    (hy : A.Word (List.replicate (j + 1) y))
    (hmin : ∀ i, 1 ≤ i → i < j + 1 → ¬ A.Word (List.replicate i y))
    (hno : ∀ l, 1 ≤ l → l ≤ j + 1 → ¬ A.Word (x :: List.replicate l y)) :
    A.Complete ([x] ++ List.replicate (j + 1) y) ∧ A.Boundary ([x] ++ List.replicate (j + 1) y) 1 ∧
      (A.Complete ([] ++ [x, y] ++ List.replicate j y) ∧
        ¬ A.Covers ([] ++ [x, y] ++ List.replicate j y) (([] : List α).length + 0)
          (([] : List α).length + [x, y].length - 1)) ∧
      j + 1 ≤ Nat.card σ :=
  ⟨(complete_cons_replicate hx hy hno).1, (complete_cons_replicate hx hy hno).2,
    refutes_cons_replicate hx hy hno,
    least_replicate_le hy hmin⟩

open SplitWindows.TwoBytes in
/-- **Theorem 13** (A given window), the pair `(x y, 0)` with `x ≠ y` over two symbols. It is
certified exactly when gap `0` is forced and the criterion fails. -/
theorem theorem_13_short_windows_two_symbols_certified (x y : α) (hxy : x ≠ y)
    (h2 : ∀ c : α, c = x ∨ c = y) :
    A.CertifiedWindow [x, y] 0 ↔ A.Forced [x, y] 0 ∧
      ¬ (A.Word [x] ∧ ∃ j, 1 ≤ j ∧ A.Word (List.replicate j y) ∧
        (∀ i, 1 ≤ i → i < j → ¬ A.Word (List.replicate i y)) ∧
        ∀ l, 1 ≤ l → l ≤ j → ¬ A.Word (x :: List.replicate l y)) :=
  certifiedWindow_zero_iff_of_ne hxy h2

open SplitWindows.TwoBytes in
/-- **Theorem 13** (A given window), the case `x = y`, over every alphabet. Let `A' = δ(q₀, x)` and
`R = δ(A', x)`. When gap `0` of `x x` is forced, a refuting occurrence for the origin `0` exists
exactly when `A'` accepts and `R` does not, whether `R` is a state or undefined. When `A'` accepts
and `R` does not, the input `x x` is scanned as `x` and `x`. The pair `(x x, 0)` is certified
exactly when gap `0` is forced and either `A'` does not accept or `R` does. -/
theorem theorem_13_short_windows_same_byte (x : α) :
    (A.Forced [x, x] 0 →
      ((∃ u v : List α, A.Complete (u ++ [x, x] ++ v) ∧
          ¬ A.Covers (u ++ [x, x] ++ v) (u.length + 0) (u.length + [x, x].length - 1)) ↔
        (∃ p, A.step A.init x = some p ∧ A.Accepting p) ∧
          ¬ ∃ p r, A.step A.init x = some p ∧ A.step p x = some r ∧ A.Accepting r)) ∧
      ((∃ p, A.step A.init x = some p ∧ A.Accepting p) →
        (¬ ∃ p r, A.step A.init x = some p ∧ A.step p x = some r ∧ A.Accepting r) →
        A.Complete [x, x] ∧ A.Boundary [x, x] 1) ∧
      (A.CertifiedWindow [x, x] 0 ↔ A.Forced [x, x] 0 ∧
        ((¬ ∃ p, A.step A.init x = some p ∧ A.Accepting p) ∨
          ∃ p r, A.step A.init x = some p ∧ A.step p x = some r ∧ A.Accepting r)) := by
  simp only [← word_singleton_iff, ← word_pair_iff]
  exact ⟨refuted_same_iff, complete_same, certifiedWindow_same_iff⟩

open SplitWindows.TwoBytes in
/-- **Theorem 13** (A given window), the bound for the origin `1`. Over every alphabet and `n`
states, if some completely tokenizable input has an occurrence of `x y` at which the token
containing `y` does not begin at gap `1`, which is an occurrence at which a token crosses gap `1`,
then some such input has at most `2n` bytes. -/
theorem theorem_13_short_windows_bound_origin_one [Finite σ] (x y : α) :
    (∀ u v : List α, A.Complete (u ++ [x, y] ++ v) →
      (¬ A.Covers (u ++ [x, y] ++ v) (u.length + 1) (u.length + [x, y].length - 1) ↔
        ¬ A.Boundary (u ++ [x, y] ++ v) (u.length + 1))) ∧
      ((∃ u v : List α, A.Complete (u ++ [x, y] ++ v) ∧
          ¬ A.Covers (u ++ [x, y] ++ v) (u.length + 1) (u.length + [x, y].length - 1)) →
        ∃ u v : List α, (A.Complete (u ++ [x, y] ++ v) ∧
          ¬ A.Covers (u ++ [x, y] ++ v) (u.length + 1) (u.length + [x, y].length - 1)) ∧
          (u ++ [x, y] ++ v).length ≤ 2 * Nat.card σ) := by
  refine ⟨fun u v hz ↦ ?_, exists_short_refutation_one⟩
  have h := refutes_one_iff (A := A) (x := x) (y := y) (u := u) (v := v)
  exact ⟨fun hno ↦ (h.1 ⟨hz, hno⟩).2, fun hb ↦ (h.2 ⟨hz, hb⟩).2⟩

open SplitWindows.TwoBytes in
/-- **Theorem 13** (A given window), the bound for the origin `0`. Over `n` states: when gap `0` of
`x y` is forced and the origin `0` is refuted, an input of at most `n + 1` bytes refutes it, over
two symbols when `x ≠ y`; when gap `0` is not forced, an input of at most `2n + 1` bytes refutes the
origin `0`, over every alphabet. -/
theorem theorem_13_short_windows_bound_origin_zero [Finite σ] (x y : α) :
    ((x ≠ y → ∀ c : α, c = x ∨ c = y) → A.Forced [x, y] 0 →
      (∃ u v : List α, A.Complete (u ++ [x, y] ++ v) ∧
        ¬ A.Covers (u ++ [x, y] ++ v) (u.length + 0) (u.length + [x, y].length - 1)) →
      ∃ u v : List α, (A.Complete (u ++ [x, y] ++ v) ∧
        ¬ A.Covers (u ++ [x, y] ++ v) (u.length + 0) (u.length + [x, y].length - 1)) ∧
        (u ++ [x, y] ++ v).length ≤ Nat.card σ + 1) ∧
      (¬ A.Forced [x, y] 0 →
        ∃ u v : List α, (A.Complete (u ++ [x, y] ++ v) ∧
          ¬ A.Covers (u ++ [x, y] ++ v) (u.length + 0) (u.length + [x, y].length - 1)) ∧
          (u ++ [x, y] ++ v).length ≤ 2 * Nat.card σ + 1) :=
  ⟨exists_short_refutation_of_forced, exists_short_refutation_of_not_forced⟩

open SplitWindows.TwoBytes in
/-- **Theorem 13** (A given window), the linear bound. Over two symbols and `n` states, for a window
`x y` of two bytes and either origin `o`: if some completely tokenizable input has an occurrence of
the window at which the token containing the window's last byte does not begin at gap `o`, then some
such input has at most `2n + 1` bytes. The two symbols are needed only when `x ≠ y`. -/
theorem theorem_13_short_windows_bound [Finite σ] (x y : α) (h2 : x ≠ y → ∀ c : α, c = x ∨ c = y)
    (o : ℕ) (ho : o < 2) (h : ∃ u v : List α, A.Complete (u ++ [x, y] ++ v) ∧
      ¬ A.Covers (u ++ [x, y] ++ v) (u.length + o) (u.length + [x, y].length - 1)) :
    ∃ u v : List α, (A.Complete (u ++ [x, y] ++ v) ∧
      ¬ A.Covers (u ++ [x, y] ++ v) (u.length + o) (u.length + [x, y].length - 1)) ∧
      (u ++ [x, y] ++ v).length ≤ 2 * Nat.card σ + 1 :=
  exists_short_refutation h2 ho h

open SplitWindows.TwoBytes in
/-- **Theorem 13** (A given window), the token set of the cycle family. For two bytes `x ≠ y` and
`n = m + 2 ≥ 2` the automaton has exactly the `n` states `0, …, n - 1`, on a cycle that reads
`x y^(n-1)` from the root `0`: the root reads `x` into the state `1`, every other state `q` reads
`y` into `q + 1` modulo `n`, there are no other transitions, and the state `1` alone accepts. The
tokens are exactly the words `(x y^(n-1))^i x` with `i ≥ 0`. -/
theorem theorem_13_cycle_token_set [DecidableEq α] (x y : α) (hxy : x ≠ y) (m : ℕ) :
    Nat.card (Fin (m + 2)) = m + 2 ∧ (cycle x y m).init = 0 ∧ (cycle x y m).step 0 x = some 1 ∧
      (∀ q : Fin (m + 2), q ≠ 0 → (cycle x y m).step q y = some (q + 1)) ∧
      (∀ (q q' : Fin (m + 2)) (c : α), (cycle x y m).step q c = some q' →
        (c = x ∧ q = 0) ∨ (c = y ∧ q ≠ 0)) ∧
      (∀ q : Fin (m + 2), (cycle x y m).Accepting q ↔ q = 1) ∧
      ∀ f : List α, (cycle x y m).Word f ↔
        ∃ i, f = (List.replicate i (x :: List.replicate (m + 1) y)).flatten ++ [x] :=
  ⟨card_cycle, rfl, by simp [cycle], fun _ hq ↦
    cycle_step_y hxy hq, fun _ _ _ h ↦ (cycle_step hxy h).2,
    fun _ ↦ cycle_accepting, fun _ ↦ cycle_word_iff hxy⟩

open SplitWindows.TwoBytes in
/-- **Theorem 13** (A given window), the cycle family attains the bound. For two bytes `x ≠ y` and
`n = m + 2 ≥ 2` states, a shortest completely tokenizable input with an occurrence of `x y` at which
the token containing `y` does not begin at gap `0` has `2n + 1` bytes, and the token
`(x y^(n-1))^2 x` is one, at its occurrence at offset `n`. -/
theorem theorem_13_cycle_family [DecidableEq α] (x y : α) (hxy : x ≠ y) (m : ℕ) :
    IsLeast {l | ∃ u v : List α, ((cycle x y m).Complete (u ++ [x, y] ++ v) ∧
        ¬ (cycle x y m).Covers (u ++ [x, y] ++ v) (u.length + 0) (u.length + [x, y].length - 1)) ∧
        (u ++ [x, y] ++ v).length = l} (2 * (m + 2) + 1) ∧
      (x :: List.replicate (m + 1) y) ++ [x, y] ++ (List.replicate m y ++ [x]) =
        (List.replicate 2 (x :: List.replicate (m + 1) y)).flatten ++ [x] ∧
      ((cycle x y m).Complete
        ((x :: List.replicate (m + 1) y) ++ [x, y] ++ (List.replicate m y ++ [x])) ∧
        ¬ (cycle x y m).Covers
          ((x :: List.replicate (m + 1) y) ++ [x, y] ++ (List.replicate m y ++ [x]))
          ((x :: List.replicate (m + 1) y).length + 0)
            ((x :: List.replicate (m + 1) y).length + [x, y].length - 1)) :=
  ⟨isLeast_refuting hxy m, by simp [List.replicate_succ], refutes_token_two hxy⟩

open SplitWindows.TwoBytes in
/-- **Theorem 13** (A given window), the family over two symbols. For every `n ≥ 2` some token set
of `n` states over two symbols has a window of two bytes whose origin `0` needs `2n + 1` bytes. -/
theorem theorem_13_cycle_family_two_symbols (n : ℕ) (hn : 2 ≤ n) :
    ∃ (σ : Type) (_ : Finite σ) (B : Automaton Bool σ Unit), Nat.card σ = n ∧
      IsLeast {l | ∃ u v : List Bool, (B.Complete (u ++ [false, true] ++ v) ∧
        ¬ B.Covers (u ++ [false, true] ++ v) (u.length + 0) (u.length + [false, true].length - 1)) ∧
        (u ++ [false, true] ++ v).length = l} (2 * n + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  exact ⟨Fin (m + 2), inferInstance, cycle false true m, card_cycle, isLeast_refuting (by decide) m⟩

open SplitWindows.TwoBytes in
/-- **Theorem 13, short windows, an instance**. The paper has no example here: this item
instantiates the statements above. Over `{0, 11}` gap `0` of `01` is forced, the criterion holds and
`(01, 0)` is not certified; over `{0, 01, 1}` the gap is forced, the criterion fails and `(01, 0)`
is certified; over `{0}` the pair `(00, 0)` is not certified and over `{001, 1}` it is. Over three
symbols and `{a, bc}` gap `0` of `ab` is forced and the origin `0` is refuted although no word `b^j`
is accepted. The cycle family at `n = 2` and `n = 3` needs `5` and `7` bytes. -/
theorem theorem_13_short_windows_instances :
    (skipping.Forced [false, true] 0 ∧
      (skipping.Word [false] ∧ ∃ j, 1 ≤ j ∧ skipping.Word (List.replicate j true) ∧
        (∀ i, 1 ≤ i → i < j → ¬ skipping.Word (List.replicate i true)) ∧
        ∀ l, 1 ≤ l → l ≤ j → ¬ skipping.Word (false :: List.replicate l true))) ∧
      (joining.Forced [false, true] 0 ∧
        ¬ (joining.Word [false] ∧ ∃ j, 1 ≤ j ∧ joining.Word (List.replicate j true) ∧
          (∀ i, 1 ≤ i → i < j → ¬ joining.Word (List.replicate i true)) ∧
          ∀ l, 1 ≤ l → l ≤ j → ¬ joining.Word (false :: List.replicate l true))) ∧
      ¬ skipping.CertifiedWindow [false, true] 0 ∧ joining.CertifiedWindow [false, true] 0 ∧
      ¬ (trie [[false]]).CertifiedWindow [false, false] 0 ∧
      (trie [[false, false, true], [true]]).CertifiedWindow [false, false] 0 ∧
      ((trie [[Examples.Sym.a], [Examples.Sym.b, Examples.Sym.c]]).Forced
        [Examples.Sym.a, Examples.Sym.b] 0 ∧
        (∃ u v : List Examples.Sym,
          (trie [[Examples.Sym.a], [Examples.Sym.b, Examples.Sym.c]]).Complete
            (u ++ [Examples.Sym.a, Examples.Sym.b] ++ v) ∧
          ¬ (trie [[Examples.Sym.a], [Examples.Sym.b, Examples.Sym.c]]).Covers
            (u ++ [Examples.Sym.a, Examples.Sym.b] ++ v) (u.length + 0)
            (u.length + [Examples.Sym.a, Examples.Sym.b].length - 1)) ∧
        ∀ j, ¬ (trie [[Examples.Sym.a], [Examples.Sym.b, Examples.Sym.c]]).Word
          (List.replicate j Examples.Sym.b)) ∧
      IsLeast {l | ∃ u v : List Bool, ((cycle false true 0).Complete (u ++ [false, true] ++ v) ∧
        ¬ (cycle false true 0).Covers (u ++ [false, true] ++ v) (u.length + 0)
          (u.length + [false, true].length - 1)) ∧ (u ++ [false, true] ++ v).length = l} 5 ∧
      IsLeast {l | ∃ u v : List Bool, ((cycle false true 1).Complete (u ++ [false, true] ++ v) ∧
        ¬ (cycle false true 1).Covers (u ++ [false, true] ++ v) (u.length + 0)
          (u.length + [false, true].length - 1)) ∧ (u ++ [false, true] ++ v).length = l} 7 :=
  ⟨⟨skipping_refuted.1, skipping_refuted.2.1⟩, ⟨joining_certified.1, joining_certified.2.1⟩,
    skipping_refuted.2.2.2.1, joining_certified.2.2.2, single_refuted.2.2.1, triple_certified.1,
    ⟨three_symbols.1, ⟨[], [Examples.Sym.c], three_symbols.2.1⟩,
      three_symbols.2.2.1⟩, cycle_small.1,
    cycle_small.2⟩

open SplitWindows.Quadratic in
/-- **Theorem 13** (A given window), the token set of the quadratic family. For all `r` and `s` the
automaton over the four symbols `x`, `y`, `a`, `b` has the transitions `q₀ -x-> A`, `q₀ -y-> P_0`
and `A -y-> C_0`; every `P_i` keeps itself on `a` and has `P_i -b-> P_(i+1)`, where `P_s` stands for
`D`; every `C_j` with `j < r - 1` has `C_j -a-> C_(j+1)` and `C_j -b-> D`, and the last has
`C_(r-1) -a-> D` and `C_(r-1) -b-> C_0`; there are no other transitions, and exactly `A` and `D`
accept. -/
theorem theorem_13_quadratic_token_set (r s : ℕ) :
    (aut r s).init = St.root ∧
      (aut r s).step .root .x = some .A ∧ (aut r s).step .root .y = some (pst 0) ∧
      (aut r s).step .A .y = some (cst 0) ∧
      (∀ i, i < s →
        (aut r s).step (pst i) .a = some (pst i) ∧ (aut r s).step (pst i) .b = some (pst (i + 1))) ∧
      (pst s : St r s) = .D ∧
      (∀ j, j + 1 < r →
        (aut r s).step (cst j) .a = some (cst (j + 1)) ∧ (aut r s).step (cst j) .b = some .D) ∧
      (∀ j, j + 1 = r →
        (aut r s).step (cst j) .a = some .D ∧ (aut r s).step (cst j) .b = some (cst 0)) ∧
      (∀ c, (aut r s).step .root c ≠ none → c = .x ∨ c = .y) ∧
      (∀ c, (aut r s).step .A c ≠ none → c = .y) ∧
      (∀ c, (aut r s).step .D c = none) ∧
      (∀ i c, (aut r s).step (.P i) c ≠ none → c = .a ∨ c = .b) ∧
      (∀ j c, (aut r s).step (.C j) c ≠ none → c = .a ∨ c = .b) ∧
      (∀ i : Fin s, (pst i : St r s) = .P i) ∧ (∀ j : Fin r, (cst j : St r s) = .C j) ∧
      ∀ q, (aut r s).Accepting q ↔ q = .A ∨ q = .D :=
  ⟨rfl, rfl, rfl, rfl, fun _ hi ↦ ⟨step_pst_a hi, step_pst_b hi⟩, pst_of_le (Nat.le_refl s),
    fun _ hj ↦ ⟨step_cst_a (by omega), step_cst_b_of_lt hj⟩,
    fun j hj ↦ ⟨by rw [step_cst_a (by omega), cst_of_le (by omega)], step_cst_b_of_eq hj⟩,
    fun c h ↦ by cases c <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd rfl h,
    fun c h ↦ by cases c <;> first | rfl | exact absurd rfl h,
    step_D,
    fun _ c h ↦ by cases c <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd rfl h,
    fun _ c h ↦ by cases c <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd rfl h,
    fun i ↦ pst_of_lt i.2, fun j ↦ cst_of_lt j.2, fun _ ↦ accepting_iff⟩

open SplitWindows.Quadratic in
/-- **Theorem 13** (A given window), the structure of the quadratic family. The token set has one
token kind over four symbols and `r + s + 3` states, all live; the root does not accept and nothing
enters it, so it is not re-entrant. -/
theorem theorem_13_quadratic_structure (r s : ℕ) :
    Nat.card (St r s) = r + s + 3 ∧ (∀ q, (aut r s).Live q) ∧ ¬ (aut r s).Accepting .root ∧
      (∀ p c p', (aut r s).step p c = some p' → p' ≠ .root) ∧ ¬ (aut r s).ReEntrant :=
  ⟨card_st, live_all, not_accepting_root, fun _ _ _ h ↦ step_ne_root h, not_reEntrant⟩

open SplitWindows.Quadratic in
/-- **Theorem 13** (A given window), the input that refutes the origin. For `r ≥ 1` the input
`x y (a^(r-1) b)^s` is completely tokenizable and is scanned as `x` and `y (a^(r-1) b)^s`, so that
in it the token containing the last byte of the window `x y` does not begin at the origin `0`; the
window occurs, and the pair of it and the origin `0` is not a certified split window. -/
theorem theorem_13_quadratic_input {r s : ℕ} (hr : 1 ≤ r) :
    (aut r s).Complete ([] ++ [Letter.x, .y] ++ pump r s) ∧
      (aut r s).tok (.x :: .y :: pump r s) = [((), 1), ((), r * s + 1)] ∧
      ¬ (aut r s).Covers ([] ++ [Letter.x, .y] ++ pump r s) (([] : List Letter).length + 0)
        (([] : List Letter).length + [Letter.x, Letter.y].length - 1) ∧
      ([] ++ [Letter.x, .y] ++ pump r s).length = r * s + 2 ∧
      (aut r s).Occurs [Letter.x, .y] ∧ ¬ (aut r s).CertifiedWindow [Letter.x, .y] 0 :=
  ⟨complete_pump hr, tok_pump hr, not_covers_pump hr, by
    simp only [List.nil_append, List.length_append, List.length_cons,
      List.length_nil, length_pump hr,
      Nat.mul_comm s r]
    omega, occurs_xy hr, not_certifiedWindow hr⟩

open SplitWindows.Quadratic in
/-- **Theorem 13** (A given window), the lower bound of the quadratic family. For `r, s ≥ 1`, at
every occurrence of `x y` in a completely tokenizable input the token containing `y` begins at gap
`0` or at gap `1`, and when it does not begin at gap `0` the bytes after the occurrence begin with
`(a^(r-1) b)^s`: the input contains the word `x y (a^(r-1) b)^s`. -/
theorem theorem_13_quadratic_lower_bound {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) {u v : List Letter}
    (hx : (aut r s).Complete (u ++ [Letter.x, .y] ++ v)) :
    ((aut r s).Covers (u ++ [Letter.x, .y] ++ v) (u.length + 0) (u.length + 1) ∨
        (aut r s).Covers (u ++ [Letter.x, .y] ++ v) (u.length + 1) (u.length + 1)) ∧
      (¬ (aut r s).Covers (u ++ [Letter.x, .y] ++ v) (u.length + 0)
        (u.length + [Letter.x, Letter.y].length - 1) →
        ∃ v', v = pump r s ++ v') :=
  ⟨covers_zero_or_one hr hs hx, fun h ↦ (shape_of_not_covers hr hs hx h).2⟩

open SplitWindows.Quadratic in
/-- **Theorem 13** (A given window), the quadratic order. For all `r, s ≥ 1` a shortest completely
tokenizable input with an occurrence of the window `x y` at which the token containing the window's
last byte does not begin at the origin `0` has `r s + 2` bytes. -/
theorem theorem_13_quadratic {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    IsLeast {n | ∃ u v : List Letter, (aut r s).Complete (u ++ [Letter.x, .y] ++ v) ∧
      ¬ (aut r s).Covers (u ++ [Letter.x, .y] ++ v) (u.length + 0)
        (u.length + [Letter.x, Letter.y].length - 1) ∧
      (u ++ [Letter.x, .y] ++ v).length = n} (r * s + 2) :=
  isLeast_refuting hr hs

open SplitWindows.Quadratic in
/-- **Theorem 13** (A given window), the word of Lemma 7 in the quadratic family. The last `r s`
bytes of the shortest refuting input are the word `v_{P_0, C_0}`: `(a^(r-1) b)^s` is the only
nonempty word that leads `P_0` to an accepting state while the run from `C_0` accepts after none of
its nonempty prefixes, and it has `r s` bytes. -/
theorem theorem_13_quadratic_exit_word {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (v : List Letter) :
    ((v ≠ [] ∧ (∃ q, (aut r s).run (pst 0) v = some q ∧ (aut r s).Accepting q) ∧
        (∀ v', v' ≠ [] → v' <+: v →
          ¬ ∃ q, (aut r s).run (cst 0) v' = some q ∧ (aut r s).Accepting q)) ↔
      v = pump r s) ∧ (pump r s).length = r * s :=
  ⟨exit_iff hr hs, by rw [length_pump hr, Nat.mul_comm]⟩

open SplitWindows.Quadratic in
/-- **Theorem 13** (A given window), the number of states. For every number `n ≥ 5` of states,
`r = ⌊(n - 3) / 2⌋` and `s = ⌈(n - 3) / 2⌉` give an automaton of the family with `n` states, in
which a shortest input that refutes the origin has `⌊(n - 3)² / 4⌋ + 2` bytes; the word of Lemma 7
has `⌊(n - 3)² / 4⌋`. -/
theorem theorem_13_quadratic_states {n : ℕ} (hn : 5 ≤ n) :
    1 ≤ (n - 3) / 2 ∧ 1 ≤ (n - 3 + 1) / 2 ∧
      Nat.card (St ((n - 3) / 2) ((n - 3 + 1) / 2)) = n ∧
      IsLeast {l | ∃ u v : List Letter,
        (aut ((n - 3) / 2) ((n - 3 + 1) / 2)).Complete (u ++ [Letter.x, .y] ++ v) ∧
        ¬ (aut ((n - 3) / 2) ((n - 3 + 1) / 2)).Covers (u ++ [Letter.x, .y] ++ v) (u.length + 0)
          (u.length + [Letter.x, Letter.y].length - 1) ∧
        (u ++ [Letter.x, .y] ++ v).length = l} ((n - 3) ^ 2 / 4 + 2) ∧
      (pump ((n - 3) / 2) ((n - 3 + 1) / 2)).length = (n - 3) ^ 2 / 4 :=
  ⟨(choice_of_r_s hn).1, (choice_of_r_s hn).2.1, (isLeast_refuting_of_states hn).1,
    (isLeast_refuting_of_states hn).2, by
      rw [length_pump (choice_of_r_s hn).1, Nat.mul_comm, (choice_of_r_s hn).2.2.2]⟩

open SplitWindows.Quadratic in
/-- **Theorem 13** (A given window), the coding over three symbols. With `x`, `y`, `a`, `b` written
`2`, `1`, `00`, `010` and a trie of fresh states under every state, the token set has
`3 (r + s) + 3` states, all live, and a root that does not accept and that nothing enters. For
`r, s ≥ 1` the window `21` occurs in a completely tokenizable input only as the coding of an
occurrence of `x y`, and a shortest completely tokenizable input with an occurrence of `21` at which
the token containing the window's last byte does not begin at the origin `0` has `2 + (2 r + 1) s`
bytes. -/
theorem theorem_13_quadratic_three_symbols {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    enc3 .x = [2] ∧ enc3 .y = [1] ∧ enc3 .a = [0, 0] ∧ enc3 .b = [0, 1, 0] ∧
      Nat.card {t // (aut r s).Used (decOfEnc enc3) t} = 3 * (r + s) + 3 ∧
      (∀ t, (aut3 r s).Live t) ∧ ¬ (aut3 r s).Accepting (aut3 r s).init ∧
      (∀ t c t', (aut3 r s).step t c = some t' → t' ≠ (aut3 r s).init) ∧ ¬ (aut3 r s).ReEntrant ∧
      (∀ uc vc : List (Fin 3), (aut3 r s).Complete (uc ++ [2, 1] ++ vc) →
        ∃ u v : List Letter, uc = encode enc3 u ∧ vc = encode enc3 v ∧
          (aut r s).Complete (u ++ [Letter.x, .y] ++ v)) ∧
      IsLeast {n | ∃ uc vc : List (Fin 3), (aut3 r s).Complete (uc ++ [2, 1] ++ vc) ∧
        ¬ (aut3 r s).Covers (uc ++ [2, 1] ++ vc) (uc.length + 0)
          (uc.length + [(2 : Fin 3), 1].length - 1) ∧
        (uc ++ [2, 1] ++ vc).length = n} (2 + (2 * r + 1) * s) :=
  ⟨rfl, rfl, rfl, rfl, card_states_three, live_coded enc3_ne enc3_prefix,
    (root_coded _).1, (root_coded _).2.1,
    (root_coded _).2.2, fun _ _ hx ↦ occurrence_coded enc3_ne enc3_prefix aligned_three hx,
    isLeast_refuting_three hr hs⟩

open SplitWindows.Quadratic in
/-- **Theorem 13** (A given window), the coding over two symbols. With `x`, `y`, `a`, `b` written
`1`, `01`, `0000`, `00100` and a trie of fresh states under every state, the token set has
`6 (r + s) + 5` states, all live, and a root that does not accept and that nothing enters. For
`r, s ≥ 1` no `y` follows a `y` in a completely tokenizable input of the four-symbol token set, the
window `101` occurs in a completely tokenizable input only as the coding of an occurrence of `x y`,
and a shortest completely tokenizable input with an occurrence of `101` at which the token
containing the window's last byte does not begin at the origin `0` has `3 + (4 r + 1) s` bytes. -/
theorem theorem_13_quadratic_two_symbols {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    enc2 .x = [1] ∧ enc2 .y = [0, 1] ∧ enc2 .a = [0, 0, 0, 0] ∧ enc2 .b = [0, 0, 1, 0, 0] ∧
      Nat.card {t // (aut r s).Used (decOfEnc enc2) t} = 6 * (r + s) + 5 ∧
      (∀ t, (aut2 r s).Live t) ∧ ¬ (aut2 r s).Accepting (aut2 r s).init ∧
      (∀ t c t', (aut2 r s).step t c = some t' → t' ≠ (aut2 r s).init) ∧ ¬ (aut2 r s).ReEntrant ∧
      (∀ p q : List Letter, ¬ (aut r s).Complete (p ++ .y :: .y :: q)) ∧
      (∀ uc vc : List (Fin 2), (aut2 r s).Complete (uc ++ [1, 0, 1] ++ vc) →
        ∃ u v : List Letter, uc = encode enc2 u ∧ vc = encode enc2 v ∧
          (aut r s).Complete (u ++ [Letter.x, .y] ++ v)) ∧
      IsLeast {n | ∃ uc vc : List (Fin 2), (aut2 r s).Complete (uc ++ [1, 0, 1] ++ vc) ∧
        ¬ (aut2 r s).Covers (uc ++ [1, 0, 1] ++ vc) (uc.length + 0)
          (uc.length + [(1 : Fin 2), 0, 1].length - 1) ∧
        (uc ++ [1, 0, 1] ++ vc).length = n} (3 + (4 * r + 1) * s) :=
  ⟨rfl, rfl, rfl, rfl, card_states_two, live_coded enc2_ne enc2_prefix,
    (root_coded _).1, (root_coded _).2.1,
    (root_coded _).2.2, fun _ _ ↦ no_yy hr hs,
    fun _ _ hx ↦
      occurrence_coded enc2_ne enc2_prefix (aligned_two hr hs) hx, isLeast_refuting_two hr hs⟩

open SplitWindows.Quadratic in
/-- **Theorem 13** (A given window), the shortest refuting inputs of the codings. For `r, s ≥ 1`, in
both codings the coding of `x y (a^(r-1) b)^s` is completely tokenizable and refutes the origin `0`
of the coded window, and every completely tokenizable input that refutes it at an occurrence is,
around that occurrence, the coding of an input of the four-symbol token set that refutes the origin
`0` of `x y` there and so holds `(a^(r-1) b)^s` after it. -/
theorem theorem_13_quadratic_codings {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    ((aut3 r s).Complete ([] ++ [2, 1] ++ encode enc3 (pump r s)) ∧
        ¬ (aut3 r s).Covers ([] ++ [2, 1] ++ encode enc3 (pump r s)) 0 1 ∧
        ∀ uc vc : List (Fin 3), (aut3 r s).Complete (uc ++ [2, 1] ++ vc) →
          ¬ (aut3 r s).Covers (uc ++ [2, 1] ++ vc) (uc.length + 0)
            (uc.length + [(2 : Fin 3), 1].length - 1) →
          ∃ u v' : List Letter, uc = encode enc3 u ∧ vc = encode enc3 (pump r s) ++ encode enc3 v' ∧
            (aut r s).Complete (u ++ [Letter.x, .y] ++ (pump r s ++ v')) ∧
            ¬ (aut r s).Covers (u ++ [Letter.x, .y] ++ (pump r s ++ v')) (u.length + 0)
              (u.length + [Letter.x, Letter.y].length - 1)) ∧
      ((aut2 r s).Complete ([] ++ [1, 0, 1] ++ encode enc2 (pump r s)) ∧
        ¬ (aut2 r s).Covers ([] ++ [1, 0, 1] ++ encode enc2 (pump r s)) 0 2 ∧
        ∀ uc vc : List (Fin 2), (aut2 r s).Complete (uc ++ [1, 0, 1] ++ vc) →
          ¬ (aut2 r s).Covers (uc ++ [1, 0, 1] ++ vc) (uc.length + 0)
            (uc.length + [(1 : Fin 2), 0, 1].length - 1) →
          ∃ u v' : List Letter, uc = encode enc2 u ∧ vc = encode enc2 (pump r s) ++ encode enc2 v' ∧
            (aut r s).Complete (u ++ [Letter.x, .y] ++ (pump r s ++ v')) ∧
            ¬ (aut r s).Covers (u ++ [Letter.x, .y] ++ (pump r s ++ v')) (u.length + 0)
              (u.length + [Letter.x, Letter.y].length - 1)) :=
  ⟨⟨(refuting_coded_pump enc3_ne enc3_prefix hr).1, (refuting_coded_pump enc3_ne enc3_prefix hr).2,
      fun _ _ hx hno ↦ shape_of_not_covers_coded enc3_ne enc3_prefix hr hs aligned_three hx hno⟩,
    ⟨(refuting_coded_pump enc2_ne enc2_prefix hr).1, (refuting_coded_pump enc2_ne enc2_prefix hr).2,
      fun _ _ hx hno ↦
        shape_of_not_covers_coded enc2_ne enc2_prefix hr hs (aligned_two hr hs) hx hno⟩⟩

open SplitWindows.Quadratic in
/-- **Theorem 13, the quadratic family, an instance**. The paper has no example here: this item
instantiates the statements above. At `r = s = 1` the token set has five states and the least
lengths are `3`, `5` over three symbols and `8` over two; at `r = 2` and `s = 3` it has eight states
and they are `8`, `17` and `30`. By evaluation, `x y b` is scanned as `x` and `y b` at `r = s = 1`,
and at `r = 2`, `s = 3` the input `x y (a b)^3` is scanned as `x` and `y (a b)^3` while `x y b` is
one token. -/
theorem theorem_13_quadratic_instances :
    (Nat.card (St 1 1) = 5 ∧
      IsLeast {l | ∃ u v : List Letter, (aut 1 1).Complete (u ++ [Letter.x, .y] ++ v) ∧
        ¬ (aut 1 1).Covers (u ++ [Letter.x, .y] ++ v) (u.length + 0)
          (u.length + [Letter.x, Letter.y].length - 1) ∧
        (u ++ [Letter.x, .y] ++ v).length = l} 3) ∧
      (Nat.card (St 2 3) = 8 ∧
        IsLeast {l | ∃ u v : List Letter, (aut 2 3).Complete (u ++ [Letter.x, .y] ++ v) ∧
          ¬ (aut 2 3).Covers (u ++ [Letter.x, .y] ++ v) (u.length + 0)
            (u.length + [Letter.x, Letter.y].length - 1) ∧
          (u ++ [Letter.x, .y] ++ v).length = l} 8) ∧
      ((aut 1 1).tok [.x, .y, .b] = [((), 1), ((), 2)] ∧
        (aut 2 3).tok [.x, .y, .a, .b, .a, .b, .a, .b] = [((), 1), ((), 7)] ∧
        (aut 2 3).tok [.x, .y, .b] = [((), 3)]) ∧
      IsLeast {n | ∃ uc vc : List (Fin 3), (aut3 1 1).Complete (uc ++ [2, 1] ++ vc) ∧
        ¬ (aut3 1 1).Covers (uc ++ [2, 1] ++ vc) (uc.length + 0)
          (uc.length + [(2 : Fin 3), 1].length - 1) ∧
        (uc ++ [2, 1] ++ vc).length = n} 5 ∧
      IsLeast {n | ∃ uc vc : List (Fin 2), (aut2 1 1).Complete (uc ++ [1, 0, 1] ++ vc) ∧
        ¬ (aut2 1 1).Covers (uc ++ [1, 0, 1] ++ vc) (uc.length + 0)
          (uc.length + [(1 : Fin 2), 0, 1].length - 1) ∧
        (uc ++ [1, 0, 1] ++ vc).length = n} 8 ∧
      IsLeast {n | ∃ uc vc : List (Fin 3), (aut3 2 3).Complete (uc ++ [2, 1] ++ vc) ∧
        ¬ (aut3 2 3).Covers (uc ++ [2, 1] ++ vc) (uc.length + 0)
          (uc.length + [(2 : Fin 3), 1].length - 1) ∧
        (uc ++ [2, 1] ++ vc).length = n} 17 ∧
      IsLeast {n | ∃ uc vc : List (Fin 2), (aut2 2 3).Complete (uc ++ [1, 0, 1] ++ vc) ∧
        ¬ (aut2 2 3).Covers (uc ++ [1, 0, 1] ++ vc) (uc.length + 0)
          (uc.length + [(1 : Fin 2), 0, 1].length - 1) ∧
        (uc ++ [1, 0, 1] ++ vc).length = n} 30 :=
  ⟨isLeast_refuting_one_one, isLeast_refuting_two_three, by decide, instances_coded_least⟩

/-! ## Section 11: existence, Proposition 3 and Theorems 14 and 15 -/

/-- **Proposition 3** (Existence), the characterization of the membership proof. A pair `(W, o)` is
a witnessed certified split window exactly when `u W v` is completely tokenizable for some `u ∈ 𝒰`
and `v ∈ 𝒱`, and in every completely tokenizable `u W v` with `u ∈ 𝒰` and `v ∈ 𝒱` the token
containing the last byte of the occurrence at offset `|u|` begins at gap `o`, an offset of `W`. -/
theorem proposition_3_characterization (C : A.ShortContexts) (W : List α) (o : ℕ) :
    A.Witnessed W o ↔
      o < W.length ∧ (∃ u ∈ C.U, ∃ v ∈ C.V, A.Complete (u ++ W ++ v)) ∧
        ∀ u ∈ C.U, ∀ v ∈ C.V, A.Complete (u ++ W ++ v) →
          A.Covers (u ++ W ++ v) (u.length + o) (u.length + W.length - 1) :=
  C.witnessed_iff

open SplitWindows.Existence in
/-- **Proposition 3** (Existence), the symbols and the code of the hardness construction. The
symbols are the letters and one marker for every state, numbered from `1` with the letters first:
letter `a` is number `a + 1` and the marker of state `p` is number `k + p + 1`, the numbers are
exactly `1, …, k + n`, and symbol number `i` is written as the codeword `1^i 0`. -/
theorem proposition_3_code {n k : ℕ} :
    (∀ a : Fin k, enc (number (n := n)) (.letter a) = List.replicate (a + 1) true ++ [false]) ∧
      (∀ p : Fin n, enc (number (k := k)) (.marker p) =
        List.replicate (k + p + 1) true ++ [false]) ∧
      ∀ i, (∃ c, number (n := n) (k := k) c = i) ↔ 1 ≤ i ∧ i ≤ k + n :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl, number_range⟩

open SplitWindows.Existence in
/-- **Proposition 3** (Existence), the token automaton of the hardness construction over the
symbols. Its states are the root, which is `none`, and the states of `P`. From the root the marker
`m_p` leads to `p` and no letter is read. From a state `p` a letter `a` leads to `γ(p, a)` when that
is defined, a marker `m_r` with `r ≠ p` leads back to `p`, and the marker `m_p` is not read. Every
state of `P` accepts and the root does not. The token automaton over `0` and `1` is this automaton
with every symbol written as its codeword, a trie of states that do not accept under every state. -/
theorem proposition_3_symbol_automaton {n k : ℕ} (B : PartialAutomaton (Fin n) (Fin k)) :
    (symAut B).init = none ∧
      (∀ p, (symAut B).step none (.marker p) = some (some p)) ∧
      (∀ a, (symAut B).step none (.letter a) = none) ∧
      (∀ p a, (symAut B).step (some p) (.letter a) = (B.step p a).map some) ∧
      (∀ p r, r ≠ p → (symAut B).step (some p) (.marker r) = some (some p)) ∧
      (∀ p, (symAut B).step (some p) (.marker p) = none) ∧
      (∀ s, (symAut B).Accepting s ↔ ∃ p, s = some p) ∧
      tokAut B number = (symAut B).codedTrie (decOfEnc (enc number)) :=
  ⟨rfl, symAut_step_root_marker B, symAut_step_root_letter B, symAut_step_letter B,
    fun _ _ h ↦ symAut_step_marker B h, symAut_step_marker_self B, fun _ ↦ symAut_accepting B, rfl⟩

open SplitWindows.Existence in
/-- **Proposition 3** (Existence), the token set of the hardness construction. The token automaton
over `0` and `1` has one token kind. Its root does not accept, no transition enters the root, and
the root is not re-entrant. The accepting states are the states of `P`. Under every state the chain
of states that read the bytes `1` of a codeword ends at the highest symbol that the state reads.
Every state is live, as soon as the partial automaton has a state. -/
theorem proposition_3_token_set {n k : ℕ} (B : PartialAutomaton (Fin n) (Fin k)) :
    ¬ (tokAut B number).Accepting (tokAut B number).init ∧
      (∀ s c, (tokAut B number).step s c ≠ some (tokAut B number).init) ∧
      ¬ (tokAut B number).ReEntrant ∧
      (∀ s, (tokAut B number).Accepting s ↔ ∃ p, s.1 = (some p, [])) ∧
      (∀ q z, (symAut B).Inner (decOfEnc (enc number)) q z ↔
        ∃ j, 1 ≤ j ∧ z = List.replicate j true ∧
          ∃ g q', (symAut B).step q g = some q' ∧ j ≤ number g) ∧
      (0 < n → ∀ s, (tokAut B number).Live s) :=
  ⟨tokAut_not_accepting_init B, tokAut_step_ne_init B, tokAut_not_reEntrant B number_injective,
    fun _ ↦ tokAut_accepting B, fun _ _ ↦ inner_iff B number_injective,
    fun hn ↦ @tokAut_live _ _ B _ ⟨⟨0, hn⟩⟩ number_injective⟩

open SplitWindows.Existence in
/-- **Proposition 3** (Existence), the state count of the hardness construction. With at least two
states, the token automaton has `(n + 1) (k + n) + n` states: the root, the `n` states, a chain of
`k + n` states under the root and under every state but the last, and a chain of `k + n - 1` states
under the last. The paper states no count. -/
theorem proposition_3_state_count {n k : ℕ} (hn : 2 ≤ n) (B : PartialAutomaton (Fin n) (Fin k)) :
    Nat.card {s // (symAut B).Used
      (decOfEnc (enc (number (n := n) (k := k)))) s} = (n + 1) * (k + n) + n :=
  card_states_number hn B

open SplitWindows.Existence in
/-- **Proposition 3** (Existence), the scans of the hardness construction. Every completely
tokenizable input is the coding of a word of symbols. An input `c(m_p y)` is completely tokenizable
exactly when `γ(p, π(y))` is defined. In an input `c(m_p y₁ s y₂)` in which the letters up to the
symbol `s` are defined at `p`, a token begins at `s` exactly when `s` is the marker of the state
reached by the letters before it. -/
theorem proposition_3_scans {n k : ℕ} (B : PartialAutomaton (Fin n) (Fin k)) :
    (∀ x, (tokAut B number).Complete x →
      ∃ y : List (Existence.Sym (Fin n) (Fin k)), x = encode (enc number) y) ∧
      (∀ p y, (tokAut B number).Complete (encode (enc number) (.marker p :: y)) ↔
        ∃ q, B.run p (letters y) = some q) ∧
      ∀ p y₁ s y₂, (∃ q, B.run p (letters (y₁ ++ [s])) = some q) →
        ((tokAut B number).Boundary (encode (enc number) (.marker p :: (y₁ ++ s :: y₂)))
            (encode (enc number) (.marker p :: y₁)).length ↔
          ∃ r, s = .marker r ∧ B.run p (letters y₁) = some r) :=
  ⟨fun _ hx ↦ let ⟨y, hy, _⟩ := (tokAut_complete_iff B number_injective).1 hx; ⟨y, hy⟩,
    tokAut_complete_marker_cons B number_injective, tokAut_boundary_marker_iff B number_injective⟩

open SplitWindows.Existence in
/-- **Proposition 3** (Existence), the forward direction of the hardness construction. Let `w` have
rank one, with `r` the state it leads to: `γ(p, w)` is defined for some `p` and is `r` wherever it
is defined. Then `W = 0 c(w m_r)` with its origin at the first byte of `c(m_r)` is a witnessed
certified split window. -/
theorem proposition_3_forward {n k : ℕ} (B : PartialAutomaton (Fin n) (Fin k)) {w : List (Fin k)}
    {r : Fin n} (hdef : ∃ p, B.run p w = some r) (hone : ∀ p q, B.run p w = some q → q = r) :
    (tokAut B number).Witnessed (false :: encode (enc number) (w.map .letter ++ [.marker r]))
      ((encode (enc (number (n := n))) (w.map .letter)).length + 1) :=
  witnessed_of_rankOneTo B number_injective ⟨hdef, hone⟩

open SplitWindows.Existence in
/-- **Proposition 3** (Existence), the converse of the hardness construction. If the token set has a
witnessed certified split window, then the partial automaton has a word of rank one. -/
theorem proposition_3_converse {n k : ℕ} (B : PartialAutomaton (Fin n) (Fin k)) {W : List Bool}
    {o : ℕ} (h : (tokAut B number).Witnessed W o) :
    ∃ w r, (∃ p, B.run p w = some r) ∧ ∀ p q, B.run p w = some q → q = r :=
  exists_rankOne_of_witnessed B number_injective h

open SplitWindows.Existence in
/-- **Proposition 3** (Existence), correctness of the hardness construction. The token set built
from a partial automaton has a witnessed certified split window exactly when the partial automaton
has a word of rank one, a word `w` such that `γ(p, w)` is defined for some state `p` and is the same
state wherever it is defined. -/
theorem proposition_3_reduction {n k : ℕ} (B : PartialAutomaton (Fin n) (Fin k)) :
    (∃ W o, (tokAut B number).Witnessed W o) ↔
      ∃ w r, (∃ p, B.run p w = some r) ∧ ∀ p q, B.run p w = some q → q = r :=
  existence_iff B

/-- **Theorem 14** (Shortest windows of the definition). Let a token automaton have `n` states. If
its token set has a certified split window, in the sense of Definition 1, then it has one of at most
`(n + 1) 7^n + 4^n + 1` bytes, and if it has a witnessed one, in the sense of Definition 2, then it
has a witnessed one within the same bound. -/
theorem theorem_14 [Finite σ] :
    ((∃ W o, A.CertifiedWindow W o) →
      ∃ W o, A.CertifiedWindow W o ∧
        W.length ≤ (Nat.card σ + 1) * 7 ^ Nat.card σ + 4 ^ Nat.card σ + 1) ∧
    ((∃ W o, A.Witnessed W o) →
      ∃ W o, A.Witnessed W o ∧ W.length ≤ (Nat.card σ + 1) * 7 ^ Nat.card σ + 4 ^ Nat.card σ + 1) :=
  ⟨exists_short_certifiedWindow, exists_short_witnessed⟩

/-- **Theorem 14** (Shortest windows of the definition), as a statement about a shortest window. A
certified split window that no certified split window is shorter than has at most
`(n + 1) 7^n + 4^n + 1` bytes, and so has a witnessed one that no witnessed one is shorter than. -/
theorem theorem_14_shortest [Finite σ] {W : List α} {o : ℕ} :
    (A.CertifiedWindow W o → (∀ W' o', A.CertifiedWindow W' o' → W.length ≤ W'.length) →
      W.length ≤ (Nat.card σ + 1) * 7 ^ Nat.card σ + 4 ^ Nat.card σ + 1) ∧
    (A.Witnessed W o → (∀ W' o', A.Witnessed W' o' → W.length ≤ W'.length) →
      W.length ≤ (Nat.card σ + 1) * 7 ^ Nat.card σ + 4 ^ Nat.card σ + 1) := by
  constructor
  · intro hW hmin
    obtain ⟨W', o', hW', hlen⟩ := exists_short_certifiedWindow ⟨W, o, hW⟩
    exact (hmin W' o' hW').trans hlen
  · intro hW hmin
    obtain ⟨W', o', hW', hlen⟩ := exists_short_witnessed ⟨W, o, hW⟩
    exact (hmin W' o' hW').trans hlen

/-- **Theorem 14** (Shortest windows of the definition), the opening remark of the proof. Removing
the states that are not live changes no scan, and when `q₀` is not live only the empty input is
completely tokenizable and every window of one byte is certified. So the bound holds with `n` read
as the number of live states. -/
theorem theorem_14_live :
    (∀ (h₀ : A.Live A.init) (w : List α), (A.liveAut h₀).tok w = A.tok w) ∧
    (¬ A.Live A.init → (∀ x, A.Complete x → x = []) ∧ ∀ a, A.CertifiedWindow [a] 0) ∧
    (Finite {q // A.Live q} →
      ((∃ W o, A.CertifiedWindow W o) → ∃ W o, A.CertifiedWindow W o ∧ W.length ≤
        (Nat.card {q // A.Live q} + 1) * 7 ^ Nat.card {q // A.Live q} +
          4 ^ Nat.card {q // A.Live q} + 1) ∧
      ((∃ W o, A.Witnessed W o) → ∃ W o, A.Witnessed W o ∧ W.length ≤
        (Nat.card {q // A.Live q} + 1) * 7 ^ Nat.card {q // A.Live q} +
          4 ^ Nat.card {q // A.Live q} + 1)) :=
  ⟨fun _ w ↦ liveAut_tok w,
    fun h₀ ↦ ⟨fun _ hx ↦ eq_nil_of_complete_of_not_live h₀ hx, certifiedWindow_of_not_live h₀⟩,
    fun _ ↦ ⟨exists_short_certifiedWindow_live, exists_short_witnessed_live⟩⟩

open Classical in
/-- **Theorem 14** (Shortest windows of the definition), the maps of a gap are determined by those
of the next. Let `Φ` be one of the four maps at the gap after a byte `a` and `y` the answer of a
token that begins at that gap, `O` for `F`, `R` for `G` and for `A`, and `D` for `B`. With
`r = δ(q, a)`, the map of the gap before `a` takes `(q, x)` to `x` when `r = ⊥`, to `Φ(r, x)` when
`r` is a state that does not accept, and to `Φ(r, y)` when `r` accepts. At the end of the window the
maps are `F(q, x) = H(q) ∨ x`, `G(q, x) = G(q) ∨ x` and `A(q, x) = x` and the answers are false, at
the origin `B` is `F` and the answer `D` is `A(q₀, false)`, and at every other gap the answer is the
value of the map at `(q₀, false)`. -/
theorem theorem_14_recursion (b : Option σ) (a : α) (S P : List α) :
    (∀ (Φ : σ → Bool → Bool) (y : Bool) (q : σ) (x : Bool), A.stepMap a Φ y q x =
      match A.step q a with
      | none => x
      | some r => Φ r (if (A.accept r).isSome then y else x)) ∧
    ((A.occT (a :: S)).1 = A.stepMap a (A.occT S).1 (A.occT S).2 ∧
      (A.grdT b (a :: S)).1 = A.stepMap a (A.grdT b S).1 (A.grdT b S).2 ∧
      A.amap b (a :: S) = A.stepMap a (A.amap b S) (A.grdT b S).2 ∧
      (A.refT (a :: P) S).1 = A.stepMap a (A.refT P S).1 (A.refT P S).2) ∧
    ((∀ q x, (A.occT []).1 q x = (decide (A.Completes q) || x)) ∧
      (∀ q x, (A.grdT b []).1 q x = (decide (A.GuardedCompletes b q) || x)) ∧
      (∀ q x, A.amap b [] q x = x) ∧ (A.occT []).2 = false ∧ (A.grdT b []).2 = false) ∧
    ((A.refT [] S).1 = (A.occT S).1 ∧ (A.refT [] S).2 = A.amap (A.run A.init S) S A.init false) ∧
    ((A.occT (a :: S)).2 = (A.occT (a :: S)).1 A.init false ∧
      (A.grdT b (a :: S)).2 = (A.grdT b (a :: S)).1 A.init false ∧
      (A.refT (a :: P) S).2 = (A.refT (a :: P) S).1 A.init false) :=
  ⟨fun _ _ _ _ ↦
    rfl, ⟨rfl, rfl, rfl, rfl⟩, ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, rfl, rfl⟩, ⟨rfl, rfl⟩,
    ⟨rfl, rfl, rfl⟩⟩

open Classical in
/-- **Theorem 14** (Shortest windows of the definition), the maps in closed form. Let `p = δ(q, S)`
for the rest `S` of the window after a gap, and let `e` be the last gap after it at which the run
from `q` accepts. Then `F(q, x) = H(p) ∨ O'`, `G(q, x) = G(p) ∨ R'` and `A(q, x) = R'`, where `O'`
and `R'` are the answers at `e` when it exists and `x` when it does not, and `H` and `G` are false
of `⊥`. For a gap up to the origin, with `P` the bytes from it to the origin and `S` the window from
the origin on, `B(q, x) = H(p) ∨ D'` for `p = δ(q, P S)`, where `D'` is the answer to refutation at
`e` when `e` is at most the origin, the answer to occurrence when it is after it, and `x` when there
is no such gap. -/
theorem theorem_14_closed_forms (b : Option σ) (S P : List α) (q : σ) (x : Bool) :
    (A.occT S).1 q x = (((A.run q S).elim false fun p ↦ decide (A.Completes p)) ||
      (A.lastAcc q S).elim x fun m ↦ (A.occT (S.drop m)).2) ∧
    (A.grdT b S).1 q x = (((A.run q S).elim false fun p ↦ decide (A.GuardedCompletes b p)) ||
      (A.lastAcc q S).elim x fun m ↦ (A.grdT b (S.drop m)).2) ∧
    A.amap b S q x = ((A.lastAcc q S).elim x fun m ↦ (A.grdT b (S.drop m)).2) ∧
    (A.refT P S).1 q x = (((A.run q (P ++ S)).elim false fun p ↦ decide (A.Completes p)) ||
      (A.lastAcc q (P ++ S)).elim x fun m ↦
        if m ≤ P.length then (A.refT (P.drop m) S).2 else (A.occT ((P ++ S).drop m)).2) :=
  ⟨tower_baseOf_apply _ S q x, tower_baseOf_apply _ S q x, amap_apply b S q x, refT_apply P S q x⟩

/-- **Theorem 14** (Shortest windows of the definition), the last accepting gap.
`A.lastAcc q S = some m` exactly when `m` is a gap of `S` after its start at which the run from `q`
accepts and after which it accepts at no gap. -/
theorem theorem_14_last_gap (q : σ) (S : List α) (m : ℕ) :
    A.lastAcc q S = some m ↔
      0 < m ∧ m ≤ S.length ∧ (∃ qa, A.run q (S.take m) = some qa ∧ A.Accepting qa) ∧
        ∀ m', m < m' → m' ≤ S.length → ¬ ∃ qa, A.run q (S.take m') = some qa ∧ A.Accepting qa :=
  ⟨lastAcc_some, fun ⟨h0, hle, hacc, hmax⟩ ↦ lastAcc_eq_some h0 hle hacc hmax⟩

/-- **Theorem 14** (Shortest windows of the definition), the answers and the inputs they stand for.
For a non-empty rest `T` of the window, `O` holds exactly when some input that begins with `T` is
completely tokenizable, and `R` exactly when one is whose bytes after `T` are a word `v` such that
`δ(b, v')` accepts for no non-empty prefix `v'` of `v`. For `S` the window from the origin on and
`P` the bytes from a gap to the origin, `D` holds exactly when some completely tokenizable input
begins with `P S` and the token that contains the last byte of `S` in it does not begin at the
origin. -/
theorem theorem_14_answers (b : Option σ) {T S : List α} (hT : T ≠ []) (hS : S ≠ []) (P : List α) :
    ((A.occT T).2 = true ↔ ∃ v, A.Complete (T ++ v)) ∧
    ((A.grdT b T).2 = true ↔ ∃ v, (∀ v', v' ≠ [] → v' <+: v →
      ¬ ∃ q, (b.bind fun s ↦ A.run s v') = some q ∧ A.Accepting q) ∧ A.Complete (T ++ v)) ∧
    ((A.refT P S).2 = true ↔
      ∃ v, A.Complete (P ++ S ++ v) ∧
        ¬ A.Covers (P ++ S ++ v) P.length (P.length + S.length - 1)) :=
  ⟨occT_snd_iff hT, grdT_snd_iff b hT, (refT_sem hS P).1⟩

/-- **Theorem 14** (Shortest windows of the definition), the semantic characterization. A non-empty
window `W` occurs in a completely tokenizable input exactly when `O₀` holds or `F₀(q, false)` does
for a state `q` that a non-empty word leads to from `q₀`. A pair `(W, o)` is a certified split
window exactly when `o` is an offset of `W` and neither `R₀` holds nor `B₀(q, false)` for such a
state `q`. -/
theorem theorem_14_semantic {W : List α} {o : ℕ} :
    (W ≠ [] → (A.Occurs W ↔
      (A.occT W).2 = true ∨
        ∃ q u, (u ≠ [] ∧ A.run A.init u = some q) ∧ (A.occT W).1 q false = true)) ∧
    (A.CertifiedWindow W o ↔ o < W.length ∧
      ¬ ((A.refT (W.take o) (W.drop o)).2 = true ∨
        ∃ q u, (u ≠ [] ∧ A.run A.init u = some q) ∧
          (A.refT (W.take o) (W.drop o)).1 q false = true)) :=
  ⟨occurs_iff_occVerdict, certifiedWindow_iff_not_refVerdict⟩

/-- **Theorem 14** (Shortest windows of the definition), the pumping lemma between the origin and
the end. Let `b = δ(q₀, w_o ⋯ w_{k-1})`. If two gaps `c < c'` of `W`, both strictly between the
origin `o` and the end, have the same label, that is, the same maps `F`, `G` and `A` and the same
state of the run from the origin, then `W` without the bytes `w_c ⋯ w_{c'-1}` occurs exactly when
`W` does and is certified at `o` exactly when `W` is. -/
theorem theorem_14_pumping_right {W : List α} {o c c' : ℕ} (hoc : o < c) (hcc : c < c')
    (hck : c' < W.length) (hF : (A.occT (W.drop c)).1 = (A.occT (W.drop c')).1)
    (hG : (A.grdT (A.run A.init (W.drop o)) (W.drop c)).1 =
      (A.grdT (A.run A.init (W.drop o)) (W.drop c')).1)
    (hA : A.amap (A.run A.init (W.drop o)) (W.drop c) =
      A.amap (A.run A.init (W.drop o)) (W.drop c'))
    (hrun : A.run A.init ((W.take c).drop o) = A.run A.init ((W.take c').drop o)) :
    (A.Occurs W ↔ A.Occurs (W.take c ++ W.drop c')) ∧
      (A.CertifiedWindow W o ↔ A.CertifiedWindow (W.take c ++ W.drop c') o) ∧
      (A.Witnessed W o ↔ A.Witnessed (W.take c ++ W.drop c') o) := by
  have h : A.rightLabel W o c = A.rightLabel W o c' :=
    Prod.ext (funext fun q ↦ by simp only [rightLabel, hF, hG, hA]) hrun
  obtain ⟨h1, h2⟩ := pump_right hoc hcc hck h
  exact ⟨h1, h2, and_congr h2 h1⟩

/-- **Theorem 14** (Shortest windows of the definition), the pumping lemma to the left of the
origin. If two gaps `c < c'` of `W`, both strictly to the left of the origin `o`, have the same
label, that is, the same maps `F` and `B`, then `W` without the bytes `w_c ⋯ w_{c'-1}`, with its
origin at the byte where `W` has it, occurs exactly when `W` does and is certified exactly when `W`
is. -/
theorem theorem_14_pumping_left {W : List α} {o c c' : ℕ} (hcc : c < c') (hco : c' < o)
    (ho : o < W.length) (hF : (A.occT (W.drop c)).1 = (A.occT (W.drop c')).1)
    (hB : (A.refT ((W.take o).drop c) (W.drop o)).1 = (A.refT ((W.take o).drop c') (W.drop o)).1) :
    (A.Occurs W ↔ A.Occurs (W.take c ++ W.drop c')) ∧
      (A.CertifiedWindow W o ↔ A.CertifiedWindow (W.take c ++ W.drop c') (o - (c' - c))) ∧
      (A.Witnessed W o ↔ A.Witnessed (W.take c ++ W.drop c') (o - (c' - c))) := by
  have h : A.leftLabel W o c = A.leftLabel W o c' := funext fun q ↦ by simp only [leftLabel, hF, hB]
  obtain ⟨h1, h2⟩ := pump_left hcc hco ho h
  exact ⟨h1, h2, and_congr h2 h1⟩

/-- **Theorem 14** (Shortest windows of the definition), the count of the labels. `G(p)` implies
`H(p)`, `R` implies `O` and `D` implies `O`. Between the origin and the end a state has one of the
seven triples `(ι, ι, ι)`, `(1, ι, ι)`, `(1, 1, ι)`, `(0, 0, 0)`, `(1, 0, 0)`, `(1, 1, 0)` and
`(1, 1, 1)` of maps `F`, `G` and `A`, and to the left of the origin one of the four pairs `(ι, ι)`,
`(0, 0)`, `(1, 0)` and `(1, 1)` of maps `F` and `B`. So over `n` states more than `(n + 1) 7^n` gaps
between the origin and the end hold two of the same label, and so do more than `4^n` gaps to the
left of the origin. -/
theorem theorem_14_count (b : Option σ) {S : List α} (hS : S ≠ []) (P T : List α) (q : σ) :
    (A.GuardedCompletes b q → A.Completes q) ∧
    ((A.grdT b T).2 = true → (A.occT T).2 = true) ∧
    ((A.refT P S).2 = true → (A.occT (P ++ S)).2 = true) ∧
    ((A.occT T).1 q, (A.grdT b T).1 q, A.amap b T q) ∈
      ({(id, id, id), (fun _ ↦ true, id, id), (fun _ ↦ true, fun _ ↦ true, id),
        (fun _ ↦ false, fun _ ↦ false, fun _ ↦ false), (fun _ ↦ true, fun _ ↦ false, fun _ ↦ false),
        (fun _ ↦ true, fun _ ↦ true, fun _ ↦ false), (fun _ ↦ true, fun _ ↦ true, fun _ ↦ true)} :
        Finset ((Bool → Bool) × (Bool → Bool) × (Bool → Bool))) ∧
    ((A.occT (P ++ S)).1 q, (A.refT P S).1 q) ∈
      ({(id, id), (fun _ ↦ false, fun _ ↦ false), (fun _ ↦ true, fun _ ↦ false),
        (fun _ ↦ true, fun _ ↦ true)} : Finset ((Bool → Bool) × (Bool → Bool))) ∧
    (Finite σ → ∀ (W : List α) (o : ℕ),
      ((Nat.card σ + 1) * 7 ^ Nat.card σ < W.length - o - 1 →
        ∃ c c', o < c ∧ c < c' ∧ c' < W.length ∧ A.rightLabel W o c = A.rightLabel W o c') ∧
      (o < W.length → 4 ^ Nat.card σ < o →
        ∃ c c', c < c' ∧ c' < o ∧ A.leftLabel W o c = A.leftLabel W o c')) :=
  ⟨GuardedCompletes.completes, occT_snd_of_grdT_snd,
    occT_snd_of_refT_snd hS, triple_mem_seven b T q,
    pair_mem_four hS P q, fun _ _ _ ↦ ⟨exists_rightLabel_eq, exists_leftLabel_eq⟩⟩

/-- **Theorem 15** (Windows that need no witness), the characterization of the membership proof. A
pair `(W, o)` is a certified split window exactly when in every completely tokenizable `u W v` with
`u ∈ 𝒰` and `v ∈ 𝒱`, for the lists of Lemma 7, the token containing the last byte of the occurrence
at offset `|u|` begins at gap `o`, an offset of `W`. -/
theorem theorem_15_characterization (C : A.ShortContexts) (W : List α) (o : ℕ) :
    A.CertifiedWindow W o ↔
      o < W.length ∧ ∀ u ∈ C.U, ∀ v ∈ C.V, A.Complete (u ++ W ++ v) →
        A.Covers (u ++ W ++ v) (u.length + o) (u.length + W.length - 1) :=
  C.certifiedWindow_iff

open SplitWindows.Plain in
/-- **Theorem 15** (Windows that need no witness), the token automaton of Appendix A over the six
symbols. The root reads `H` to `h_0`, `t` to `c_1`, and `j`, `a`, `b` to `T`, and does not read `E`.
A state `h_i` with `i < m` reads `t` to `h_(i+1)`, the last reads `j` to `g`, and `g` keeps itself
on `a` and `b`; every other symbol but `H` leads these states to `Z`, except that `g` does not read
`E`. A state `c_i` reads `j` to `s_i` and, when it is not the last, `t` to `c_(i+1)`, and nothing
else. The states of `Q` read `a` and `b` as in `B`, each of them but `f` reads `E` to `Z`, and they
read nothing else. The state `Z` keeps itself on every symbol but `H`, the state `T` reads nothing,
and only the root reads `H`. The states `h_0`, `c_1`, `T` and `Z` accept, with the one token kind.
-/
theorem theorem_15_symbol_automaton {Q : Type} [DecidableEq Q] {m : ℕ}
    (δ : Q → Bool → Q) (s : Fin m → Q) (f : Q) :
    (aut δ s f).init = .root ∧
      ((aut δ s f).step .root .H = some (.h ⟨0, Nat.succ_pos m⟩) ∧
        (∀ hm : 0 < m, (aut δ s f).step .root .t = some (.c ⟨0, hm⟩)) ∧
        (aut δ s f).step .root .j = some .T ∧ (aut δ s f).step .root .a = some .T ∧
        (aut δ s f).step .root .b = some .T ∧ (aut δ s f).step .root .E = none) ∧
      (∀ (i : ℕ) (hi : i < m), (aut δ s f).step (.h ⟨i, Nat.lt_succ_of_lt hi⟩) .t =
          some (.h ⟨i + 1, Nat.succ_lt_succ hi⟩) ∧
        ∀ x : Sym, x ≠ .H → x ≠ .t → (aut δ s f).step (.h ⟨i, Nat.lt_succ_of_lt hi⟩) x = some .Z) ∧
      ((aut δ s f).step (.h ⟨m, Nat.lt_succ_self m⟩) .j = some .g ∧
        ∀ x : Sym, x ≠ .H → x ≠ .j → (aut δ s f).step (.h ⟨m, Nat.lt_succ_self m⟩) x = some .Z) ∧
      ((aut δ s f).step .g .a = some .g ∧ (aut δ s f).step .g .b = some .g ∧
        (aut δ s f).step .g .t = some .Z ∧
        (aut δ s f).step .g .j = some .Z ∧ (aut δ s f).step .g .E = none) ∧
      (∀ i : Fin m, (aut δ s f).step (.c i) .j = some (.q (s i)) ∧
        (∀ h : (i : ℕ) + 1 < m, (aut δ s f).step (.c i) .t = some (.c ⟨i + 1, h⟩)) ∧
        (¬ (i : ℕ) + 1 < m → (aut δ s f).step (.c i) .t = none) ∧
        (aut δ s f).step (.c i) .a = none ∧ (aut δ s f).step (.c i) .b = none ∧
        (aut δ s f).step (.c i) .E = none) ∧
      (∀ p : Q, (∀ x : Bool, (aut δ s f).step (.q p) (letter x) = some (.q (δ p x))) ∧
        (p ≠ f → (aut δ s f).step (.q p) .E = some .Z) ∧ (aut δ s f).step (.q f) .E = none ∧
        (aut δ s f).step (.q p) .t = none ∧ (aut δ s f).step (.q p) .j = none) ∧
      (∀ x : Sym, x ≠ .H → (aut δ s f).step .Z x = some .Z) ∧
      (∀ x : Sym, (aut δ s f).step .T x = none) ∧
      (∀ st : St Q m, st ≠ .root → (aut δ s f).step st .H = none) ∧
      ∀ st : St Q m, (aut δ s f).Accepting st ↔
        st = .h ⟨0, Nat.succ_pos m⟩ ∨ (∃ hm : 0 < m, st = .c ⟨0, hm⟩) ∨ st = .T ∨ st = .Z := by
  refine ⟨rfl, ⟨rfl, fun hm ↦ step_root_t hm, rfl, rfl, rfl, rfl⟩,
    fun i hi ↦ ⟨?_, fun x hH ht ↦ ?_⟩,
    ⟨?_, fun x hH hj ↦ ?_⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩, fun i ↦
      ⟨rfl, fun h ↦ ?_, fun h ↦ ?_, rfl, rfl, rfl⟩,
    fun p ↦ ⟨fun x ↦ by cases x <;> rfl, step_q_E p, step_f_E, rfl, rfl⟩, fun x hx ↦ ?_, step_T,
    fun st hst ↦ step_H hst, fun st ↦ accepting_iff⟩
  · simp only [aut, hi, ↓reduceDIte]
  · cases x <;> first | exact absurd rfl hH | exact absurd rfl ht | simp only [aut, hi, ↓reduceIte]
  · simp only [aut, Nat.lt_irrefl, ↓reduceIte]
  · cases x <;>
      first | exact absurd rfl hH | exact absurd rfl hj | simp only [aut, Nat.lt_irrefl,
        ↓reduceDIte]
  · simp only [aut, h, ↓reduceDIte]
  · simp only [aut, h, ↓reduceDIte]
  · cases x <;> first | exact absurd rfl hx | rfl

open SplitWindows.Plain in
/-- **Theorem 15** (Windows that need no witness), the states of the token automaton of Appendix A.
The automaton has `|Q| + 2m + 5` states, its root does not accept, and nothing enters the root. When
every state of `B` is reached from every state, some state is not `f`, and `m ≥ 1`, every state is
live. -/
theorem theorem_15_symbol_automaton_states {Q : Type} [DecidableEq Q] {m : ℕ}
    (δ : Q → Bool → Q) (s : Fin m → Q) (f : Q) :
    (∀ [Finite Q], Nat.card (St Q m) = Nat.card Q + 2 * m + 5) ∧
      ¬ (aut δ s f).Accepting (aut δ s f).init ∧
      (∀ st x, (aut δ s f).step st x ≠ some (aut δ s f).init) ∧
      (0 < m → (∀ p p' : Q, ∃ w : List Bool, w.foldl δ p = p') → (∃ p : Q, p ≠ f) →
        ∀ st, (aut δ s f).Live st) :=
  ⟨card_st, not_accepting_root, fun _ _ h ↦ step_ne_root h rfl, live_all⟩

open SplitWindows.Plain in
/-- **Theorem 15** (Windows that need no witness), the words that occur. Call a word bad when it is
`H t^m j w E` for a word `w` of letters `a` and `b` with `δ_B(S, w) = {f}`. For `m ≥ 1`, a word over
the six symbols occurs in a completely tokenizable input exactly when it has no bad factor, and for
a word `x` without a bad factor the input `H E x` is completely tokenizable. -/
theorem theorem_15_bad_words {Q : Type} [DecidableEq Q] {m : ℕ}
    (δ : Q → Bool → Q) (s : Fin m → Q) (f : Q) (hm : 0 < m) (x : List Sym) :
    ((∃ u v : List Sym, (aut δ s f).Complete (u ++ x ++ v)) ↔
        ∀ (u v : List Sym) (w : List Bool), (∀ i, w.foldl δ (s i) = f) →
          x ≠ u ++ (.H :: (List.replicate m .t ++ .j :: (w.map letter ++ [.E]))) ++ v) ∧
      ((∀ (u v : List Sym) (w : List Bool), (∀ i, w.foldl δ (s i) = f) →
          x ≠ u ++ (.H :: (List.replicate m .t ++ .j :: (w.map letter ++ [.E]))) ++ v) →
        (aut δ s f).Complete (.H :: .E :: x)) := by
  have key : NoBad δ s f x ↔ ∀ (u v : List Sym) (w : List Bool), (∀ i, w.foldl δ (s i) = f) →
      x ≠ u ++ (.H :: (List.replicate m .t ++ .j :: (w.map letter ++ [.E]))) ++ v :=
    ⟨fun h u v w hw e ↦ h u _ v e ⟨w, hw, rfl⟩, fun h u X v e ⟨w, hw, hX⟩ ↦
      h u v w hw (by rw [hX] at e; exact e)⟩
  exact ⟨(occurs_iff hm).trans key, fun h ↦ complete_HE hm (key.2 h)⟩

open SplitWindows.Plain in
/-- **Theorem 15** (Windows that need no witness), the shortest word that does not occur. For
`m ≥ 1`: when no word sends `S` to `{f}`, every word occurs. Otherwise let `z` be a shortest word
with `δ_B(S, z) = {f}`, `d = |z|` and `L = m + d + 3`; the word `X = H t^m j z E` has `L` symbols
and does not occur, and every word of fewer than `L` symbols occurs. -/
theorem theorem_15_shortest_bad {Q : Type} [DecidableEq Q] {m : ℕ}
    (δ : Q → Bool → Q) (s : Fin m → Q) (f : Q) (hm : 0 < m) :
    ((∀ w : List Bool, ¬ ∀ i, w.foldl δ (s i) = f) → ∀ x : List Sym, (aut δ s f).Occurs x) ∧
      ∀ z : List Bool, (∀ i, z.foldl δ (s i) = f) →
        (∀ w : List Bool, (∀ i, w.foldl δ (s i) = f) → z.length ≤ w.length) →
        (Sym.H :: (List.replicate m .t ++ .j :: (z.map letter ++ [.E]))).length = m + z.length + 3 ∧
          ¬ (aut δ s f).Occurs (.H :: (List.replicate m .t ++ .j :: (z.map letter ++ [.E]))) ∧
          ∀ x : List Sym, x.length < m + z.length + 3 → (aut δ s f).Occurs x :=
  ⟨occurs_of_not_sends hm, fun _ hz hmin ↦
    let ⟨_, h2, h3, h4⟩ := shortest_bad hm hz hmin
    ⟨h2, h3, h4⟩⟩

open SplitWindows.Plain in
/-- **Theorem 15** (Windows that need no witness), three bits for a symbol. `H` is written `000`,
`t` is `101`, `j` is `010`, `a` is `011`, `b` is `110`, and `E` is any of `111`, `001` and `100`;
every block of three bits is the code of exactly one symbol, and nothing else is a code. The
decoding `decode` reads a word block by block. The token automaton over `0` and `1` is the
six-symbol automaton with a trie of states that do not accept under every state, through which the
state reads the blocks of its symbols. -/
theorem theorem_15_code {Q : Type} [DecidableEq Q] {m : ℕ} (δ : Q → Bool → Q) (s : Fin m → Q)
    (f : Q) :
    (dec [false, false, false] = some .H ∧ dec [true, false, true] = some .t ∧
      dec [false, true, false] = some .j ∧
        dec [false, true, true] = some .a ∧ dec [true, true, false] = some .b ∧
          dec [true, true, true] = some .E ∧
        dec [false, false, true] = some .E ∧ dec [true, false, false] = some .E) ∧
      (∀ k : List Bool, k.length ≠ 3 → dec k = none) ∧
      (∀ k : List Bool, k.length = 3 → ∃ g, dec k = some g) ∧
      (decode [] = [] ∧ (∀ x, decode [x] = []) ∧ (∀ x y, decode [x, y] = []) ∧
        ∀ x y z r, dec [x, y, z] = some (sym x y z) ∧
          decode (x :: y :: z :: r) = sym x y z :: decode r) ∧
      caut δ s f = (aut δ s f).codedTrie dec := by
  refine ⟨dec_blocks, fun _ ↦ dec_ne_three, fun k hk ↦ ?_, ⟨rfl, fun _ ↦ rfl, fun _ _ ↦ rfl,
    fun _ _ _ _ ↦ ⟨rfl, rfl⟩⟩, rfl⟩
  rcases k with _ |
    ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, k⟩⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at hk <;>
    try omega
  exact ⟨_, rfl⟩

open SplitWindows.Plain in
/-- **Theorem 15** (Windows that need no witness), the token set over two symbols. It has one token
kind, its root does not accept, nothing enters the root, and the root is not re-entrant. Under every
state the trie has at most six states, so the automaton has finitely many states,
`N ≤ 7 (|Q| + 2m + 5)` of them; for `m ≥ 1` it has exactly `7 |Q| + 12 m + 24`. When every state of
`B` is reached from every state, some state is not `f`, and `m ≥ 1`, every state is live. -/
theorem theorem_15_token_set {Q : Type} [DecidableEq Q] {m : ℕ}
    (δ : Q → Bool → Q) (s : Fin m → Q) (f : Q) :
    ¬ (caut δ s f).Accepting (caut δ s f).init ∧
      (∀ t c, (caut δ s f).step t c ≠ some (caut δ s f).init) ∧
      ¬ (caut δ s f).ReEntrant ∧
      (∀ [Finite Q], Finite {t // (aut δ s f).Used dec t}) ∧
      (∀ [Finite Q], Nat.card {t // (aut δ s f).Used dec t} ≤ 7 * (Nat.card Q + 2 * m + 5)) ∧
      (∀ [Finite Q], 0 < m →
        Nat.card {t // (aut δ s f).Used dec t} = 7 * Nat.card Q + 12 * m + 24) ∧
      (0 < m → (∀ p p' : Q, ∃ w : List Bool, w.foldl δ p = p') → (∃ p : Q, p ≠ f) →
        ∀ t, (caut δ s f).Live t) :=
  ⟨root_coded.1, fun _ _ h ↦
    root_coded.2.1 _ _ _ h rfl, root_coded.2.2, finite_states, card_states_le, card_states,
    live_coded⟩

open SplitWindows.Plain in
/-- **Theorem 15** (Windows that need no witness), the scans of the token set over two symbols. Its
accepted words are the words of whole blocks that decode to accepted words. An input is completely
tokenizable exactly when it consists of whole blocks and decodes to a completely tokenizable input.
The tokens of every input begin at offsets divisible by three, and the token boundaries of a word of
whole blocks are the offsets `3 j` for the token boundaries `j` of its decoding. -/
theorem theorem_15_coded_scans {Q : Type} [DecidableEq Q] {m : ℕ}
    (δ : Q → Bool → Q) (s : Fin m → Q) (f : Q) (x : List Bool) :
    (((caut δ s f).Word x ↔ 3 ∣ x.length ∧ (aut δ s f).Word (decode x)) ∧
      ((caut δ s f).Complete x ↔ 3 ∣ x.length ∧ (aut δ s f).Complete (decode x))) ∧
      (∀ i, (caut δ s f).Boundary x i → 3 ∣ i) ∧
      (3 ∣ x.length → ∀ i, (caut δ s f).Boundary x i ↔
        ∃ j, i = 3 * j ∧ (aut δ s f).Boundary (decode x) j) :=
  ⟨⟨word_coded, complete_coded⟩, fun _ ↦ dvd_of_boundary, fun hx _ ↦ boundary_coded hx⟩

open SplitWindows.Plain in
/-- **Theorem 15** (Windows that need no witness), the lower bound. For `m ≥ 1`, if the token set
over two symbols has a certified split window `(W, o)` in the sense of Definition 1, witnessed or
not, then some word sends `S` to `{f}`, and `W` has at least `3 L - 3` bits, where `L = m + d + 3`
and `d` is the length of a shortest such word. -/
theorem theorem_15_lower_bound {Q : Type} [DecidableEq Q] {m : ℕ}
    (δ : Q → Bool → Q) (s : Fin m → Q) (f : Q) (hm : 0 < m) {W : List Bool} {o : ℕ}
    (h : (caut δ s f).CertifiedWindow W o) :
    (∃ w : List Bool, ∀ i, w.foldl δ (s i) = f) ∧
      ∀ z : List Bool, (∀ i, z.foldl δ (s i) = f) →
        (∀ w : List Bool, (∀ i, w.foldl δ (s i) = f) → z.length ≤ w.length) →
        3 * (m + z.length + 3) - 3 ≤ W.length :=
  certified_lower_bound hm h

open SplitWindows.Plain in
/-- **Theorem 15** (Windows that need no witness), the witnessed window. Let `m ≥ 1`, let `z` be a
word with `δ_B(S, z) = {f}`, `L = m + |z| + 3`, and let `K` be the coding of `X = H t^m j z E` with
`E` written `111`, of `3 L` bits. The window `Y = 1 K 1 K 1 000` has `6 L + 6` bits and, with its
origin at the first of its last three bits, is a witnessed certified split window of the token set
over two symbols. -/
theorem theorem_15_window {Q : Type} [DecidableEq Q] {m : ℕ}
    (δ : Q → Bool → Q) (s : Fin m → Q) (f : Q) (hm : 0 < m) {z : List Bool}
    (hz : ∀ i, z.foldl δ (s i) = f) (K : List Bool)
    (hK : K = encode enc (.H :: (List.replicate m .t ++ .j :: (z.map letter ++ [.E])))) :
    (enc .H = [false, false, false] ∧ enc .t = [true, false, true] ∧ enc .j = [false, true, false] ∧
        enc .a = [false, true, true] ∧ enc .b = [true, true, false] ∧ enc .E = [true, true, true]) ∧
      K.length = 3 * (m + z.length + 3) ∧
      (true :: (K ++ true ::
        (K ++ [true, false, false, false]))).length = 6 * (m + z.length + 3) + 6 ∧
      (caut δ s f).Witnessed (true :: (K ++ true :: (K ++ [true, false, false, false])))
        (6 * (m + z.length + 3) + 3) := by
  subst hK
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, length_codeK m z,
    length_windowY m z, witnessed_windowY hm hz⟩

open SplitWindows.Plain in
/-- **Theorem 15** (Windows that need no witness), correctness of the hardness construction. For
`m ≥ 1` the token set over two symbols has a certified split window exactly when it has a witnessed
one, and exactly when some word sends `S` to `{f}`. A word that sends `S` to one state can be
continued to `f` when every state of `B` is reached from every state, so then some word sends `S` to
one state exactly when some word sends it to `{f}`, and exactly when the token set has a certified
split window. -/
theorem theorem_15_reduction {Q : Type} [DecidableEq Q] {m : ℕ}
    (δ : Q → Bool → Q) (s : Fin m → Q) (f : Q) (hm : 0 < m) :
    ((∃ W o, (caut δ s f).CertifiedWindow W o) ↔ ∃ w : List Bool, ∀ i, w.foldl δ (s i) = f) ∧
      ((∃ W o, (caut δ s f).Witnessed W o) ↔ ∃ w : List Bool, ∀ i, w.foldl δ (s i) = f) ∧
      ((∀ p p' : Q, ∃ w : List Bool, w.foldl δ p = p') →
        ((∃ (w : List Bool) (p : Q), ∀ i, w.foldl δ (s i) = p) ↔
          ∃ w : List Bool, ∀ i, w.foldl δ (s i) = f) ∧
        ((∃ (w : List Bool) (p : Q), ∀ i, w.foldl δ (s i) = p) ↔
          ∃ W o, (caut δ s f).CertifiedWindow W o)) :=
  ⟨(certified_iff hm).1, (certified_iff hm).2, fun hsc ↦
    ⟨sends_one_iff hsc, (sends_one_iff hsc).trans (certified_iff hm).1.symm⟩⟩

open SplitWindows.Plain in
/-- **Theorem 15, an instance**. The paper has no example here: this item instantiates the
statements above twice. Let `B` have two states that both letters exchange. With `S = {0}` and
`f = 0` the empty word sends `S` to `{f}`, so `d = 0` and `L = 4`: the word `H t j E` does not occur
and `H t j` occurs, the token set over two symbols has `50` states, all live, every certified split
window of it has at least `9` bits, and the window `Y` of `30` bits is witnessed at the origin `27`.
With `S` both states no word sends `S` to `{f}`, every word over the six symbols occurs, and the
token set over two symbols has no certified split window. -/
theorem theorem_15_instances :
    (¬ (aut swap (fun _ : Fin 1 ↦ 0) 0).Occurs [.H, .t, .j, .E] ∧
      (aut swap (fun _ : Fin 1 ↦ 0) 0).Occurs [.H, .t, .j] ∧
      Nat.card {t // (aut swap (fun _ : Fin 1 ↦ 0) 0).Used dec t} = 50 ∧
      (∀ t, (caut swap (fun _ : Fin 1 ↦ 0) 0).Live t) ∧
      (∀ W o, (caut swap (fun _ : Fin 1 ↦ 0) 0).CertifiedWindow W o → 9 ≤ W.length) ∧
      (caut swap (fun _ : Fin 1 ↦ 0) 0).Witnessed
        [true, false, false, false, true, false, true, false, true, false, true, true, true,
          true, false, false, false, true, false, true, false, true, false, true, true, true,
          true, false, false, false] 27) ∧
      (∀ w : List Bool, ¬ ∀ i : Fin 2, w.foldl swap i = 0) ∧
      (∀ x, (aut swap (fun i : Fin 2 ↦ i) 0).Occurs x) ∧
      ¬ ∃ W o, (caut swap (fun i : Fin 2 ↦ i) 0).CertifiedWindow W o :=
  ⟨⟨instance_one.2.1, instance_one.2.2.1, instance_one.2.2.2.1,
    instance_one.2.2.2.2.1, instance_one.2.2.2.2.2.1,
    instance_one.2.2.2.2.2.2.2⟩, instance_two⟩

/-! ## Section 11: anchor propagation and reach, Lemma 8 and Corollary 8 -/

/-- **Lemma 8, monotone extension**. A forced or crossed gap of `W` stays forced or crossed,
shifted, in every window that contains `W`. -/
theorem lemma_8_monotone_extension {W : List α} {g : ℕ} (P Z : List α) :
    (A.Forced W g → A.Forced (P ++ W ++ Z) (P.length + g)) ∧
      (A.Crossed W g → A.Crossed (P ++ W ++ Z) (P.length + g)) :=
  ⟨fun h ↦ (h.append_left P).append_right Z, fun h ↦ (h.append_left P).append_right Z⟩

/-- **Lemma 8** (Anchor propagation). Let the token set have maximum token length `L` and let gap
`g` of `W` be forced. Define offsets `g = c₀ < c₁ < ⋯` by `c_{i+1} = c_i + |τ_i|` for as long as
`c_i + L ≤ k`, where `τ_i` is the longest token that is a prefix of `W[c_i .. k)`. Then every `c_i`
is a forced gap of `W`, and every gap strictly between `c_i` and `c_{i+1}` is crossed. -/
theorem lemma_8 {L : ℕ} (hL : ∀ f, A.Word f → f.length ≤ L) {W : List α} {g : ℕ} (hf : A.Forced W g)
    {c : ℕ} (hc : Anchor A L W g c) :
    A.Forced W c ∧
      ∀ (n : ℕ) (t : τ), c + L ≤ W.length → A.LongestMatch (W.drop c) n t →
        Anchor A L W g (c + n) ∧ ∀ i, c < i → i < c + n → A.Crossed W i :=
  ⟨hc.forced hL hf, fun _ _ hcL hl ↦ ⟨hc.step hcL hl, hc.crossed hL hf hcL hl⟩⟩

/-- **Lemma 8, the chain of offsets**. The offsets `c_i` are `g` and, from an offset `c` with
`c + L ≤ k`, the end `c + n` of the longest token that is a prefix of `W[c .. k)`; that token exists
when `W` occurs in some completely tokenizable input and `c` is forced. -/
theorem lemma_8_offsets {L : ℕ} (hL : ∀ f, A.Word f → f.length ≤ L) {W : List α} {g : ℕ} :
    Anchor A L W g g ∧
      (∀ (c n : ℕ) (t : τ), Anchor A L W g c → c + L ≤ W.length → A.LongestMatch (W.drop c) n t →
        Anchor A L W g (c + n)) ∧
      ∀ c, A.Forced W c → c + L ≤ W.length → c < W.length → A.Occurs W →
        ∃ n t, A.LongestMatch (W.drop c) n t :=
  ⟨Anchor.base, fun _ _ _ h hc hl ↦ h.step hc hl, fun _ hf hc hcW hocc ↦
    hf.exists_longestMatch hL hc hcW hocc⟩

/-- **Corollary 8** (Resolving width). Let the token set have maximum token length `L`, let
`x = u W_a v` be completely tokenizable, and let `b` be a boundary of its tokenization with
`b + L ≤ |x|`. Let `a < b` be the boundary `|u| + g_a` that the window `W_a`, occurring at `|u|`,
forces at its gap `g_a`. Then the window `x[|u| .. e)` with `e = max(b + L, |u| + |W_a|)` forces `b`
at its gap `b - |u|`, and its width is at most `(b - a) + |W_a| + L`. -/
theorem corollary_8 {L : ℕ} (hL : ∀ f, A.Word f → f.length ≤ L) {u Wa v : List α} {ga b : ℕ}
    (hx : A.Complete (u ++ Wa ++ v)) (hga : ga ≤ Wa.length) (hforced : A.Forced Wa ga)
    (hb : A.Boundary (u ++ Wa ++ v) b) (hab : u.length + ga < b)
    (hbL : b + L ≤ (u ++ Wa ++ v).length) :
    A.Forced (((u ++ Wa ++ v).drop u.length).take (max (b + L) (u.length + Wa.length) - u.length))
        (b - u.length) ∧
      max (b + L) (u.length + Wa.length) - u.length ≤ (b - (u.length + ga)) + Wa.length + L :=
  resolving_width hL hx hga hforced hb hab hbL rfl

/-- **Section 11, reach, the definitions**. The anchors of `x` at width `H` are the positions
`t + g` with `0 < t + g < |x|` such that some window `x[t .. t + h)` with `h ≤ H` has gap `g`
forced; an all-width anchor is an anchor at some finite width. A spacing of a set `S` of positions
in an input of length `n` is the distance `d > 0` of two consecutive marks, the marks being `0`, `n`
and the members of `S`. The reach `R_H(x)` is the longest spacing of the anchors at width `H`, the
all-width reach `R_∞(x)` that of the all-width anchors, and for a non-empty input each is attained
by two consecutive marks. The floor `F(x)` is the length of the longest token of the tokenization of
`x`, and the first anchor is the least all-width anchor, taken as `|x|` when there is none. -/
theorem section_11_reach_definitions (H : ℕ) (x : List α) (p : ℕ) (S : Set ℕ) (n d : ℕ) :
    (A.AnchorAt H x p ↔
        0 < p ∧ p < x.length ∧
          ∃ (u W v : List α) (g : ℕ), x = u ++ W ++ v ∧ W.length ≤ H ∧ g ≤ W.length ∧
          (∀ u' v' : List α, A.Complete (u' ++ W ++ v') →
            A.Boundary (u' ++ W ++ v') (u'.length + g)) ∧
          p = u.length + g) ∧
      (A.AnchorAll x p ↔ ∃ H, A.AnchorAt H x p) ∧
      (IsSpacing S n d ↔
        0 < d ∧ ∃ a, (a = 0 ∨ a ∈ S) ∧ (a + d = n ∨ a + d ∈ S) ∧ ∀ i, a < i → i < a + d → i ∉ S) ∧
      A.reach H x = sSup {d | IsSpacing {p | A.AnchorAt H x p} x.length d} ∧
      A.reachAll x = sSup {d | IsSpacing {p | A.AnchorAll x p} x.length d} ∧
      (x ≠ [] → IsSpacing {p | A.AnchorAt H x p} x.length (A.reach H x) ∧
        IsSpacing {p | A.AnchorAll x p} x.length (A.reachAll x)) ∧
      A.tokenFloor x = ((A.tok x).map Prod.snd).foldr max 0 ∧
      A.firstAnchor x = sInf ({p | A.AnchorAll x p} ∪ {x.length}) :=
  ⟨Iff.rfl, Iff.rfl, Iff.rfl, rfl, rfl, fun hx ↦
    ⟨isSpacing_longestSpacing anchorAt_lt (List.length_pos_iff.2 hx),
    isSpacing_longestSpacing anchorAll_lt (List.length_pos_iff.2 hx)⟩, rfl, rfl⟩

/-- **Section 11, reach, the inequalities**. For a completely tokenizable input `x` and a width `H`,
`R_H(x) ≥ R_∞(x) ≥ F(x)`: a wider budget adds anchors and removes none, and every anchor is a
boundary, so none lies strictly inside the longest token. -/
theorem section_11_reach_inequalities {x : List α} (hx : A.Complete x) (H : ℕ) :
    A.reachAll x ≤ A.reach H x ∧ A.tokenFloor x ≤ A.reachAll x ∧
      (∀ H', H ≤ H' → A.reach H' x ≤ A.reach H x) ∧
      ∀ p, A.AnchorAll x p → A.Boundary x p :=
  ⟨reachAll_le_reach H x, tokenFloor_le_reachAll hx, fun _ hH ↦
    reach_anti hH x, fun _ h ↦ h.boundary hx⟩

open SplitWindows.Examples SplitWindows.Examples.Sym in
/-- **Section 11, reach, the example over `{a}`**. Over `{a}` the input `aa` has reach 1, at every
width from 1 on and at all widths, and no unanchored position: each of its two bytes begins an
occurrence of the window `a`, whose gap 0 is forced. -/
theorem section_11_reach_unary :
    (∀ H, 1 ≤ H → (trie [[a]]).reach H [a, a] = 1) ∧ (trie [[a]]).reachAll [a, a] = 1 ∧
      (trie [[a]]).AnchorAt 1 [a, a] 1 ∧
      ∀ p < 2, ∃ u v : List Sym, [a, a] = u ++ [a] ++ v ∧
        u.length = p ∧ (trie [[a]]).Forced [a] 0 :=
  ⟨unary_reach.1, unary_reach.2, unary_anchor (Nat.le_refl 1), unary_no_unanchored⟩

open SplitWindows.Examples SplitWindows.Examples.Sym in
/-- **Section 11, reach, the example over `{a, aa, bbb}`**. The input `aaaaabbba` has the boundaries
0, 2, 4, 5, 8 and 9 and the all-width anchors 5 and 8 alone, both anchors at width 2 already, since
a longer run of `a` may precede any occurrence; so the all-width reach is 5 against a floor of 3.
The first anchor is 5 and the maximum token length is 3, so the bound `max(a₁, F + L - 1)` is 5 and
is attained. -/
theorem section_11_reach_example :
    (∀ i, (trie [[a], [a, a], [b, b, b]]).Boundary
      [a, a, a, a, a, b, b, b, a] i ↔ i ∈ [0, 2, 4, 5, 8, 9]) ∧
      (trie [[a], [a, a], [b, b, b]]).Complete [a, a, a, a, a, b, b, b, a] ∧
      (∀ p, (trie [[a], [a, a], [b, b, b]]).AnchorAll
        [a, a, a, a, a, b, b, b, a] p ↔ p = 5 ∨ p = 8) ∧
      (∀ H p, 2 ≤ H →
        ((trie [[a], [a, a], [b, b, b]]).AnchorAt H
        [a, a, a, a, a, b, b, b, a] p ↔ p = 5 ∨ p = 8)) ∧
      (trie [[a], [a, a], [b, b, b]]).reachAll [a, a, a, a, a, b, b, b, a] = 5 ∧
      (trie [[a], [a, a], [b, b, b]]).tokenFloor [a, a, a, a, a, b, b, b, a] = 3 ∧
      (trie [[a], [a, a], [b, b, b]]).firstAnchor [a, a, a, a, a, b, b, b, a] = 5 ∧
      (∀ f, (trie [[a], [a, a], [b, b, b]]).Word f → f.length ≤ 3) :=
  ⟨fun _ ↦ runs_boundary, runs_scan.2.1, fun _ ↦ runs_anchorAll, fun _ _ hH ↦
    runs_anchorAt hH, runs_reach.1,
    runs_reach.2.1, runs_firstAnchor.1, runs_firstAnchor.2⟩

/-- **Section 11, reach, the bound**. Let the token set have maximum token length `L` and let `x` be
completely tokenizable. Every boundary `b` past an anchor, with `b + L ≤ |x|`, is an anchor at some
finite width, by Corollary 8, and `R_∞(x) ≤ max(a₁, F(x) + L - 1)`, with `a₁` the first anchor of
`x`, taken as `|x|` when there is none. -/
theorem section_11_reach_bound {L : ℕ} (hL : ∀ f, A.Word f → f.length ≤ L) {x : List α}
    (hx : A.Complete x) :
    (∀ p b, A.AnchorAll x p → A.Boundary x b → p < b → b + L ≤ x.length →
      b < x.length → A.AnchorAll x b) ∧
      A.reachAll x ≤ max (A.firstAnchor x) (A.tokenFloor x + L - 1) ∧
      (∀ p, A.AnchorAll x p → A.firstAnchor x ≤ p) ∧
      ((∃ p, A.AnchorAll x p) → A.AnchorAll x (A.firstAnchor x)) ∧
      ((∀ p, ¬ A.AnchorAll x p) → A.firstAnchor x = x.length) :=
  ⟨fun _ _ hp hb hpb hbL hbx ↦ hp.of_boundary hL hx hb hpb hbL hbx, reachAll_le_max hL hx,
    fun _ h ↦ firstAnchor_le h, fun ⟨_, h⟩ ↦ firstAnchor_anchorAll h, firstAnchor_eq_length⟩

/-- **Section 11, reach, no uniform radius**. Let the comma and the digit `1` be one-byte tokens,
let no longer token begin with a comma and none with the digit and a comma, and let a quote, a
prefix of `,1,1,1…` and a quote form one token. For every `H` let `v_H` be the prefix of length `H`
of `,1,1,1…`. The input `v_H` is completely tokenizable with every gap a boundary, the quoted input
is completely tokenizable with a token crossing every gap of `v_H`, and so every gap of `v_H` is
open, at every width `H`. -/
theorem section_11_reach_no_uniform_radius {comma one quote : α} (hc : A.Word [comma])
    (ho : A.Word [one]) (hcx : ∀ f : List α, f ≠ [] → ¬ A.Word (comma :: f))
    (hox : ∀ f : List α, ¬ A.Word (one :: comma :: f))
    (hs : ∀ H, A.Word (quote :: (commaOne comma one true H ++ [quote]))) (H g : ℕ) (hg : g ≤ H) :
    (commaOne comma one true H).length = H ∧
      (∀ i < H, (commaOne comma one true H)[i]? = some (if i % 2 = 0 then comma else one)) ∧
      (A.Complete ([] ++ commaOne comma one true H ++ []) ∧
        A.Boundary ([] ++ commaOne comma one true H ++ []) (0 + g)) ∧
      (A.Complete ([quote] ++ commaOne comma one true H ++ [quote]) ∧
        ¬ A.Boundary ([quote] ++ commaOne comma one true H ++ [quote]) (1 + g)) ∧
      A.Open (commaOne comma one true H) g :=
  ⟨length_commaOne _ _ _ _, fun i hi ↦ by simpa using getElem?_commaOne comma one true hi,
    (open_commaOne_witnesses hc ho hcx hox hs hg).1,
      (open_commaOne_witnesses hc ho hcx hox hs hg).2,
    open_commaOne hc ho hcx hox hs hg⟩

open SplitWindows.Reach in
/-- **Section 11, reach, no uniform radius, an instance**. The paper has no token set of its own
here, its rows being those of the evaluated lexers: this item instantiates the statement above. The
token set of a comma, the digit `1` and the string literals, a quote, any bytes other than a quote,
and a quote, satisfies the hypotheses: every gap of every prefix of `,1,1,1…` is open over it. -/
theorem section_11_reach_no_uniform_radius_instance (H g : ℕ) (hg : g ≤ H) :
    aut.Word [.comma] ∧ aut.Word [.one] ∧ (∀ f : List Byte, f ≠ [] → ¬ aut.Word (.comma :: f)) ∧
      (∀ f : List Byte, ¬ aut.Word (.one :: .comma :: f)) ∧
      (∀ w : List Byte, .quote ∉ w → aut.Word (.quote :: (w ++ [.quote]))) ∧
      aut.Open (commaOne .comma .one true H) g :=
  ⟨word_comma, word_one, not_word_comma, not_word_one_comma, word_string_of_not_mem, open_family hg⟩

/-! ## Section 12: Evaluation -/

open SplitWindows.Examples in
/-- **Table 4, the negative row**. Over `a⁺` the model certifies no window, and `a*`, read through
its positive-width equivalent, has the same token language and no certified window either. Under
Definition 1 a window certifies only vacuously: no pair is a witnessed certified split window, so a
certified split window occurs in no completely tokenizable input, over `a⁺` and over `a*` alike. -/
theorem table_4_negative_row :
    (∀ W o, ¬ plus.ModelCertifies W o) ∧ (∀ f, aStar.unroll.Word f ↔ plus.Word f) ∧
      (∀ W o, ¬ aStar.unroll.ModelCertifies W o) ∧
      (∀ W o, ¬ plus.Witnessed W o) ∧ (∀ W o, plus.CertifiedWindow W o → ¬ plus.Occurs W) ∧
      (∀ W o, ¬ aStar.unroll.Witnessed W o) ∧
      ∀ W o, aStar.unroll.CertifiedWindow W o → ¬ aStar.unroll.Occurs W :=
  ⟨plus_no_certificate, fun _ ↦
    unroll_word.trans (aStar_word.trans plus_word.symm), aStar_no_certificate,
    plus_not_witnessed, fun W o hc ho ↦ plus_not_witnessed W o ⟨hc, ho⟩, aStar_not_witnessed,
    fun W o hc ho ↦ aStar_not_witnessed W o ⟨hc, ho⟩⟩

/-! ## Section 13: Related work -/

open SplitWindows.Examples SplitWindows.Examples.Sym in
/-- **Section 13, reset words**. A certified window need not be a reset word of the token automaton:
over `{a, b}` the window `ab` is certified at origin 1, and occurs, while the action of `ab` on the
automaton is empty. A rank-one letter need not certify either: over `b*a` every live `b`-transition
ends in `q₀`, and there is one, while `q₀` is re-entrant and `b` occurs inside the token `bba`; the
model does not certify `b`, and `b` is not a certified split window. -/
theorem section_13_reset_words :
    (letters.ModelCertifies [a, b] 1 ∧ letters.Occurs [a, b] ∧ ∀ q, letters.run q [a, b] = none) ∧
      ((∃ q q', bStarA.Live q ∧ bStarA.step q b = some q' ∧ bStarA.Live q') ∧
        (∀ q q', bStarA.Live q → bStarA.step q b = some q' → q' = bStarA.init) ∧ bStarA.ReEntrant ∧
        bStarA.Complete [b, b, a] ∧ bStarA.Covers [b, b, a] 0 1 ∧ ¬ bStarA.ModelCertifies [b] 0 ∧
        ¬ bStarA.CertifiedWindow [b] 0) :=
  ⟨letters_not_reset, bStarA_rank_one⟩

end Manuscript

end SplitWindows
