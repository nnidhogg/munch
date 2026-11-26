module

public import Mathlib.Tactic.Linarith
public import SplitPoints.SmallerScans

/-!
# The smaller automaton for the failed scans

Section 5.4, the smaller automaton for the failed scans after Proposition 6. The states that `F`
shares with `S` are deleted and merged as for the complete scans, and the failure states
`(O, q, fail)` with the same set `P` of pending states, `P = O` when `q = ⊥` and `P = O ∪ {q}`
otherwise, are merged. The resulting automaton accepts exactly the words not completely tokenizable,
with at most `2^r` reachable states more than the merged automaton for the complete scans.

The counts are stated with `Set.ncard` of the set of reachable states, over a finite state set.
-/

@[expose] public section

namespace SplitPoints

universe u v w

/-- The states of the merged automaton for the failed scans: those of the merged automaton for the
complete scans, and one failure state for each set `P` of pending states. -/
inductive MFState (σ : Type v)
  | scan (m : MSState σ)
  | fail (P : Set σ)

namespace Automaton

variable {α : Type u} {σ : Type v} {τ : Type w} (A : Automaton α σ τ)

/-- The set `P` of a failure state `(O, q, fail)`: `O` when `q = ⊥` and `O ∪ {q}` otherwise. -/
def pending (O : Set σ) : Option σ → Set σ
  | none => O
  | some q => insert q O

/-- The transitions of the merged automaton for the failed scans: those of the merged automaton for
the complete scans; into failure, the transitions of `F` from a state of `S` that the source stands
for, entering the class of the failure state; and among the failure classes, from `P` to the set of
the `δ⁺(p, a)` that are defined for `p ∈ P`, when none of them accepts. -/
def MFStep : MFState σ → α → MFState σ → Prop
  | .scan m, a, .scan m' => A.MSStep m a m'
  | .scan m, a, .fail P => ∃ s O q, A.Stands m s ∧ A.FStep (.scan s) a (.fail O q) ∧ P = pending O q
  | .fail P, a, .fail P' => (∀ r ∈ A.oblStep P a, ¬ A.Accepting r) ∧ P' = A.oblStep P a
  | .fail _, _, .scan _ => False

/-- A run of the merged automaton for the failed scans with the states it enters. -/
abbrev MFPath (f : MFState σ) (w : List α) (tr : List (MFState σ)) (f' : MFState σ) : Prop :=
  Path A.MFStep f w tr f'

/-- The merged automaton for the failed scans accepts `w`: a run from the initial state ends in a
failure state. -/
def MFAccepts (w : List α) : Prop := ∃ tr P, A.MFPath (.scan none) w tr (.fail P)

/-- A state of the merged automaton for the failed scans is reachable. -/
def MFReachable (f : MFState σ) : Prop := ∃ w tr, A.MFPath (.scan none) w tr f

variable {A}

/-- The image of a set of obligations on a symbol grows with the set. -/
theorem oblStep_mono {O O' : Set σ} (h : O ⊆ O') (a : α) : A.oblStep O a ⊆ A.oblStep O' a :=
  fun _ ⟨o, ho, hr⟩ ↦ ⟨o, h ho, hr⟩

/-- The obligations `O` lie in the set `P` of the failure state `(O, q, fail)`. -/
theorem subset_pending (O : Set σ) (q : Option σ) : O ⊆ pending O q := by
  cases q with
  | none => exact Set.Subset.rfl
  | some p => exact Set.subset_insert p O

/-- A transition of `F` between failure states depends on the set `P` only: none of the `δ⁺(p, a)`
for `p ∈ P` accepts, and the set of the successor is the set of those that are defined. -/
theorem FStep.pending_eq {O O' : Set σ} {q q' : Option σ} {a : α}
    (h : A.FStep (.fail O q) a (.fail O' q')) :
    (∀ r ∈ A.oblStep (pending O q) a, ¬ A.Accepting r) ∧
      pending O' q' = A.oblStep (pending O q) a := by
  obtain ⟨hprov, rfl, hnext⟩ := h
  rcases hnext with ⟨rfl, hnone⟩ | ⟨p, r, rfl, hr, hlive, hn, rfl⟩
  · have heq : A.oblStep (pending O q) a = A.oblStep O a := by
      refine Set.Subset.antisymm ?_ (oblStep_mono (subset_pending O q) a)
      cases q with
      | none => exact Set.Subset.rfl
      | some p =>
        rintro r ⟨o, rfl | ho, hr, hlive⟩
        · exact absurd ⟨r, hr, hlive⟩ (hnone o rfl)
        · exact ⟨o, ho, hr, hlive⟩
    rw [heq]
    exact ⟨hprov, rfl⟩
  · have heq : A.oblStep (insert p O) a = insert r (A.oblStep O a) := by
      ext r'
      constructor
      · rintro ⟨o, rfl | ho, hr', hlive'⟩
        · rw [hr] at hr'
          exact Or.inl (Option.some.inj hr').symm
        · exact Or.inr ⟨o, ho, hr', hlive'⟩
      · rintro (rfl | ⟨o, ho, hr', hlive'⟩)
        · exact ⟨p, Set.mem_insert _ _, hr, hlive⟩
        · exact ⟨o, Set.mem_insert_of_mem _ ho, hr', hlive'⟩
    refine ⟨fun r' hr' ↦ ?_, heq.symm⟩
    rw [show pending O (some p) = insert p O from rfl, heq] at hr'
    rcases hr' with rfl | hr'
    · exact hn
    · exact hprov r' hr'

/-- Conversely, a failure state has a successor on `a` whenever no `δ⁺(p, a)` for `p ∈ P` accepts.
-/
theorem exists_fstep_of_pending {O : Set σ} {q : Option σ} {a : α}
    (h : ∀ r ∈ A.oblStep (pending O q) a, ¬ A.Accepting r) :
    ∃ O' q', A.FStep (.fail O q) a (.fail O' q') := by
  have hprov : ∀ r ∈ A.oblStep O a, ¬ A.Accepting r := fun r hr ↦
    h r (oblStep_mono (subset_pending O q) a hr)
  by_cases hd : ∃ p, q = some p ∧ A.LiveDefined p a
  · obtain ⟨p, rfl, r, hr, hlive⟩ := hd
    exact ⟨_, some r, hprov, rfl,
      Or.inr ⟨p, r, rfl, hr, hlive, h r ⟨p, Set.mem_insert _ _, hr, hlive⟩, rfl⟩⟩
  · exact ⟨_, none, hprov, rfl, Or.inl ⟨rfl, fun p hp hdef ↦ hd ⟨p, hp, hdef⟩⟩⟩

/-- A run of `F` among the failure states is a run of the merged automaton among their classes. -/
theorem MFPath.of_fpath {v : List α} {O O' : Set σ} {q q' : Option σ} {tr : List (FState σ)}
    (h : A.FPath (.fail O q) v tr (.fail O' q')) :
    ∃ tr', A.MFPath (.fail (pending O q)) v tr' (.fail (pending O' q')) := by
  induction v generalizing O q tr with
  | nil =>
    obtain ⟨-, h⟩ := Path.nil_iff.1 h
    cases h
    exact ⟨[], Path.nil _⟩
  | cons a v ih =>
    obtain ⟨m, tr', rfl, hstep, hrest⟩ := Path.cons_iff.1 h
    cases m with
    | scan s => exact hstep.elim
    | fail O₁ q₁ =>
      obtain ⟨tr₂, hp⟩ := ih hrest
      have hm : A.MFStep (.fail (pending O q)) a (.fail (pending O₁ q₁)) := hstep.pending_eq
      exact ⟨_, Path.cons hm hp⟩

/-- A run of the merged automaton among the failure classes lifts to `F` from any failure state of
the first class. -/
theorem MFPath.lift_fail {v : List α} {O : Set σ} {q : Option σ} {tr : List (MFState σ)}
    {f : MFState σ} (h : A.MFPath (.fail (pending O q)) v tr f) :
    (∃ P, f = .fail P) ∧ ∃ tr' O' q', A.FPath (.fail O q) v tr' (.fail O' q') := by
  induction v generalizing O q tr with
  | nil =>
    obtain ⟨-, rfl⟩ := Path.nil_iff.1 h
    exact ⟨⟨_, rfl⟩, [], O, q, Path.nil _⟩
  | cons a v ih =>
    obtain ⟨m, tr', rfl, hstep, hrest⟩ := Path.cons_iff.1 h
    cases m with
    | scan s => exact hstep.elim
    | fail P₁ =>
      obtain ⟨hprov, rfl⟩ := hstep
      obtain ⟨O₁, q₁, hf⟩ := exists_fstep_of_pending hprov
      rw [← hf.pending_eq.2] at hrest
      obtain ⟨hfail, tr₂, O', q', hp⟩ := ih hrest
      exact ⟨hfail, _, O', q', Path.cons hf hp⟩

/-- A run of the merged automaton into a failure class follows the merged automaton for the complete
scans, enters failure on the next symbol and stays among the failure classes. -/
theorem MFPath.split {w : List α} {m : MSState σ} {tr : List (MFState σ)} {P : Set σ}
    (h : A.MFPath (.scan m) w tr (.fail P)) :
    ∃ u a v tr₁ m₁ P₁ tr₂, w = u ++ a :: v ∧ A.MSPath m u tr₁ m₁ ∧
      A.MFStep (.scan m₁) a (.fail P₁) ∧ A.MFPath (.fail P₁) v tr₂ (.fail P) := by
  induction w generalizing m tr with
  | nil =>
    have := (Path.nil_iff.1 h).2
    cases this
  | cons a w ih =>
    obtain ⟨x, tr', rfl, hstep, hrest⟩ := Path.cons_iff.1 h
    cases x with
    | scan m₂ =>
      obtain ⟨u, c, v, tr₁, m₁, P₁, tr₂, rfl, hp, he, hf⟩ := ih hrest
      exact ⟨a :: u, c, v, m₂ :: tr₁, m₁, P₁, tr₂, rfl, Path.cons hstep hp, he, hf⟩
    | fail P₁ => exact ⟨[], a, w, [], m, P₁, tr', rfl, Path.nil _, hstep, hrest⟩

/-- A run of the merged automaton for the complete scans is a run of the merged automaton for the
failed scans among the states of the first. -/
theorem MFPath.of_mspath {m m' : MSState σ} {u : List α} {tr : List (MSState σ)}
    (h : A.MSPath m u tr m') :
    A.MFPath (.scan m) u (tr.map .scan) (.scan m') := by
  induction h with
  | nil m => exact Path.nil _
  | cons hstep _ ih => exact Path.cons hstep ih

/-- The merged automaton for the failed scans accepts exactly the words that `F` accepts. -/
theorem mfAccepts_iff_fAccepts (w : List α) : A.MFAccepts w ↔ A.FAccepts w := by
  constructor
  · rintro ⟨tr, P, h⟩
    obtain ⟨u, a, v, tr₁, m₁, P₁, tr₂, rfl, hp, ⟨s, O, q, hs, he, rfl⟩, hf⟩ := MFPath.split h
    obtain ⟨s₀, trS, hs₀, hpS⟩ := hp.lift hs
    cases stands_none.1 hs₀
    obtain ⟨-, tr₃, O', q', hpF⟩ := MFPath.lift_fail hf
    exact ⟨_, O', q', Path.append (FPath.of_spath hpS) (Path.cons he hpF)⟩
  · rintro ⟨tr, O', q', h⟩
    obtain ⟨u, a, v, trS, O, Of, qf, tr₂, rfl, hp, he, hf⟩ := FPath.split h
    obtain ⟨tr₁, m₁, hp₁, hs₁⟩ := MSPath.of_spath hp (fun q hq ↦ by cases hq) (stands_none.2 rfl)
    obtain ⟨tr₃, hp₃⟩ := MFPath.of_fpath hf
    have hstep : A.MFStep (.scan m₁) a (.fail (pending Of qf)) := ⟨_, Of, qf, hs₁, he, rfl⟩
    exact ⟨_, _, Path.append (MFPath.of_mspath hp₁) (Path.cons hstep hp₃)⟩

/-- **The smaller automaton for the failed scans.** The merged automaton accepts exactly the words
the scanner does not tokenize completely. -/
theorem merged_failed_scans (A : Automaton α σ τ) (w : List α) : A.MFAccepts w ↔ ¬ A.Complete w :=
  (mfAccepts_iff_fAccepts w).trans (fAccepts_iff_not_complete A w)

/-! ### The count -/

/-- A run of the merged automaton for the failed scans that ends outside failure is a run of the
merged automaton for the complete scans. -/
theorem MFPath.to_mspath {w : List α} {m m' : MSState σ} {tr : List (MFState σ)}
    (h : A.MFPath (.scan m) w tr (.scan m')) : ∃ tr', A.MSPath m w tr' m' := by
  induction w generalizing m tr with
  | nil =>
    obtain ⟨-, h⟩ := Path.nil_iff.1 h
    cases h
    exact ⟨[], Path.nil _⟩
  | cons a w ih =>
    obtain ⟨x, tr', rfl, hstep, hrest⟩ := Path.cons_iff.1 h
    cases x with
    | scan m₂ =>
      obtain ⟨tr₂, hp⟩ := ih hrest
      exact ⟨_, Path.cons hstep hp⟩
    | fail P =>
      obtain ⟨⟨P', h⟩, -⟩ := MFPath.lift_fail (O := P) (q := none) hrest
      cases h

/-- The reachable states shared with the merged automaton for the complete scans are its reachable
states. -/
theorem mfReachable_scan_iff {m : MSState σ} : A.MFReachable (.scan m) ↔ A.MSReachable m :=
  ⟨fun ⟨w, _, hp⟩ ↦ ⟨w, MFPath.to_mspath hp⟩, fun ⟨w, _, hp⟩ ↦ ⟨w, _, MFPath.of_mspath hp⟩⟩

/-- A reachable failure class is a set of live states that do not accept. -/
theorem MFReachable.fail {P : Set σ} (h : A.MFReachable (.fail P)) : P ⊆ A.restSet := by
  obtain ⟨w, tr, hp⟩ := h
  rcases Path.snoc_cases hp with ⟨-, h⟩ | ⟨u, a, tr₁, x, -, -, hs⟩
  · cases h
  · cases x with
    | scan m =>
      obtain ⟨s, O, q, -, he, rfl⟩ := hs
      have hO : O ⊆ A.restSet := by
        obtain ⟨-, hprov, rfl, -⟩ := he
        exact oblStep_subset_restSet hprov
      cases q with
      | none => exact hO
      | some p => exact Set.insert_subset (FStep.fail_state he) hO
    | fail P₀ =>
      obtain ⟨hprov, rfl⟩ := hs
      exact oblStep_subset_restSet hprov

variable (A)

/-- The merged automaton for the failed scans has at most `2^r` reachable failure states, one for
each set of live states that do not accept. -/
theorem ncard_mfReachable_fail_le [Finite σ] :
    {x | A.MFReachable x ∧ ∃ P, x = MFState.fail P}.ncard ≤ 2 ^ A.restCount := by
  have hsub : {x | A.MFReachable x ∧ ∃ P, x = MFState.fail P} ⊆ MFState.fail '' 𝒫 A.restSet := by
    rintro x ⟨hx, P, rfl⟩
    exact ⟨P, hx.fail, rfl⟩
  refine (Set.ncard_le_ncard hsub ((Set.toFinite _).image _)).trans ((Set.ncard_image_le).trans ?_)
  rw [Set.ncard_powerset]
  exact Nat.le_refl _

/-- **The smaller automaton for the failed scans, its size.** The merged automaton has at most
`f 2^r + r 2^(r-1) + 1 + 2^r` reachable states. -/
theorem ncard_mfReachable_le [Finite σ] :
    {x | A.MFReachable x}.ncard ≤
      A.acceptCount * 2 ^ A.restCount +
        A.restCount * 2 ^ (A.restCount - 1) + 1 + 2 ^ A.restCount := by
  have hsub : {x | A.MFReachable x} ⊆
    MFState.scan '' {m | A.MSReachable m} ∪ MFState.fail '' 𝒫 A.restSet := by
    rintro (m | P) hx
    · exact Or.inl ⟨m, mfReachable_scan_iff.1 hx, rfl⟩
    · exact Or.inr ⟨P, hx.fail, rfl⟩
  have h₁ := Set.ncard_le_ncard hsub (((Set.toFinite _).image _).union ((Set.toFinite _).image _))
  have h₂ :=
    Set.ncard_union_le (MFState.scan '' {m | A.MSReachable m}) (MFState.fail '' 𝒫 A.restSet)
  have h₃ : (MFState.scan '' {m | A.MSReachable m}).ncard ≤ _ := Set.ncard_image_le
  have h₄ : (MFState.fail '' 𝒫 A.restSet).ncard ≤ _ := Set.ncard_image_le
  have h₅ := A.ncard_msReachable_le
  have h₆ : (𝒫 A.restSet).ncard = 2 ^ A.restCount := Set.ncard_powerset _
  omega

/-- For `r ≥ 1` the merged automaton for the failed scans has at most `(n + f + 2) 2^(r-1) + 1`
reachable states. -/
theorem ncard_mfReachable_le' [Finite σ] (hr : 1 ≤ A.restCount) :
    {x | A.MFReachable x}.ncard ≤
      (A.liveCount + A.acceptCount + 2) * 2 ^ (A.restCount - 1) + 1 := by
  have h := A.ncard_mfReachable_le
  have h₁ := merged_bound_eq A.acceptCount A.restCount hr
  have h₂ : 2 ^ A.restCount = 2 * 2 ^ (A.restCount - 1) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hr
    rw [hk, Nat.add_sub_cancel, pow_succ, Nat.mul_comm]
  rw [A.liveCount_eq, Nat.add_mul]
  omega

/-- When every live state accepts, `r = 0`, the merged automaton for the failed scans has at most
`n + 2` reachable states. -/
theorem ncard_mfReachable_le_of_restCount_eq_zero [Finite σ] (hr : A.restCount = 0) :
    {x | A.MFReachable x}.ncard ≤ A.liveCount + 2 := by
  have := A.ncard_mfReachable_le
  rw [A.liveCount_eq]
  simp only [hr] at this ⊢
  omega

/-!
### The bounds as functions of `n`

Both bounds are largest at `f = 1`, which gives `(n + 1) 2^(n-2) + 1` and `(n + 3) 2^(n-2) + 1`.
-/

/-- `f 2^r + r 2^(r-1)` is largest at `f = 1` among the splits `n = f + r` with `f ≥ 1`, for
`n ≥ 2`. -/
theorem merged_bound_le (f r : ℕ) (hf : 1 ≤ f) (hn : 2 ≤ f + r) :
    f * 2 ^ r + r * 2 ^ (r - 1) ≤ (f + r + 1) * 2 ^ (f + r - 2) := by
  induction f, hf using Nat.le_induction generalizing r with
  | base =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ r by omega)
    have he : 1 + (k + 1) - 2 = k := by omega
    rw [he, Nat.add_sub_cancel, pow_succ]
    exact le_of_eq (by ring)
  | succ f hf ih =>
    have h := ih (r + 1) (by omega)
    have he : f + 1 + r - 2 = f + (r + 1) - 2 := by omega
    have hX : r * 2 ^ (r - 1) ≤ r * 2 ^ r :=
      Nat.mul_le_mul_left r (Nat.pow_le_pow_right (by omega) (Nat.sub_le r 1))
    rw [Nat.add_sub_cancel, pow_succ] at h
    rw [he]
    nlinarith [Nat.zero_le (f * 2 ^ r)]

/-- An automaton with a live state has a live accepting state: `f ≥ 1` whenever `n ≥ 1`. -/
theorem acceptCount_pos [Finite σ] (h : 1 ≤ A.liveCount) : 1 ≤ A.acceptCount := by
  have hne : A.liveSet.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    rw [liveCount, hempty, Set.ncard_empty] at h
    omega
  obtain ⟨q, hreach, v, q', hrun, hacc⟩ := hne
  exact (Set.ncard_pos).2 ⟨q', ⟨hreach.run hrun, hacc.coAcc⟩, hacc⟩

/-- With `n ≥ 2` live states the merged automaton for the complete scans has at most
`(n + 1) 2^(n-2) + 1` reachable states. -/
theorem ncard_msReachable_le_of_live [Finite σ] (hn : 2 ≤ A.liveCount) :
    {m | A.MSReachable m}.ncard ≤ (A.liveCount + 1) * 2 ^ (A.liveCount - 2) + 1 := by
  have h := A.ncard_msReachable_le
  have hf := A.acceptCount_pos (by omega)
  rw [A.liveCount_eq] at hn ⊢
  have := merged_bound_le A.acceptCount A.restCount hf hn
  omega

/-- With `n ≥ 2` live states the merged automaton for the failed scans has at most
`(n + 3) 2^(n-2) + 1` reachable states. -/
theorem ncard_mfReachable_le_of_live [Finite σ] (hn : 2 ≤ A.liveCount) :
    {x | A.MFReachable x}.ncard ≤ (A.liveCount + 3) * 2 ^ (A.liveCount - 2) + 1 := by
  have h := A.ncard_mfReachable_le
  have hf := A.acceptCount_pos (by omega)
  rw [A.liveCount_eq] at hn ⊢
  have h₁ := merged_bound_le A.acceptCount A.restCount hf hn
  have h₂ : 2 ^ A.restCount ≤ 2 * 2 ^ (A.acceptCount + A.restCount - 2) := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have h₃ : (A.acceptCount + A.restCount + 3) * 2 ^ (A.acceptCount + A.restCount - 2) =
      (A.acceptCount + A.restCount + 1) * 2 ^ (A.acceptCount + A.restCount - 2) +
        2 * 2 ^ (A.acceptCount + A.restCount - 2) := by ring
  omega

/-- For `n ≥ 3` the lower bound `2^n` of Proposition 6 for the complete scans is at most the upper
bound `(n + 1) 2^(n-2) + 1`, and the two are within the factor `(n + 2)/4`. -/
theorem complete_bounds_compare (n : ℕ) (hn : 3 ≤ n) :
    2 ^ n ≤ (n + 1) * 2 ^ (n - 2) + 1 ∧ 4 * ((n + 1) * 2 ^ (n - 2) + 1) ≤ (n + 2) * 2 ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have he : k + 3 - 2 = k + 1 := by omega
  have hx : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h₁ : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  have h₃ : 2 ^ (k + 3) = 8 * 2 ^ k := by ring
  rw [he, h₁, h₃]
  constructor <;> nlinarith [Nat.zero_le (k * 2 ^ k)]

/-- For `n ≥ 3` the lower bound `3 · 2^(n-1) - 3` of Proposition 6 for the failed scans is at most
the upper bound `(n + 3) 2^(n-2) + 1`, and the two are within the factor `(n + 6)/6`. -/
theorem failed_bounds_compare (n : ℕ) (hn : 3 ≤ n) :
    3 * 2 ^ (n - 1) - 3 ≤ (n + 3) * 2 ^ (n - 2) + 1 ∧
      6 * ((n + 3) * 2 ^ (n - 2) + 1) ≤ (n + 6) * (3 * 2 ^ (n - 1) - 3) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have he : k + 3 - 2 = k + 1 := by omega
  have he' : k + 3 - 1 = k + 2 := by omega
  have hx : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h₁ : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  have h₂ : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
  obtain ⟨y, hy, hy'⟩ : ∃ y, 3 * 2 ^ (k + 2) - 3 = y ∧ y + 3 = 12 * 2 ^ k := ⟨_, rfl, by omega⟩
  have hk : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
  have hky : k * y + 3 * k = 12 * (k * 2 ^ k) := by
    rw [show k * y + 3 * k = k * (y + 3) by ring, hy']
    ring
  rw [he, he', hy, h₁]
  constructor <;> nlinarith [Nat.zero_le (k * 2 ^ k)]

/-! ### The token set `a`, `ab`, `b` -/

namespace AB

open Examples Examples.Sym

/-- The merged automaton for the failed scans accepts `c` and `ac` and rejects `ab`, `ba` and the
empty word. -/
theorem mf_accepts_and_rejects :
    aut.MFAccepts [c] ∧ aut.MFAccepts [a, c] ∧ ¬ aut.MFAccepts [a, b] ∧ ¬ aut.MFAccepts [b, a] ∧
      ¬ aut.MFAccepts [] :=
  ⟨(merged_failed_scans aut [c]).2 (by decide : aut.con [c] ≠ 1),
    (merged_failed_scans aut [a, c]).2 (by decide : aut.con [a, c] ≠ 2),
    fun h ↦ (merged_failed_scans aut [a, b]).1 h (by decide : aut.con [a, b] = 2),
    fun h ↦ (merged_failed_scans aut [b, a]).1 h (by decide : aut.con [b, a] = 2),
    fun h ↦ (merged_failed_scans aut []).1 h (by decide : aut.con [] = 0)⟩

end AB

end Automaton

end SplitPoints
