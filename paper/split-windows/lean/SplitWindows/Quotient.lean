module

public import Mathlib.Data.Set.Card
public import Mathlib.SetTheory.Cardinal.Finite
public import SplitWindows.Cloud

/-!
# Single occupancy and the six-status key

Sections 5 and 6.1: single occupancy (Invariant 1), the six-status key and its congruence (Lemma 3),
the three-status key (Theorem 3), and the combinatorial content of the decision procedure (Theorem
2): equal keys give the same verdict after every common suffix, and the keys number at most `6 ^ n`
and `3 ^ n`.

The step lemmas are proved for every cloud that satisfies single occupancy and is stepped at a fresh
offset, and the clouds of the model are then one instance.
-/

@[expose] public section

namespace SplitPoints

universe u v w

/-- A family indexed by a finite type takes at most as many values as the type has elements. -/
theorem ncard_range_le_card {ι : Type u} {β : Type v} [Finite ι] (f : ι → β) :
    (Set.range f).ncard ≤ Nat.card ι := by
  rw [← Set.image_univ, ← Set.ncard_univ]
  exact Set.ncard_image_le (Set.toFinite _)

/-- A family indexed by a finite type takes finitely many values. -/
theorem finite_range_of_finite {ι : Type u} {β : Type v} [Finite ι] (f : ι → β) :
    (Set.range f).Finite := by
  rw [← Set.image_univ]
  exact (Set.toFinite _).image f

namespace Automaton

variable {α : Type u} {σ : Type v} {τ : Type w} (A : Automaton α σ τ)

/-! ### What the keys read of a cloud -/

/-- The support of a cloud: the states some pair occupies. -/
def occ (C : Set (σ × Option ℕ)) : Set σ := {q | ∃ ω, (q, ω) ∈ C}

/-- The set `B` of the six-status key: the states carrying `before`. -/
def beforeSet (C : Set (σ × Option ℕ)) : Set σ := {q | (q, none) ∈ C}

/-- The in-window origins a cloud carries at a state. -/
def originsAt (C : Set (σ × Option ℕ)) (q : σ) : Set ℕ := {o | (q, some o) ∈ C}

/-- The states carrying at least one in-window origin. -/
def oneSet (C : Set (σ × Option ℕ)) : Set σ := {q | ∃ o, (q, some o) ∈ C}

/-- The states carrying at least two in-window origins. -/
def twoSet (C : Set (σ × Option ℕ)) : Set σ :=
  {q | ∃ o o', o ≠ o' ∧ (q, some o) ∈ C ∧ (q, some o') ∈ C}

/-- `m(q)`: the number of in-window origins at `q`, saturated at two. -/
noncomputable def count (C : Set (σ × Option ℕ)) (q : σ) : ℕ := min 2 (originsAt C q).ncard

/-- The six-status key `κ(C) = (B, m)`. -/
noncomputable def key (C : Set (σ × Option ℕ)) : Set σ × (σ → ℕ) := (beforeSet C, count C)

/-- The key predicate of Lemma 3 for certification: `B` is empty and the total count is exactly one,
which is one state of count one and every other state of count zero. -/
def KeyCertifies (k : Set σ × (σ → ℕ)) : Prop :=
  k.1 = ∅ ∧ ∃ q, k.2 q = 1 ∧ ∀ q', q' ≠ q → k.2 q' = 0

/-- The blocked states of Section 6.1: those carrying `before` or at least two in-window origins. -/
def blockedSet (C : Set (σ × Option ℕ)) : Set σ := beforeSet C ∪ twoSet C

/-- The single states of Section 6.1: exactly one pair occupies the state, and it carries an
in-window origin. -/
def singleSet (C : Set (σ × Option ℕ)) : Set σ := {q | ∃ o, ∀ ω, (q, ω) ∈ C ↔ ω = some o}

/-- The three-status key `κ₃(C) = (S, B)` of the single and the blocked states. -/
def key₃ (C : Set (σ × Option ℕ)) : Set σ × Set σ := (singleSet C, blockedSet C)

/-- Invariant 1 together with the depth alignment of Lemma 3: an in-window origin occupies at most
one state, and every in-window origin lies below the offset `j` at which the cloud is stepped next.
-/
structure Aligned (C : Set (σ × Option ℕ)) (j : ℕ) : Prop where
  /-- Single occupancy. -/
  single : ∀ {q q' : σ} {o : ℕ}, (q, some o) ∈ C → (q', some o) ∈ C → q = q'
  /-- The offset `j` is fresh. -/
  fresh : ∀ {q : σ} {o : ℕ}, (q, some o) ∈ C → o < j

/-- The live image of `S` under `b`, with the contribution of `q₀` set aside when the rename is in
force. -/
def liveImage (S : Set σ) (b : α) : Set σ :=
  {q' | A.Live q' ∧ ∃ q ∈ S, A.step q b = some q' ∧ ¬ A.Renames q}

/-- The birth place of the fresh origin when the support `S` reads `b`: the state `δ(q₀, b)` when it
is live and either the rename fires, which is `q₀ ∈ S` with `q₀` not re-entrant, or the gate is
open, which is an accepting state in `S`. The set has at most one element. -/
def birth (S : Set σ) (b : α) : Set σ :=
  {r | A.Live r ∧ A.step A.init b = some r ∧
    ((A.init ∈ S ∧ ¬ A.ReEntrant) ∨ ∃ p ∈ S, A.Accepting p)}

/-- The live states that two different states of `S` both move into on `b`. -/
def collide (S : Set σ) (b : α) : Set σ :=
  {q' | A.Live q' ∧ ∃ q₁ ∈ S, ∃ q₂ ∈ S, q₁ ≠ q₂ ∧ A.step q₁ b = some q' ∧ ¬ A.Renames q₁ ∧
    A.step q₂ b = some q' ∧ ¬ A.Renames q₂}

variable {A} {C D : Set (σ × Option ℕ)} {j j' : ℕ}

/-- The support of a cloud is the states carrying `before` together with those carrying an in-window
origin. -/
theorem occ_eq (C : Set (σ × Option ℕ)) : occ C = beforeSet C ∪ oneSet C := by
  ext q
  constructor
  · rintro ⟨ω, h⟩
    cases ω with
    | none => exact Or.inl h
    | some o => exact Or.inr ⟨o, h⟩
  · rintro (h | ⟨o, h⟩)
    · exact ⟨none, h⟩
    · exact ⟨some o, h⟩

/-- Emptiness is read from the support. -/
theorem nonempty_iff_occ : C.Nonempty ↔ (occ C).Nonempty := by
  constructor
  · rintro ⟨⟨q, ω⟩, h⟩
    exact ⟨q, ω, h⟩
  · rintro ⟨q, ω, h⟩
    exact ⟨(q, ω), h⟩

/-- The blocked states of a cloud are occupied. -/
theorem blockedSet_subset_occ (C : Set (σ × Option ℕ)) : blockedSet C ⊆ occ C := by
  rintro q (h | ⟨o, -, -, h, -⟩)
  · exact ⟨none, h⟩
  · exact ⟨some o, h⟩

/-- A state is single when it is occupied and not blocked. -/
theorem singleSet_eq (C : Set (σ × Option ℕ)) : singleSet C = occ C \ blockedSet C := by
  ext q
  constructor
  · rintro ⟨o, ho⟩
    refine ⟨⟨some o, (ho _).2 rfl⟩, ?_⟩
    rintro (h | ⟨o₁, o₂, hne, h₁, h₂⟩)
    · cases (ho _).1 h
    · exact hne (Option.some.inj (((ho _).1 h₁).trans ((ho _).1 h₂).symm))
  · rintro ⟨⟨ω, hω⟩, hnb⟩
    cases ω with
    | none => exact absurd (Or.inl hω) hnb
    | some o =>
      refine ⟨o, fun ω' ↦ ⟨fun h ↦ ?_, fun h ↦ h ▸ hω⟩⟩
      cases ω' with
      | none => exact absurd (Or.inl h) hnb
      | some o' =>
        by_contra hne
        exact hnb (Or.inr ⟨o', o, fun h' ↦ hne (congrArg some h'), h, hω⟩)

/-- The support of a cloud is its single states together with its blocked states. -/
theorem occ_eq_single_union_blocked (C : Set (σ × Option ℕ)) :
    occ C = singleSet C ∪ blockedSet C := by
  rw [singleSet_eq, Set.sdiff_union_of_subset (blockedSet_subset_occ C)]

/-- The three-status key is the support together with the blocked states. -/
theorem key₃_eq_iff : key₃ C = key₃ D ↔ occ C = occ D ∧ blockedSet C = blockedSet D := by
  constructor
  · intro h
    have hS : singleSet C = singleSet D := congrArg Prod.fst h
    have hB : blockedSet C = blockedSet D := congrArg Prod.snd h
    exact ⟨by rw [occ_eq_single_union_blocked, occ_eq_single_union_blocked, hS, hB], hB⟩
  · rintro ⟨ho, hB⟩
    refine Prod.ext ?_ hB
    change singleSet C = singleSet D
    rw [singleSet_eq, singleSet_eq, ho, hB]

/-! ### Counting under single occupancy and freshness -/

/-- In an aligned cloud a state carries finitely many in-window origins. -/
theorem Aligned.finite (hC : Aligned C j) (q : σ) : (originsAt C q).Finite :=
  (Set.finite_lt_nat j).subset fun _ ho ↦ hC.fresh ho

/-- The count `m(q)` is at most two. -/
theorem count_le (C : Set (σ × Option ℕ)) (q : σ) : count C q ≤ 2 := Nat.min_le_left _ _

/-- In an aligned cloud `m(q)` is positive exactly when `q` carries an in-window origin. -/
theorem Aligned.count_pos (hC : Aligned C j) (q : σ) : 0 < count C q ↔ q ∈ oneSet C := by
  have h := Set.ncard_pos (hC.finite q)
  have h' : (originsAt C q).Nonempty ↔ q ∈ oneSet C := Iff.rfl
  rw [← h', ← h]
  unfold count
  omega

/-- In an aligned cloud `m(q) = 2` exactly when `q` carries at least two in-window origins. -/
theorem Aligned.count_eq_two (hC : Aligned C j) (q : σ) : count C q = 2 ↔ q ∈ twoSet C := by
  have h := Set.one_lt_ncard_iff (hC.finite q)
  have h' : (∃ a b, a ∈ originsAt C q ∧ b ∈ originsAt C q ∧ a ≠ b) ↔ q ∈ twoSet C :=
    ⟨fun ⟨a, b, ha, hb, hne⟩ ↦ ⟨a, b, hne, ha, hb⟩, fun ⟨a, b, hne, ha, hb⟩ ↦ ⟨a, b, ha, hb, hne⟩⟩
  rw [← h', ← h]
  unfold count
  omega

/-- The six-status key is the three sets: the states carrying `before`, those carrying an in-window
origin and those carrying two. -/
theorem key_eq_iff (hC : Aligned C j) (hD : Aligned D j') :
    key C = key D ↔ beforeSet C = beforeSet D ∧ oneSet C = oneSet D ∧ twoSet C = twoSet D := by
  constructor
  · intro h
    have hB : beforeSet C = beforeSet D := congrArg Prod.fst h
    have hm : ∀ q, count C q = count D q := fun q ↦ congrFun (congrArg Prod.snd h) q
    refine ⟨hB, ?_, ?_⟩
    · ext q
      rw [← hC.count_pos, ← hD.count_pos, hm]
    · ext q
      rw [← hC.count_eq_two, ← hD.count_eq_two, hm]
  · rintro ⟨hB, h1, h2⟩
    refine Prod.ext hB (funext fun q ↦ ?_)
    have a : 0 < count C q ↔ 0 < count D q := by rw [hC.count_pos, hD.count_pos, h1]
    have b : count C q = 2 ↔ count D q = 2 := by rw [hC.count_eq_two, hD.count_eq_two, h2]
    have := count_le C q
    have := count_le D q
    change count C q = count D q
    omega

/-- The six-status key refines the three-status key. -/
theorem key₃_eq_of_key_eq (hC : Aligned C j) (hD : Aligned D j') (h : key C = key D) :
    key₃ C = key₃ D := by
  obtain ⟨hB, h1, h2⟩ := (key_eq_iff hC hD).1 h
  exact key₃_eq_iff.2 ⟨by rw [occ_eq, occ_eq, hB, h1], by rw [blockedSet, blockedSet, hB, h2]⟩

/-- Unanimity on an in-window origin, read from the three sets. -/
theorem Aligned.unanimous_iff (hC : Aligned C j) :
    (C.Nonempty ∧ ∃ o, o < j ∧ ∀ p ∈ C, p.2 = some o) ↔
      beforeSet C = ∅ ∧ twoSet C = ∅ ∧ ∃ q, oneSet C = {q} := by
  constructor
  · rintro ⟨⟨⟨q, ω⟩, hq⟩, o, -, hall⟩
    have hω : ω = some o := hall _ hq
    subst hω
    refine ⟨Set.eq_empty_iff_forall_notMem.2 fun r hr ↦
      ?_, Set.eq_empty_iff_forall_notMem.2 ?_, q, ?_⟩
    · have h := hall _ hr
      cases h
    · rintro r ⟨o₁, o₂, hne, h₁, h₂⟩
      exact hne (Option.some.inj ((hall _ h₁).trans (hall _ h₂).symm))
    · ext r
      rw [Set.mem_singleton_iff]
      constructor
      · rintro ⟨o', h⟩
        have ho' : o' = o := Option.some.inj (hall _ h)
        subst ho'
        exact hC.single h hq
      · rintro rfl
        exact ⟨o, hq⟩
  · rintro ⟨hB, h2, q, h1⟩
    have hq : q ∈ oneSet C := by
      rw [h1]
      rfl
    obtain ⟨o, ho⟩ := hq
    refine ⟨⟨_, ho⟩, o, hC.fresh ho, ?_⟩
    rintro ⟨r, ω⟩ hp
    cases ω with
    | none =>
      have hr : r ∈ beforeSet C := hp
      rw [hB] at hr
      exact absurd hr (Set.notMem_empty r)
    | some o' =>
      have hr : r ∈ oneSet C := ⟨o', hp⟩
      rw [h1, Set.mem_singleton_iff] at hr
      subst hr
      by_contra hne
      have h : r ∈ twoSet C := ⟨o', o, fun h ↦ hne (congrArg some h), hp, ho⟩
      rw [h2] at h
      exact h

/-- The key predicate of Lemma 3, read from the three sets. -/
theorem Aligned.keyCertifies_iff (hC : Aligned C j) :
    KeyCertifies (key C) ↔ beforeSet C = ∅ ∧ twoSet C = ∅ ∧ ∃ q, oneSet C = {q} := by
  constructor
  · rintro ⟨hB, q, hq, hrest⟩
    have hq' : count C q = 1 := hq
    refine ⟨hB, Set.eq_empty_iff_forall_notMem.2 fun r hr ↦ ?_, q, ?_⟩
    · have h2 := (hC.count_eq_two r).2 hr
      by_cases hrq : r = q
      · subst hrq
        omega
      · have h0 : count C r = 0 := hrest r hrq
        omega
    · ext r
      rw [Set.mem_singleton_iff, ← hC.count_pos]
      constructor
      · intro hpos
        by_contra hne
        have h0 : count C r = 0 := hrest r hne
        omega
      · rintro rfl
        omega
  · rintro ⟨hB, h2, q, h1⟩
    refine ⟨hB, q, ?_, fun r hr ↦ ?_⟩
    · have hp : 0 < count C q := (hC.count_pos q).2 (by rw [h1]; rfl)
      have hn : count C q ≠ 2 := fun h ↦ by
        have h' := (hC.count_eq_two q).1 h
        rw [h2] at h'
        exact h'
      have := count_le C q
      change count C q = 1
      omega
    · have hn : ¬ 0 < count C r := fun h ↦ by
        have h' := (hC.count_pos r).1 h
        rw [h1] at h'
        exact hr h'
      change count C r = 0
      omega

/-- The three-status reading of the same three sets: no blocked state and exactly one single state.
-/
theorem blocked_single_iff :
    (blockedSet C = ∅ ∧ ∃ q, singleSet C = {q}) ↔
      beforeSet C = ∅ ∧ twoSet C = ∅ ∧ ∃ q, oneSet C = {q} := by
  constructor
  · rintro ⟨hb, q, hs⟩
    obtain ⟨hB, h2⟩ := Set.union_empty_iff.1 hb
    refine ⟨hB, h2, q, ?_⟩
    rw [← hs, singleSet_eq, occ_eq, hb, hB, Set.empty_union, Set.sdiff_empty]
  · rintro ⟨hB, h2, q, h1⟩
    have hb : blockedSet C = ∅ := by rw [blockedSet, hB, h2, Set.union_empty]
    refine ⟨hb, q, ?_⟩
    rw [singleSet_eq, occ_eq, hb, hB, Set.empty_union, Set.sdiff_empty, h1]

/-! ### One step, read through the sets -/

/-- The live image is monotone in the set it is taken of. -/
theorem liveImage_mono {S S' : Set σ} (h : S ⊆ S') (b : α) : A.liveImage S b ⊆ A.liveImage S' b :=
  fun _ ⟨hl, q, hq, hs⟩ ↦ ⟨hl, q, h hq, hs⟩

/-- The states that two states of `S` both move into on `b` are monotone in `S`. -/
theorem collide_mono {S S' : Set σ} (h : S ⊆ S') (b : α) : A.collide S b ⊆ A.collide S' b :=
  fun _ ⟨hl, q₁, h₁, q₂, h₂, hs⟩ ↦ ⟨hl, q₁, h h₁, q₂, h h₂, hs⟩

/-- The acceptance gate reads only which occupied states accept. -/
theorem gate_iff : A.Gate C ↔ ∃ p ∈ occ C, A.Accepting p := by
  constructor
  · rintro ⟨⟨q, ω⟩, h, ha⟩
    exact ⟨q, ⟨ω, h⟩, ha⟩
  · rintro ⟨q, ⟨ω, h⟩, ha⟩
    exact ⟨(q, ω), h, ha⟩

/-- A state carries `before` after a step exactly when it is in the live image of the states
carrying `before` before it. -/
theorem mem_cloudStep_none {b : α} {q' : σ} :
    (q', none) ∈ A.cloudStep C b j ↔ q' ∈ A.liveImage (beforeSet C) b := by
  rw [mem_cloudStep]
  constructor
  · rintro (⟨q, ω, hmem, hstep, hl, ⟨-, h⟩ | ⟨hnr, h⟩⟩ | ⟨-, -, -, h⟩)
    · cases h
    · have hω : ω = none := h.symm
      subst hω
      exact ⟨hl, q, hmem, hstep, hnr⟩
    · cases h
  · rintro ⟨hl, q, hmem, hstep, hnr⟩
    exact Or.inl ⟨q, none, hmem, hstep, hl, Or.inr ⟨hnr, rfl⟩⟩

/-- A pair with an in-window origin either moved with its origin or carries the fresh origin at its
birth place. The seed and the rename propose the same pair. -/
theorem mem_cloudStep_some {b : α} {q' : σ} {o : ℕ} :
    (q', some o) ∈ A.cloudStep C b j ↔
      (A.Live q' ∧ ∃ q, (q, some o) ∈ C ∧ A.step q b = some q' ∧ ¬ A.Renames q) ∨
        (o = j ∧ q' ∈ A.birth (occ C) b) := by
  rw [mem_cloudStep]
  constructor
  · rintro (⟨q, ω, hmem, hstep, hl, ⟨⟨hqi, hnre⟩, h⟩ | ⟨hnr, h⟩⟩ | ⟨hg, hstep, hl, h⟩)
    · subst hqi
      exact Or.inr ⟨Option.some.inj h, hl, hstep, Or.inl ⟨⟨ω, hmem⟩, hnre⟩⟩
    · have hω : ω = some o := h.symm
      subst hω
      exact Or.inl ⟨hl, q, hmem, hstep, hnr⟩
    · exact Or.inr ⟨Option.some.inj h, hl, hstep, Or.inr (gate_iff.1 hg)⟩
  · rintro (⟨hl, q, hmem, hstep, hnr⟩ | ⟨ho, hl, hstep, ⟨⟨ω, hmem⟩, hnre⟩ | hacc⟩)
    · exact Or.inl ⟨q, some o, hmem, hstep, hl, Or.inr ⟨hnr, rfl⟩⟩
    · exact Or.inl ⟨A.init, ω, hmem, hstep, hl, Or.inl ⟨⟨rfl, hnre⟩, congrArg some ho⟩⟩
    · exact Or.inr ⟨gate_iff.2 hacc, hstep, hl, congrArg some ho⟩

/-- The new `before` support is the live image of the old one. -/
theorem beforeSet_cloudStep (C : Set (σ × Option ℕ)) (b : α) (j : ℕ) :
    beforeSet (A.cloudStep C b j) = A.liveImage (beforeSet C) b :=
  Set.ext fun _ ↦ mem_cloudStep_none

/-- The new states carrying an in-window origin are the live image of the old ones together with the
birth place of the fresh origin. -/
theorem oneSet_cloudStep (C : Set (σ × Option ℕ)) (b : α) (j : ℕ) :
    oneSet (A.cloudStep C b j) = A.liveImage (oneSet C) b ∪ A.birth (occ C) b := by
  ext q'
  constructor
  · rintro ⟨o, h⟩
    rcases mem_cloudStep_some.1 h with ⟨hl, q, hq, hs⟩ | ⟨-, hb⟩
    · exact Or.inl ⟨hl, q, ⟨o, hq⟩, hs⟩
    · exact Or.inr hb
  · rintro (⟨hl, q, ⟨o, hq⟩, hs⟩ | hb)
    · exact ⟨o, mem_cloudStep_some.2 (Or.inl ⟨hl, q, hq, hs⟩)⟩
    · exact ⟨j, mem_cloudStep_some.2 (Or.inr ⟨rfl, hb⟩)⟩

/-- The new support is the live image of the old one together with the birth place of the fresh
origin. -/
theorem occ_cloudStep (C : Set (σ × Option ℕ)) (b : α) (j : ℕ) :
    occ (A.cloudStep C b j) = A.liveImage (occ C) b ∪ A.birth (occ C) b := by
  rw [occ_eq, beforeSet_cloudStep, oneSet_cloudStep, ← Set.union_assoc]
  congr 1
  ext q'
  constructor
  · rintro (h | h)
    · exact liveImage_mono (show beforeSet C ⊆ occ C from fun q hq ↦ ⟨none, hq⟩) b h
    · exact liveImage_mono (show oneSet C ⊆ occ C from fun q ⟨o, hq⟩ ↦ ⟨some o, hq⟩) b h
  · rintro ⟨hl, q, ⟨ω, hq⟩, hs⟩
    cases ω with
    | none => exact Or.inl ⟨hl, q, hq, hs⟩
    | some o => exact Or.inr ⟨hl, q, ⟨o, hq⟩, hs⟩

/-- Two origins meet at a successor state when they move together from one state, when they arrive
from two states, which makes them distinct by single occupancy, or when one arrives at the birth
place of the fresh origin, which is distinct from it by freshness. -/
theorem Aligned.twoSet_cloudStep (hC : Aligned C j) (b : α) :
    twoSet (A.cloudStep C b j) =
      A.liveImage (twoSet C) b ∪ A.collide (oneSet C) b ∪
        (A.birth (occ C) b ∩ A.liveImage (oneSet C) b) := by
  ext q'
  constructor
  · rintro ⟨o, o', hne, h, h'⟩
    rcases mem_cloudStep_some.1 h with ⟨hl, q₁, hq₁, hs₁, hr₁⟩ | ⟨ho, hb⟩ <;>
      rcases mem_cloudStep_some.1 h' with ⟨hl', q₂, hq₂, hs₂, hr₂⟩ | ⟨ho', hb'⟩
    · by_cases hq : q₁ = q₂
      · subst hq
        exact Or.inl (Or.inl ⟨hl, q₁, ⟨o, o', hne, hq₁, hq₂⟩, hs₁, hr₁⟩)
      · exact Or.inl (Or.inr ⟨hl, q₁, ⟨o, hq₁⟩, q₂, ⟨o', hq₂⟩, hq, hs₁, hr₁, hs₂, hr₂⟩)
    · exact Or.inr ⟨hb', hl, q₁, ⟨o, hq₁⟩, hs₁, hr₁⟩
    · exact Or.inr ⟨hb, hl', q₂, ⟨o', hq₂⟩, hs₂, hr₂⟩
    · exact absurd (ho.trans ho'.symm) hne
  · rintro ((⟨hl, q, ⟨o, o', hne, hq, hq'⟩, hs⟩ |
      ⟨hl, q₁, ⟨o₁, hq₁⟩, q₂, ⟨o₂, hq₂⟩, hne, hs₁, hr₁, hs₂, hr₂⟩) |
      ⟨hb, hl, q, ⟨o, hq⟩, hs⟩)
    · exact ⟨o, o', hne, mem_cloudStep_some.2 (Or.inl ⟨hl, q, hq, hs⟩),
        mem_cloudStep_some.2 (Or.inl ⟨hl, q, hq', hs⟩)⟩
    · refine ⟨o₁, o₂, fun h ↦ hne ?_, mem_cloudStep_some.2 (Or.inl ⟨hl, q₁, hq₁, hs₁, hr₁⟩),
        mem_cloudStep_some.2 (Or.inl ⟨hl, q₂, hq₂, hs₂, hr₂⟩)⟩
      subst h
      exact hC.single hq₁ hq₂
    · exact ⟨o, j, Nat.ne_of_lt (hC.fresh hq), mem_cloudStep_some.2 (Or.inl ⟨hl, q, hq, hs⟩),
        mem_cloudStep_some.2 (Or.inr ⟨rfl, hb⟩)⟩

/-- A successor state is blocked when a blocked state moves into it, when two occupied states do, or
when an occupied state moves into the birth place of the fresh origin. -/
theorem Aligned.blockedSet_cloudStep (hC : Aligned C j) (b : α) :
    blockedSet (A.cloudStep C b j) =
      A.liveImage (blockedSet C) b ∪ A.collide (occ C) b ∪
        (A.birth (occ C) b ∩ A.liveImage (occ C) b) := by
  have h1 : oneSet C ⊆ occ C := fun q ⟨o, hq⟩ ↦ ⟨some o, hq⟩
  rw [blockedSet, beforeSet_cloudStep, hC.twoSet_cloudStep]
  ext q'
  constructor
  · rintro (hB | ((h2 | hc) | ⟨hb, h⟩))
    · exact Or.inl (Or.inl (liveImage_mono Set.subset_union_left b hB))
    · exact Or.inl (Or.inl (liveImage_mono Set.subset_union_right b h2))
    · exact Or.inl (Or.inr (collide_mono h1 b hc))
    · exact Or.inr ⟨hb, liveImage_mono h1 b h⟩
  · rintro ((⟨hl, q, hq | hq, hs⟩ | ⟨hl, q₁, ⟨ω₁, h₁⟩, q₂, ⟨ω₂, h₂⟩, hne, hs₁, hr₁, hs₂, hr₂⟩) |
      ⟨hb, hl, q, ⟨ω, hq⟩, hs⟩)
    · exact Or.inl ⟨hl, q, hq, hs⟩
    · exact Or.inr (Or.inl (Or.inl ⟨hl, q, hq, hs⟩))
    · cases ω₁ with
      | none => exact Or.inl ⟨hl, q₁, h₁, hs₁, hr₁⟩
      | some o₁ =>
        cases ω₂ with
        | none => exact Or.inl ⟨hl, q₂, h₂, hs₂, hr₂⟩
        | some o₂ =>
          exact Or.inr (Or.inl (Or.inr ⟨hl, q₁, ⟨o₁, h₁⟩, q₂, ⟨o₂, h₂⟩, hne, hs₁, hr₁, hs₂, hr₂⟩))
    · cases ω with
      | none => exact Or.inl ⟨hl, q, hq, hs⟩
      | some o => exact Or.inr (Or.inr ⟨hb, hl, q, ⟨o, hq⟩, hs⟩)

/-- Single occupancy and freshness survive a step at a fresh offset. When the seed and the rename
both propose the fresh origin they propose one pair. -/
theorem Aligned.step (hC : Aligned C j) (b : α) : Aligned (A.cloudStep C b j) (j + 1) := by
  constructor
  · intro q₁ q₂ o h₁ h₂
    rcases mem_cloudStep_some.1 h₁ with ⟨-, p₁, hp₁, hs₁, -⟩ | ⟨ho, -, hs₁, -⟩ <;>
      rcases mem_cloudStep_some.1 h₂ with ⟨-, p₂, hp₂, hs₂, -⟩ | ⟨ho', -, hs₂, -⟩
    · have hp : p₁ = p₂ := hC.single hp₁ hp₂
      subst hp
      exact Option.some.inj (hs₁.symm.trans hs₂)
    · exact absurd (hC.fresh hp₁) (by omega)
    · exact absurd (hC.fresh hp₂) (by omega)
    · exact Option.some.inj (hs₁.symm.trans hs₂)
  · intro q o h
    rcases mem_cloudStep_some.1 h with ⟨-, p, hp, -⟩ | ⟨ho, -⟩
    · exact Nat.lt_succ_of_lt (hC.fresh hp)
    · omega

/-! ### The congruences, for clouds stepped at fresh offsets -/

/-- Lemma 3, successor-key equality: for clouds with single occupancy it is enough that the inserted
offsets be fresh. -/
theorem key_cloudStep_congr (hC : Aligned C j) (hD : Aligned D j') (h : key C = key D) (b : α) :
    key (A.cloudStep C b j) = key (A.cloudStep D b j') := by
  obtain ⟨hB, h1, h2⟩ := (key_eq_iff hC hD).1 h
  have ho : occ C = occ D := by rw [occ_eq, occ_eq, hB, h1]
  refine (key_eq_iff (hC.step b) (hD.step b)).2 ⟨?_, ?_, ?_⟩
  · rw [beforeSet_cloudStep, beforeSet_cloudStep, hB]
  · rw [oneSet_cloudStep, oneSet_cloudStep, h1, ho]
  · rw [hC.twoSet_cloudStep, hD.twoSet_cloudStep, h1, h2, ho]

/-- Theorem 3, successor-key equality for the three-status key. -/
theorem key₃_cloudStep_congr (hC : Aligned C j) (hD : Aligned D j') (h : key₃ C = key₃ D) (b : α) :
    key₃ (A.cloudStep C b j) = key₃ (A.cloudStep D b j') := by
  obtain ⟨ho, hb⟩ := key₃_eq_iff.1 h
  refine key₃_eq_iff.2 ⟨?_, ?_⟩
  · rw [occ_cloudStep, occ_cloudStep, ho]
  · rw [hC.blockedSet_cloudStep, hD.blockedSet_cloudStep, ho, hb]

/-- Emptiness is read from the three-status key, hence from the six-status key too. -/
theorem nonempty_congr (h : key₃ C = key₃ D) : C.Nonempty ↔ D.Nonempty := by
  rw [nonempty_iff_occ, nonempty_iff_occ, (key₃_eq_iff.1 h).1]

/-! ### The clouds of the model -/

/-- Invariant 1 (Single occupancy): in every cloud of the model an in-window origin occupies at most
one state. -/
theorem single_occupancy {W : List α} {q q' : σ} {o : ℕ} (h : (q, some o) ∈ A.cloud W)
    (h' : (q', some o) ∈ A.cloud W) : q = q' :=
  Option.some.inj ((mem_cloud_some.1 h).2.1.run.symm.trans (mem_cloud_some.1 h').2.1.run)

/-- The cloud after `W` has single occupancy and its origins lie below `|W|`, the offset of the next
step. -/
theorem aligned_cloud (W : List α) : Aligned (A.cloud W) W.length :=
  ⟨single_occupancy, origin_lt_of_mem_cloud⟩

/-- The model certifies `W` at some origin exactly when, in the cloud after `W`, no state carries
`before`, none carries two in-window origins, and exactly one state carries an in-window origin. -/
theorem exists_modelCertifies_iff_sets (W : List α) :
    (∃ o, A.ModelCertifies W o) ↔
      beforeSet (A.cloud W) = ∅ ∧ twoSet (A.cloud W) = ∅ ∧ ∃ q, oneSet (A.cloud W) = {q} := by
  rw [← (aligned_cloud W).unanimous_iff]
  constructor
  · rintro ⟨o, hne, ho, hall⟩
    exact ⟨hne, o, ho, hall⟩
  · rintro ⟨hne, o, ho, hall⟩
    exact ⟨o, hne, ho, hall⟩

/-- Lemma 3, the verdict: the model certifies the full window exactly when its key has `B` empty and
total count one. -/
theorem exists_modelCertifies_iff_key (W : List α) :
    (∃ o, A.ModelCertifies W o) ↔ KeyCertifies (key (A.cloud W)) := by
  rw [exists_modelCertifies_iff_sets, (aligned_cloud W).keyCertifies_iff]

/-- Theorem 3, the verdict: a reachable cloud is certified exactly when `B = ∅` and `|S| = 1`. -/
theorem exists_modelCertifies_iff_key₃ (W : List α) :
    (∃ o, A.ModelCertifies W o) ↔ (key₃ (A.cloud W)).2 = ∅ ∧ ∃ q, (key₃ (A.cloud W)).1 = {q} := by
  rw [exists_modelCertifies_iff_sets]
  exact blocked_single_iff.symm

/-- Lemma 3 (Congruence, depth-aligned). If the clouds after `u` and `v` have the same key then, for
every byte, the successors are both empty or both non-empty, their keys agree and the certification
verdict agrees. -/
theorem congruence {u v : List α} (h : key (A.cloud u) = key (A.cloud v)) (b : α) :
    ((A.cloud (u ++ [b])).Nonempty ↔ (A.cloud (v ++ [b])).Nonempty) ∧
      key (A.cloud (u ++ [b])) = key (A.cloud (v ++ [b])) ∧
      ((∃ o, A.ModelCertifies (u ++ [b]) o) ↔ ∃ o, A.ModelCertifies (v ++ [b]) o) := by
  have hk : key (A.cloud (u ++ [b])) = key (A.cloud (v ++ [b])) := by
    rw [cloud_snoc, cloud_snoc]
    exact key_cloudStep_congr (aligned_cloud u) (aligned_cloud v) h b
  refine ⟨nonempty_congr (key₃_eq_of_key_eq (aligned_cloud _) (aligned_cloud _) hk), hk, ?_⟩
  rw [exists_modelCertifies_iff_key, exists_modelCertifies_iff_key, hk]

/-- Lemma 3 inducts over every common suffix: equal keys stay equal. -/
theorem key_append_congr {u v : List α} (h : key (A.cloud u) = key (A.cloud v)) (z : List α) :
    key (A.cloud (u ++ z)) = key (A.cloud (v ++ z)) := by
  induction z generalizing u v with
  | nil => simpa using h
  | cons b z ih => simpa using ih (congruence h b).2.1

/-- The correctness of deduplicating on keys (Theorem 2): windows with equal keys have the same
certifying continuations, of the same lengths. -/
theorem congruence_append {u v : List α} (h : key (A.cloud u) = key (A.cloud v)) (z : List α) :
    (∃ o, A.ModelCertifies (u ++ z) o) ↔ ∃ o, A.ModelCertifies (v ++ z) o := by
  rw [exists_modelCertifies_iff_key, exists_modelCertifies_iff_key, key_append_congr h z]

/-- Theorem 3 (Three-status quotient), the congruence. If the clouds after `u` and `v` have the same
three-status key then, for every byte, the successors are both empty or both non-empty, their
three-status keys agree and the certification verdict agrees. -/
theorem congruence₃ {u v : List α} (h : key₃ (A.cloud u) = key₃ (A.cloud v)) (b : α) :
    ((A.cloud (u ++ [b])).Nonempty ↔ (A.cloud (v ++ [b])).Nonempty) ∧
      key₃ (A.cloud (u ++ [b])) = key₃ (A.cloud (v ++ [b])) ∧
      ((∃ o, A.ModelCertifies (u ++ [b]) o) ↔ ∃ o, A.ModelCertifies (v ++ [b]) o) := by
  have hk : key₃ (A.cloud (u ++ [b])) = key₃ (A.cloud (v ++ [b])) := by
    rw [cloud_snoc, cloud_snoc]
    exact key₃_cloudStep_congr (aligned_cloud u) (aligned_cloud v) h b
  refine ⟨nonempty_congr hk, hk, ?_⟩
  rw [exists_modelCertifies_iff_key₃, exists_modelCertifies_iff_key₃, hk]

/-- Theorem 3 inducts over every common suffix: equal three-status keys stay equal. -/
theorem key₃_append_congr {u v : List α} (h : key₃ (A.cloud u) = key₃ (A.cloud v)) (z : List α) :
    key₃ (A.cloud (u ++ z)) = key₃ (A.cloud (v ++ z)) := by
  induction z generalizing u v with
  | nil => simpa using h
  | cons b z ih => simpa using ih (congruence₃ h b).2.1

/-- The correctness of deduplicating on three-status keys: windows with equal keys have the same
certifying continuations, of the same lengths. -/
theorem congruence₃_append {u v : List α} (h : key₃ (A.cloud u) = key₃ (A.cloud v)) (z : List α) :
    (∃ o, A.ModelCertifies (u ++ z) o) ↔ ∃ o, A.ModelCertifies (v ++ z) o := by
  rw [exists_modelCertifies_iff_key₃, exists_modelCertifies_iff_key₃, key₃_append_congr h z]

/-! ### The key spaces -/

/-- The support of every cloud of the model consists of live states. -/
theorem occ_cloud_subset (W : List α) : occ (A.cloud W) ⊆ {q | A.Live q} :=
  fun _ ⟨_, hq⟩ ↦ live_of_mem_cloud hq

/-- Theorem 2, the key space: each live state contributes a factor of `2 * 3`, so the clouds of the
model have at most `6 ^ n` keys, `n` the number of live states. -/
theorem ncard_keys_le [Finite σ] :
    (Set.range fun W : List α ↦ key (A.cloud W)).ncard ≤ 6 ^ {q | A.Live q}.ncard := by
  classical
  let L : Set σ := {q | A.Live q}
  let g : (L → Bool × Fin 3) → Set σ × (σ → ℕ) := fun f ↦
    ({q | ∃ h : q ∈ L, (f ⟨q, h⟩).1 = true}, fun q ↦ if h : q ∈ L then ((f ⟨q, h⟩).2 : ℕ) else 0)
  have hsub : (Set.range fun W : List α ↦ key (A.cloud W)) ⊆ Set.range g := by
    rintro _ ⟨W, rfl⟩
    refine ⟨fun q ↦ (decide (q.1 ∈ beforeSet (A.cloud W)),
      ⟨count (A.cloud W) q.1, Nat.lt_succ_of_le (count_le _ _)⟩), Prod.ext ?_ (funext fun q ↦ ?_)⟩
    · ext q
      constructor
      · rintro ⟨_, hq⟩
        exact of_decide_eq_true hq
      · intro hq
        exact ⟨live_of_mem_cloud hq, decide_eq_true hq⟩
    · by_cases h : q ∈ L
      · exact dite_eq_left h
      · have hempty : originsAt (A.cloud W) q = ∅ :=
          Set.eq_empty_iff_forall_notMem.2 fun o ho ↦ h (live_of_mem_cloud ho)
        have h0 : count (A.cloud W) q = 0 := by rw [count, hempty, Set.ncard_empty, Nat.min_zero]
        exact (dite_eq_right h).trans h0.symm
  calc (Set.range fun W : List α ↦ key (A.cloud W)).ncard
      ≤ (Set.range g).ncard := Set.ncard_le_ncard hsub (finite_range_of_finite g)
    _ ≤ Nat.card (L → Bool × Fin 3) := ncard_range_le_card g
    _ = 6 ^ L.ncard := by
      rw [Nat.card_fun, Nat.card_prod, Nat.card_eq_fintype_card,
        Nat.card_eq_fintype_card, Fintype.card_bool,
        Fintype.card_fin, Nat.card_coe_set_eq]

/-- Theorem 3, the key space: three statuses per live state, so the clouds of the model have at most
`3 ^ n` three-status keys. -/
theorem ncard_keys₃_le [Finite σ] :
    (Set.range fun W : List α ↦ key₃ (A.cloud W)).ncard ≤ 3 ^ {q | A.Live q}.ncard := by
  classical
  let L : Set σ := {q | A.Live q}
  let g : (L → Fin 3) → Set σ × Set σ := fun f ↦
    ({q | ∃ h : q ∈ L, f ⟨q, h⟩ = 1}, {q | ∃ h : q ∈ L, f ⟨q, h⟩ = 2})
  have hsub : (Set.range fun W : List α ↦ key₃ (A.cloud W)) ⊆ Set.range g := by
    rintro _ ⟨W, rfl⟩
    let f : L → Fin 3 := fun q ↦
      if q.1 ∈ singleSet (A.cloud W) then 1 else if q.1 ∈ blockedSet (A.cloud W) then 2 else 0
    have hf₁ : ∀ (q : σ) (h : q ∈ L), f ⟨q, h⟩ = 1 ↔ q ∈ singleSet (A.cloud W) := by
      intro q h
      change (if q ∈ singleSet (A.cloud W) then (1 : Fin 3) else
        if q ∈ blockedSet (A.cloud W) then 2 else 0) = 1 ↔ _
      by_cases hs : q ∈ singleSet (A.cloud W)
      · rw [ite_eq_left hs]
        exact iff_of_true rfl hs
      · rw [ite_eq_right hs]
        by_cases hb : q ∈ blockedSet (A.cloud W)
        · rw [ite_eq_left hb]
          exact iff_of_false (by decide) hs
        · rw [ite_eq_right hb]
          exact iff_of_false (by decide) hs
    have hf₂ : ∀ (q : σ) (h : q ∈ L), f ⟨q, h⟩ = 2 ↔ q ∈ blockedSet (A.cloud W) := by
      intro q h
      change (if q ∈ singleSet (A.cloud W) then (1 : Fin 3) else
        if q ∈ blockedSet (A.cloud W) then 2 else 0) = 2 ↔ _
      by_cases hs : q ∈ singleSet (A.cloud W)
      · rw [ite_eq_left hs]
        rw [singleSet_eq] at hs
        exact iff_of_false (by decide) hs.2
      · rw [ite_eq_right hs]
        by_cases hb : q ∈ blockedSet (A.cloud W)
        · rw [ite_eq_left hb]
          exact iff_of_true rfl hb
        · rw [ite_eq_right hb]
          exact iff_of_false (by decide) hb
    refine ⟨f, Prod.ext (Set.ext fun q ↦ ?_) (Set.ext fun q ↦ ?_)⟩
    · constructor
      · rintro ⟨h, hq⟩
        exact (hf₁ q h).1 hq
      · intro hq
        have hocc : q ∈ occ (A.cloud W) := by
          have hq' : q ∈ singleSet (A.cloud W) := hq
          rw [singleSet_eq] at hq'
          exact hq'.1
        exact ⟨occ_cloud_subset W hocc, (hf₁ q _).2 hq⟩
    · constructor
      · rintro ⟨h, hq⟩
        exact (hf₂ q h).1 hq
      · intro hq
        exact ⟨occ_cloud_subset W (blockedSet_subset_occ _ hq), (hf₂ q _).2 hq⟩
  calc (Set.range fun W : List α ↦ key₃ (A.cloud W)).ncard
      ≤ (Set.range g).ncard := Set.ncard_le_ncard hsub (finite_range_of_finite g)
    _ ≤ Nat.card (L → Fin 3) := ncard_range_le_card g
    _ = 3 ^ L.ncard := by
      rw [Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_coe_set_eq]

end Automaton

end SplitPoints
