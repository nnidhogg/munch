module

public import Mathlib.Data.Fintype.Card
public import SplitPoints.Examples

/-!
# The derivation of Section 4.1

The derivation of Section 4.1: `Q⁺` computed in two sweeps over a finite automaton, and the
certificate decided from the two marks. The sweeps are stated as passes repeated `|Q|` times; no
cost bound is claimed.
-/

@[expose] public section

namespace SplitPoints

namespace Automaton

universe u v w

variable {α : Type u} {σ : Type v} {τ : Type w}

/-- A map on finite sets that only adds elements is stationary after `|Q|` passes. -/
theorem iterate_card_fixed [Fintype σ] {f : Finset σ → Finset σ} (hf : ∀ S, S ⊆ f S)
    (S : Finset σ) : f (f^[Fintype.card σ] S) = f^[Fintype.card σ] S := by
  classical
  have key : ∀ n, f (f^[n] S) = f^[n] S ∨ n + 1 ≤ (f (f^[n] S)).card := by
    intro n
    induction n with
    | zero =>
      by_cases h : f S = S
      · exact Or.inl h
      · right
        have : S ⊂ f S := Finset.ssubset_iff_subset_ne.2 ⟨hf S, fun e ↦ h e.symm⟩
        have := Finset.card_lt_card this
        simp only [Function.iterate_zero, id_eq]
        omega
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with ih | ih
      · left
        rw [ih, ih]
      · by_cases h : f (f (f^[n] S)) = f (f^[n] S)
        · exact Or.inl h
        · right
          have : f (f^[n] S) ⊂ f (f (f^[n] S)) :=
            Finset.ssubset_iff_subset_ne.2 ⟨hf _, fun e ↦ h e.symm⟩
          have := Finset.card_lt_card this
          omega
  rcases key (Fintype.card σ) with h | h
  · exact h
  · have := Finset.card_le_univ (f (f^[Fintype.card σ] S))
    omega

/-- A map on finite sets that only adds elements keeps every element of `S` in each of its iterates
on `S`. -/
theorem subset_iterate {f : Finset σ → Finset σ} (hf : ∀ S, S ⊆ f S) (S : Finset σ) (n : ℕ) :
    S ⊆ f^[n] S := by
  induction n with
  | zero => exact Finset.Subset.refl S
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (hf _)

/-- A property preserved by `f` holds of every iterate of `f` on a value that has it. -/
theorem iterate_invariant {β : Type*} {f : β → β} {P : β → Prop} (hP : ∀ S, P S → P (f S)) {S : β}
    (h : P S) (n : ℕ) :
    P (f^[n] S) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact hP _ ih

variable (A : Automaton α σ τ) [Fintype α] [Fintype σ] [DecidableEq σ]

/-- One pass of the forward sweep: mark every target of a transition out of a marked state. -/
def forwardPass (S : Finset σ) : Finset σ :=
  S ∪ Finset.univ.filter fun q' ↦ ∃ q ∈ S, ∃ a, A.step q a = some q'

/-- One pass of the reverse sweep: mark every source of a transition into a marked state. -/
def reversePass (S : Finset σ) : Finset σ :=
  S ∪ Finset.univ.filter fun q ↦ ∃ a, ∃ q' ∈ S, A.step q a = some q'

/-- The forward sweep from `q₀`. -/
def reachMarks : Finset σ := A.forwardPass^[Fintype.card σ] {A.init}

/-- The reverse sweep from the accepting states. -/
def coMarks : Finset σ :=
  A.reversePass^[Fintype.card σ] (Finset.univ.filter fun q ↦ (A.accept q).isSome)

/-- The states carrying both marks. -/
def liveMarks : Finset σ := A.reachMarks ∩ A.coMarks

/-- The certificate sweep: Definition 2 read over the marked states, skipping every unmarked source
and every transition whose target is unmarked, with re-entrancy tested as an incoming transition. -/
def Certifies (b : α) : Prop :=
  (∀ q ∈ A.liveMarks, ∀ q' ∈ A.liveMarks, A.step q b = some q' → q = A.init) ∧
    ((∃ q' ∈ A.liveMarks, A.step A.init b = some q') →
      ¬ ∃ q ∈ A.liveMarks, ∃ a, A.step q a = some A.init ∧ A.init ∈ A.liveMarks)

/-- The set an implementation reports: the certificate intersected with the initial state's live
transitions. -/
def Reports (b : α) : Prop := A.Certifies b ∧ ∃ q' ∈ A.liveMarks, A.step A.init b = some q'

/-- Whether the certificate sweep certifies `b` is decidable. -/
instance (b : α) : Decidable (A.Certifies b) := by
  unfold Certifies
  infer_instance

/-- Whether an implementation reports `b` is decidable. -/
instance (b : α) : Decidable (A.Reports b) := by
  unfold Reports
  infer_instance

variable {A}

/-- The forward sweep marks exactly the reachable states. -/
theorem mem_reachMarks {q : σ} : q ∈ A.reachMarks ↔ A.Reachable q := by
  have hf : ∀ S : Finset σ, S ⊆ A.forwardPass S := fun S ↦ Finset.subset_union_left
  constructor
  · intro h
    refine iterate_invariant (P := fun S : Finset σ ↦ ∀ q ∈ S, A.Reachable q)
      (f := A.forwardPass) ?_ ?_ _ q h
    · intro S hS q hq
      rcases Finset.mem_union.1 hq with hq | hq
      · exact hS q hq
      · obtain ⟨p, hp, a, hstep⟩ := (Finset.mem_filter.1 hq).2
        exact (hS p hp).step hstep
    · intro q hq
      rw [Finset.mem_singleton.1 hq]
      exact A.reachable_init
  · intro h
    refine Reachable.of_closed (R := fun q ↦ q ∈ A.reachMarks) ?_ ?_ h
    · exact subset_iterate hf _ _ (Finset.mem_singleton_self _)
    · intro p a p' hp hstep
      have hfix : A.forwardPass A.reachMarks = A.reachMarks := iterate_card_fixed hf _
      rw [← hfix]
      exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, p, hp, a, hstep⟩)

/-- The reverse sweep marks exactly the co-accessible states. -/
theorem mem_coMarks {q : σ} : q ∈ A.coMarks ↔ A.CoAcc q := by
  have hf : ∀ S : Finset σ, S ⊆ A.reversePass S := fun S ↦ Finset.subset_union_left
  constructor
  · intro h
    refine iterate_invariant (P := fun S : Finset σ ↦ ∀ q ∈ S, A.CoAcc q)
      (f := A.reversePass) ?_ ?_ _ q h
    · intro S hS q hq
      rcases Finset.mem_union.1 hq with hq | hq
      · exact hS q hq
      · obtain ⟨a, p, hp, hstep⟩ := (Finset.mem_filter.1 hq).2
        exact CoAcc.of_step hstep (hS p hp)
    · intro q hq
      obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 (Finset.mem_filter.1 hq).2
      exact Accepting.coAcc ⟨t, ht⟩
  · intro h
    refine CoAcc.of_closed (C := fun q ↦ q ∈ A.coMarks) ?_ ?_ h
    · intro p hp
      exact subset_iterate hf _ _
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, Option.isSome_iff_ne_none.2 hp⟩)
    · intro p a p' hstep hp'
      have hfix : A.reversePass A.coMarks = A.coMarks := iterate_card_fixed hf _
      rw [← hfix]
      exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, a, p', hp', hstep⟩)

/-- The two marks together are `Q⁺`. -/
theorem mem_liveMarks {q : σ} : q ∈ A.liveMarks ↔ A.Live q := by
  rw [liveMarks, Finset.mem_inter, mem_reachMarks, mem_coMarks]
  rfl

/-- The certificate sweep decides Definition 2. -/
theorem certifies_iff {b : α} : A.Certifies b ↔ A.Certified b := by
  simp only [Certifies, Certified, mem_liveMarks, reEntrant_iff_incoming, LiveDefined]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun q hq ⟨q', hs, hq'⟩ ↦ h1 q hq q' hq' hs,
      fun ⟨q', hs, hq'⟩ ⟨q, a, hq, hsa, hi⟩ ↦ h2 ⟨q', hq', hs⟩ ⟨q, hq, a, hsa, hi⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun q hq q' hq' hs ↦ h1 q hq ⟨q', hs, hq'⟩,
      fun ⟨q', hq', hs⟩ ⟨q, hq, a, hsa, hi⟩ ↦ h2 ⟨q', hs, hq'⟩ ⟨q, a, hq, hsa, hi⟩⟩

/-- The reported set is the set of useful certificates. -/
theorem reports_iff {b : α} : A.Reports b ↔ A.Certified b ∧ A.LiveDefined A.init b := by
  simp only [Reports, certifies_iff, mem_liveMarks, LiveDefined]
  exact and_congr_right fun _ ↦
    ⟨fun ⟨q', hq', hs⟩ ↦ ⟨q', hs, hq'⟩, fun ⟨q', hs, hq'⟩ ↦ ⟨q', hq', hs⟩⟩

end Automaton

namespace Examples

open Automaton Sym

/-- The symbols `a`, `b` and `c` of the examples form a finite type. -/
instance : Fintype Sym := ⟨{a, b, c}, by rintro ⟨⟩ <;> decide⟩

/-- The states of the automaton compiled from `ab·∅` and `b` form a finite type. -/
instance : Fintype Q₁ := ⟨{.q0, .q1, .q2, .q3}, by rintro ⟨⟩ <;> decide⟩

/-- The sweeps on the automaton of `ab·∅` beside `b`: the marked states are `q₀` and `q₃`, the sweep
certifies `b` and reports it, certifies `a` without reporting it, and the same sweep without the
marks would reject `b`. -/
theorem emptyChain_sweep :
    emptyChain.liveMarks = {.q0, .q3} ∧ emptyChain.Reports b ∧
      emptyChain.Certifies a ∧ ¬ emptyChain.Reports a ∧
      ¬ ∀ q q', emptyChain.step q b = some q' → q = emptyChain.init := by
  decide

end Examples

end SplitPoints
