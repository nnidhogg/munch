module

public import SplitPoints.Characterization
public import SplitPoints.Check

/-!
# The examples of Sections 4.1 and 4.2

The examples of Sections 4.1 and 4.2. Liveness is established by the closure arguments of `Check`;
the finite checks, by cases, and the scans are evaluated by the kernel.
-/

@[expose] public section

namespace SplitPoints

namespace Examples

open Automaton

/-- The symbols the examples use. -/
inductive Sym
  | a | b | c
  deriving DecidableEq

open Sym

/-!
### Section 4.1: `T₁ = ab·∅` beside `T₂ = b`

`q₀ →a q₂ →b q₁` beside `q₀ →b q₃` accepting; `q₁` and `q₂` are reachable but not co-accessible.
-/

/-- The states of the automaton compiled from `ab·∅` and `b`. -/
inductive Q₁
  | q0 | q1 | q2 | q3
  deriving DecidableEq

/-- The automaton compiled from `T₁ = ab·∅` and `T₂ = b`. -/
def emptyChain : Automaton Sym Q₁ ℕ where
  init := .q0
  step
    | .q0, a => some .q2
    | .q2, b => some .q1
    | .q0, b => some .q3
    | _, _ => none
  accept
    | .q3 => some 2
    | _ => none

/-- `Q⁺ ⊆ {q₀, q₃}`. -/
theorem emptyChain_live {q : Q₁} (h : emptyChain.Live q) : q = .q0 ∨ q = .q3 :=
  CoAcc.of_closed (C := fun q ↦ q = .q0 ∨ q = .q3) (by rintro ⟨⟩ <;> decide)
    (by rintro ⟨⟩ ⟨⟩ ⟨⟩ <;> decide) h.2

/-- The noninitial `q₂` is reachable and consumes `b`, so Definition 2 read over `δ` would reject
`b`. -/
theorem emptyChain_delta_rejects_b :
    emptyChain.Reachable .q2 ∧ Q₁.q2 ≠ emptyChain.init ∧ emptyChain.step .q2 b = some .q1 :=
  ⟨⟨[a], by decide⟩, by decide, by decide⟩

/-- `q₁` and `q₂` are reachable but not co-accessible. -/
theorem emptyChain_dead :
    emptyChain.Reachable .q1 ∧ emptyChain.Reachable .q2 ∧
      ¬ emptyChain.CoAcc .q1 ∧ ¬ emptyChain.CoAcc .q2 := by
  have hr1 : emptyChain.Reachable .q1 := ⟨[a, b], by decide⟩
  have hr2 : emptyChain.Reachable .q2 := ⟨[a], by decide⟩
  refine ⟨hr1, hr2, fun h ↦ ?_, fun h ↦ ?_⟩
  · exact absurd (emptyChain_live ⟨hr1, h⟩) (by decide)
  · exact absurd (emptyChain_live ⟨hr2, h⟩) (by decide)

/-- Over `δ⁺` the symbol `b` certifies. -/
theorem emptyChain_certified_b : emptyChain.Certified b :=
  certified_of_bound (fun _ ↦ emptyChain_live) (by rintro ⟨⟩ ⟨⟩ <;> decide)
    (Or.inr (by rintro ⟨⟩ ⟨⟩ <;> decide))

/-- Every completely tokenizable input consists of `b` alone, and each of its offsets is a token
boundary: no counterexample to `b` exists. -/
theorem emptyChain_complete {w : List Sym} (hw : emptyChain.Complete w) :
    (∀ x ∈ w, x = b) ∧ ∀ i, i < w.length → emptyChain.Boundary w i := by
  have ha : emptyChain.Vacuous a :=
    vacuous_of_bound (fun _ ↦ emptyChain_live) (by rintro ⟨⟩ ⟨⟩ <;> decide)
  have hc : emptyChain.Vacuous c :=
    vacuous_of_bound (fun _ ↦ emptyChain_live) (by rintro ⟨⟩ ⟨⟩ <;> decide)
  have hall : ∀ x ∈ w, x = b := by
    intro x hx
    cases x with
    | a => exact absurd hx (ha.not_mem hw)
    | b => rfl
    | c => exact absurd hx (hc.not_mem hw)
  refine ⟨hall, fun i hi ↦ emptyChain_certified_b.boundary hw ?_⟩
  rw [List.getElem?_eq_getElem hi, hall _ (List.getElem_mem hi)]

/-- Corollary 2 depends on the same restriction: `δ(q₀, a)` is defined, `δ⁺(q₀, a)` is not, and `a`
is vacuous. -/
theorem emptyChain_a :
    emptyChain.step emptyChain.init a = some .q2 ∧ ¬ emptyChain.LiveDefined emptyChain.init a ∧
      emptyChain.Vacuous a := by
  have ha : emptyChain.Vacuous a :=
    vacuous_of_bound (fun _ ↦ emptyChain_live) (by rintro ⟨⟩ ⟨⟩ <;> decide)
  exact ⟨rfl, fun hd ↦ ha _ hd.live_init hd, ha⟩

/-!
### Section 4.1: `T₂ = b` with a detached `q₄ →b q₅`

`q₄` is co-accessible and consumes `b`, but no input reaches it.
-/

/-- The states of the hand-built automaton. -/
inductive Q₂
  | q0 | q3 | q4 | q5
  deriving DecidableEq

/-- `T₂ = b` with the detached accepting chain `q₄ →b q₅`. -/
def detached : Automaton Sym Q₂ ℕ where
  init := .q0
  step
    | .q0, b => some .q3
    | .q4, b => some .q5
    | _, _ => none
  accept
    | .q3 => some 2
    | .q5 => some 2
    | _ => none

/-- `Q⁺ ⊆ {q₀, q₃}`. -/
theorem detached_live {q : Q₂} (h : detached.Live q) : q = .q0 ∨ q = .q3 :=
  Reachable.of_closed (R := fun q ↦ q = .q0 ∨ q = .q3) (by decide)
    (by rintro ⟨⟩ ⟨⟩ ⟨⟩ <;> decide) h.1

/-- The noninitial `q₄` is co-accessible and consumes `b`, so a definition over co-accessible states
alone would reject `b`. -/
theorem detached_coAcc_rejects_b :
    detached.CoAcc .q4 ∧ Q₂.q4 ≠ detached.init ∧ detached.step .q4 b = some .q5 :=
  ⟨⟨[b], .q5, by decide, 2, by decide⟩, by decide, by decide⟩

/-- With reachability required, `b` certifies. -/
theorem detached_certified_b : detached.Certified b :=
  certified_of_bound (fun _ ↦ detached_live) (by rintro ⟨⟩ ⟨⟩ <;> decide)
    (Or.inr (by rintro ⟨⟩ ⟨⟩ <;> decide))

/-- No input reaches `q₄`. -/
theorem detached_unreachable : ¬ detached.Reachable .q4 := fun h ↦
  absurd (Reachable.of_closed (R := fun q ↦ q = .q0 ∨ q = .q3) (by decide)
    (by rintro ⟨⟩ ⟨⟩ ⟨⟩ <;> decide) h)
    (by decide)

/-- Every completely tokenizable input is again a sequence of `b` in which each offset is a token
boundary. -/
theorem detached_complete {w : List Sym} (hw : detached.Complete w) :
    (∀ x ∈ w, x = b) ∧ ∀ i, i < w.length → detached.Boundary w i := by
  have ha : detached.Vacuous a :=
    vacuous_of_bound (fun _ ↦ detached_live) (by rintro ⟨⟩ ⟨⟩ <;> decide)
  have hc : detached.Vacuous c :=
    vacuous_of_bound (fun _ ↦ detached_live) (by rintro ⟨⟩ ⟨⟩ <;> decide)
  have hall : ∀ x ∈ w, x = b := by
    intro x hx
    cases x with
    | a => exact absurd hx (ha.not_mem hw)
    | b => rfl
    | c => exact absurd hx (hc.not_mem hw)
  refine ⟨hall, fun i hi ↦ detached_certified_b.boundary hw ?_⟩
  rw [List.getElem?_eq_getElem hi, hall _ (List.getElem_mem hi)]

/-!
### Section 4.2: the nullable pattern `a*`

The initial state is accepting and carries a self-loop on `a`.
-/

/-- The minimal automaton of `a*`. -/
def star : Automaton Sym Unit ℕ where
  init := ()
  step
    | (), a => some ()
    | _, _ => none
  accept _ := some 1

/-- The only state consuming `a` is `q₀`, so the test without the re-entrancy condition admits `a`.
-/
theorem star_naive (q : Unit) (_ : star.Live q) (_ : star.LiveDefined q a) : q = star.init := rfl

/-- Splitting `aa` between its two symbols yields two tokens where the serial scan yields one. -/
theorem star_split :
    star.tok [a, a] = [(1, 2)] ∧ star.tok [a] ++ star.tok [a] = [(1, 1), (1, 1)] := by
  decide

/-- The single state of the automaton of `a*` is live. -/
theorem star_live : star.Live () := live_of_runs [] [] (by decide) (by decide)

/-- Definition 2 rejects `a`: `q₀` consumes it and is re-entrant. -/
theorem star_not_certified_a : ¬ star.Certified a :=
  not_certified_of_reEntrant ⟨(), rfl, star_live⟩ ⟨[a], by simp, (), rfl, star_live, rfl⟩

/-!
### Section 4.2: the cyclic pattern `(ab)*c`

The initial state re-enters itself through the cycle `a, b`; no state has a self-loop.
-/

/-- The states of the automaton of `(ab)*c`. -/
inductive Q₃
  | q0 | q1 | q2
  deriving DecidableEq

/-- The automaton of `(ab)*c`. -/
def cycle : Automaton Sym Q₃ ℕ where
  init := .q0
  step
    | .q0, a => some .q1
    | .q1, b => some .q0
    | .q0, c => some .q2
    | _, _ => none
  accept
    | .q2 => some 1
    | _ => none

/-- No self-loop exists anywhere, and the only state consuming `c` is `q₀`: a self-loop test would
certify `c`. -/
theorem cycle_self_loop_test :
    (∀ q s, cycle.step q s ≠ some q) ∧ ∀ q, (cycle.step q c).isSome = true → q = cycle.init :=
  ⟨by rintro ⟨⟩ ⟨⟩ <;> decide, by rintro ⟨⟩ <;> decide⟩

/-- The input `abc` is one token, and a split before `c` cuts it. -/
theorem cycle_split :
    cycle.tok [a, b, c] = [(1, 3)] ∧ cycle.tok [a, b] ++ cycle.tok [c] = [(1, 1)] := by
  decide

/-- The state `q0` of the automaton of `(ab)*c` is live. -/
theorem cycle_live_q0 : cycle.Live .q0 := live_of_runs [] [c] (by decide) (by decide)

/-- The state `q1` of the automaton of `(ab)*c` is live. -/
theorem cycle_live_q1 : cycle.Live .q1 := live_of_runs [a] [b, c] (by decide) (by decide)

/-- The state `q2` of the automaton of `(ab)*c` is live. -/
theorem cycle_live_q2 : cycle.Live .q2 := live_of_runs [c] [] (by decide) (by decide)

/-- Definition 2 rejects `c`: `q₀` consumes it and has an incoming live transition. -/
theorem cycle_not_certified_c : ¬ cycle.Certified c :=
  not_certified_of_reEntrant ⟨.q2, rfl, cycle_live_q2⟩
    (reEntrant_iff_incoming.2 ⟨.q1, b, cycle_live_q1, rfl, cycle_live_q0⟩)

end Examples

end SplitPoints
