module

public import SplitPoints.Certificate

/-!
# Finite checks for liveness and certification

Sufficient conditions for liveness, re-entrancy and certification whose hypotheses are finite checks
on a concrete automaton. They are the abstract arguments; the examples instantiate them and
discharge the checks in the kernel.
-/

@[expose] public section

namespace SplitPoints

namespace Automaton

universe u v w

variable {α : Type u} {σ : Type v} {τ : Type w} {A : Automaton α σ τ}

/-- A set that contains the initial state and is closed under transitions contains every reachable
state. -/
theorem Reachable.of_closed {R : σ → Prop} (h0 : R A.init)
    (hR : ∀ q a q', R q → A.step q a = some q' → R q') {q : σ} (h : A.Reachable q) :
    R q := by
  obtain ⟨u, hu⟩ := h
  have key : ∀ (u : List α) (p : σ), R p → A.run p u = some q → R q := by
    intro u
    induction u with
    | nil =>
      intro p hp h
      exact Option.some.inj h ▸ hp
    | cons a u ih =>
      intro p hp h
      obtain ⟨r, hr, hru⟩ := A.run_cons_eq_some.1 h
      exact ih r (hR p a r hp hr) hru
  exact key u A.init h0 hu

/-- A set that contains the accepting states and is closed under predecessors contains every
co-accessible state. -/
theorem CoAcc.of_closed {C : σ → Prop} (h0 : ∀ q, A.accept q ≠ none → C q)
    (hC : ∀ q a q', A.step q a = some q' → C q' → C q) {q : σ} (h : A.CoAcc q) : C q := by
  obtain ⟨v, q', hv, t, ht⟩ := h
  induction v generalizing q with
  | nil =>
    cases Option.some.inj hv
    exact h0 _ (by simp [ht])
  | cons a v ih =>
    obtain ⟨r, hr, hrv⟩ := A.run_cons_eq_some.1 hv
    exact hC q a r hr (ih hrv)

/-- A state with an input reaching it and an accepted continuation is live. -/
theorem live_of_runs {q : σ} (u v : List α) (hu : A.run A.init u = some q)
    (hv : ((A.run q v).bind A.accept).isSome = true) : A.Live q := by
  refine ⟨⟨u, hu⟩, v, ?_⟩
  cases hr : A.run q v with
  | none => simp [hr] at hv
  | some q' =>
    rw [hr] at hv
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 hv
    exact ⟨q', rfl, t, ht⟩

/-- If a set `L` contains `Q⁺` and no member of `L` has a transition into the initial state, then
`q₀` is not re-entrant. -/
theorem not_reEntrant_of_no_incoming {L : σ → Prop} (hL : ∀ q, A.Live q → L q)
    (h : ∀ q a, L q → A.step q a ≠ some A.init) : ¬ A.ReEntrant := by
  intro hre
  obtain ⟨q, a, hq, hstep, _⟩ := reEntrant_iff_incoming.1 hre
  exact h q a (hL q hq) hstep

/-- Certification from a set `L` that contains `Q⁺`: every member of `L` consuming `b` into `L` is
initial, and either the initial state does not consume `b` into `L` or no member of `L` has a
transition into the initial state. -/
theorem certified_of_bound {L : σ → Prop} (hL : ∀ q, A.Live q → L q) {b : α}
    (h1 : ∀ q q', L q → A.step q b = some q' → L q' → q = A.init)
    (h2 : (∀ q', A.step A.init b = some q' → ¬ L q') ∨ ∀ q a, L q → A.step q a ≠ some A.init) :
    A.Certified b := by
  refine ⟨fun q hq ⟨q', hstep, hq'⟩ ↦
    h1 q q' (hL q hq) hstep (hL q' hq'), fun ⟨q', hstep, hq'⟩ ↦ ?_⟩
  rcases h2 with h2 | h2
  · exact absurd (hL q' hq') (h2 q' hstep)
  · exact not_reEntrant_of_no_incoming hL h2

/-- If a set `L` contains `Q⁺` and no member of `L` consumes `b` into `L`, then `b` satisfies the
hypothesis of Proposition 1. -/
theorem vacuous_of_bound {L : σ → Prop} (hL : ∀ q, A.Live q → L q) {b : α}
    (h : ∀ q q', L q → A.step q b = some q' → ¬ L q') : A.Vacuous b :=
  fun q hq ⟨q', hstep, hq'⟩ ↦ h q q' (hL q hq) hstep (hL q' hq')

/-- If `δ⁺(q₀, b)` is defined and `q₀` is re-entrant, then `b` is not certified. -/
theorem not_certified_of_reEntrant {b : α} (hd : A.LiveDefined A.init b) (hre : A.ReEntrant) :
    ¬ A.Certified b := fun hb ↦ hb.2 hd hre

end Automaton

end SplitPoints
