module

public import Mathlib.Data.List.Basic

/-!
# The token automaton

The token automaton of Section 3 (Preliminaries) and its live part from the head of Section 4.

A compiled token set is a deterministic automaton with a partial transition function and a partial
accepting map. The alphabet, the state set and the token set are arbitrary types here: no result of
Sections 3 and 4 uses finiteness.
-/

@[expose] public section

namespace SplitPoints

universe u v w

/-- A deterministic token automaton `(Q, Σ, δ, q₀, τ)` with partial `δ` and partial `τ`. -/
structure Automaton (α : Type u) (σ : Type v) (τ : Type w) where
  /-- The partial transition function `δ`. -/
  step : σ → α → Option σ
  /-- The initial state `q₀`. -/
  init : σ
  /-- The partial accepting map `τ`. -/
  accept : σ → Option τ

namespace Automaton

variable {α : Type u} {σ : Type v} {τ : Type w} (A : Automaton α σ τ)

/-- `δ*(q, u)`: the state reached from `q` on `u`, or `none` when some transition on the way is
undefined. -/
def run : σ → List α → Option σ
  | q, [] => some q
  | q, a :: u =>
    match A.step q a with
    | none => none
    | some r => run r u

/-- The run on the empty word stays at its start state. -/
@[simp] theorem run_nil (q : σ) : A.run q [] = some q := rfl

/-- The run on `a :: u` takes the transition on `a` and continues on `u` from its target. -/
theorem run_cons (q : σ) (a : α) (u : List α) :
    A.run q (a :: u) = (A.step q a).bind fun r ↦ A.run r u := by
  simp only [run]
  cases A.step q a <;> rfl

/-- The run is the fold of the transition function in the `Option` monad. -/
theorem run_eq_foldlM (q : σ) (u : List α) : A.run q u = u.foldlM A.step q := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih =>
    rw [run_cons, List.foldlM_cons]
    cases A.step q a with
    | none => rfl
    | some r => exact ih r

/-- The run from `q` on `a :: u` ends at `q'` exactly when the transition from `q` on `a` reaches
some `r` and the run from `r` on `u` ends at `q'`. -/
theorem run_cons_eq_some {q q' : σ} {a : α} {u : List α} :
    A.run q (a :: u) = some q' ↔ ∃ r, A.step q a = some r ∧ A.run r u = some q' := by
  rw [run_cons]
  cases A.step q a <;> simp

/-- The run on `u ++ v` is the run on `u` followed by the run on `v` from where it ends. -/
theorem run_append (q : σ) (u v : List α) :
    A.run q (u ++ v) = (A.run q u).bind fun r ↦ A.run r v := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih =>
    rw [List.cons_append, run_cons, run_cons]
    cases A.step q a with
    | none => rfl
    | some r => exact ih r

/-- The run from `q` on `u ++ v` ends at `q'` exactly when the run on `u` reaches some `r` and the
run from `r` on `v` ends at `q'`. -/
theorem run_append_eq_some {q q' : σ} {u v : List α} :
    A.run q (u ++ v) = some q' ↔ ∃ r, A.run q u = some r ∧ A.run r v = some q' := by
  rw [run_append]
  cases A.run q u <;> simp

/-- `τ` is defined at `q`. -/
def Accepting (q : σ) : Prop := ∃ t, A.accept q = some t

/-- Some input reaches `q` from the initial state. -/
def Reachable (q : σ) : Prop := ∃ u, A.run A.init u = some q

/-- Some continuation from `q` is accepting. -/
def CoAcc (q : σ) : Prop := ∃ v q', A.run q v = some q' ∧ A.Accepting q'

/-- Membership in `Q⁺`: reachable and co-accessible. -/
def Live (q : σ) : Prop := A.Reachable q ∧ A.CoAcc q

/-- `δ⁺(q, b)` is defined: the transition exists and its target lies in `Q⁺`. Read for `q ∈ Q⁺`. -/
def LiveDefined (q : σ) (b : α) : Prop := ∃ q', A.step q b = some q' ∧ A.Live q'

/-- `(δ⁺)*(q, u) = q'`: a run every transition of which leads into `Q⁺`. Read for `q ∈ Q⁺`. -/
def LiveRun : σ → List α → σ → Prop
  | q, [], q' => q = q'
  | q, a :: u, q' => ∃ r, A.step q a = some r ∧ A.Live r ∧ LiveRun r u q'

/-- The initial state is reachable. -/
theorem reachable_init : A.Reachable A.init := ⟨[], rfl⟩

variable {A}

/-- A state reached by a run from a reachable state is reachable. -/
theorem Reachable.run {q q' : σ} {u : List α} (hq : A.Reachable q) (h : A.run q u = some q') :
    A.Reachable q' := by
  obtain ⟨x, hx⟩ := hq
  exact ⟨x ++ u, A.run_append_eq_some.2 ⟨q, hx, h⟩⟩

/-- A state with a run to a co-accessible state is co-accessible. -/
theorem CoAcc.of_run {q q' : σ} {u : List α} (h : A.run q u = some q') (hq' : A.CoAcc q') :
    A.CoAcc q := by
  obtain ⟨v, r, hv, hr⟩ := hq'
  exact ⟨u ++ v, r, A.run_append_eq_some.2 ⟨q', h, hv⟩, hr⟩

/-- An accepting state is co-accessible. -/
theorem Accepting.coAcc {q : σ} (h : A.Accepting q) : A.CoAcc q := ⟨[], q, rfl, h⟩

/-- The target of a transition from a reachable state is reachable. -/
theorem Reachable.step {q q' : σ} {a : α} (hq : A.Reachable q) (h : A.step q a = some q') :
    A.Reachable q' :=
  hq.run (u := [a]) (A.run_cons_eq_some.2 ⟨q', h, rfl⟩)

/-- A state with a transition into a co-accessible state is co-accessible. -/
theorem CoAcc.of_step {q q' : σ} {a : α} (h : A.step q a = some q') (hq' : A.CoAcc q') :
    A.CoAcc q :=
  CoAcc.of_run (u := [a]) (A.run_cons_eq_some.2 ⟨q', h, rfl⟩) hq'

/-- If any state is live then the initial state is: the standing assumption `q₀ ∈ Q⁺` holds whenever
`Q⁺` is nonempty. -/
theorem Live.init {q : σ} (h : A.Live q) : A.Live A.init := by
  obtain ⟨⟨u, hu⟩, hc⟩ := h
  exact ⟨A.reachable_init, CoAcc.of_run hu hc⟩

/-- If `δ⁺(q₀, b)` is defined then `q₀ ∈ Q⁺`. -/
theorem LiveDefined.live_init {b : α} (h : A.LiveDefined A.init b) : A.Live A.init := by
  obtain ⟨q', _, hq'⟩ := h
  exact hq'.init

/-- A run in `A⁺` from `q` on `u` to `q'` is a run of the automaton from `q` on `u` to `q'`. -/
theorem LiveRun.run {q q' : σ} {u : List α} (h : A.LiveRun q u q') : A.run q u = some q' := by
  induction u generalizing q with
  | nil => exact congrArg some h
  | cons a u ih =>
    obtain ⟨r, hr, _, hru⟩ := h
    exact A.run_cons_eq_some.2 ⟨r, hr, ih hru⟩

/-- The second consequence stated at the head of Section 4: a run from a reachable state to a
co-accessible one lies in `A⁺` throughout. -/
theorem liveRun_of_run {q q' : σ} {u : List α} (hq : A.Reachable q) (h : A.run q u = some q')
    (hq' : A.CoAcc q') : A.LiveRun q u q' := by
  induction u generalizing q with
  | nil => exact Option.some.inj h
  | cons a u ih =>
    obtain ⟨r, hr, hru⟩ := A.run_cons_eq_some.1 h
    exact ⟨r, hr, ⟨hq.step hr, CoAcc.of_run hru hq'⟩, ih (hq.step hr) hru⟩

/-- Every state of `Q⁺` is reached from `q₀` by a run in `A⁺`. -/
theorem Live.exists_liveRun {q : σ} (h : A.Live q) : ∃ u, A.LiveRun A.init u q := by
  obtain ⟨⟨u, hu⟩, hc⟩ := h
  exact ⟨u, liveRun_of_run A.reachable_init hu hc⟩

/-- The first consequence stated at the head of Section 4: the states on an accepting run from the
initial state are live. Here the run is cut at one symbol. -/
theorem live_of_accepting_run {u v : List α} {b : α} {qa : σ}
    (h : A.run A.init (u ++ b :: v) = some qa) (ha : A.Accepting qa) :
    ∃ q q', A.run A.init u = some q ∧ A.step q b = some q' ∧
      A.run q' v = some qa ∧ A.Live q ∧ A.Live q' := by
  obtain ⟨q, hu, hbv⟩ := A.run_append_eq_some.1 h
  obtain ⟨q', hb, hv⟩ := A.run_cons_eq_some.1 hbv
  have hq : A.Reachable q := A.reachable_init.run hu
  have hc' : A.CoAcc q' := CoAcc.of_run hv ha.coAcc
  exact ⟨q, q', hu, hb, hv, ⟨hq, CoAcc.of_step hb hc'⟩, ⟨hq.step hb, hc'⟩⟩

end Automaton

end SplitPoints
