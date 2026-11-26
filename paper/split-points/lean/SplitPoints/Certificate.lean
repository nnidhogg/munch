module

public import SplitPoints.Boundary

/-!
# The certificate

The certificate of Section 4: Definitions 1 and 2, Lemma 1, Lemma 3, Proposition 1 and Corollary 2.
-/

@[expose] public section

namespace SplitPoints

namespace Automaton

universe u v w

variable {α : Type u} {σ : Type v} {τ : Type w} (A : Automaton α σ τ)

/-- Definition 1: `q₀` is re-entrant if `(δ⁺)*(q₀, u) = q₀` for some nonempty `u`. -/
def ReEntrant : Prop := ∃ u, u ≠ [] ∧ A.LiveRun A.init u A.init

/-- Definition 2: `b` is certified if every `q ∈ Q⁺` with `δ⁺(q, b)` defined is `q₀`, and if
`δ⁺(q₀, b)` is defined then `q₀` is not re-entrant. -/
def Certified (b : α) : Prop :=
  (∀ q, A.Live q → A.LiveDefined q b → q = A.init) ∧ (A.LiveDefined A.init b → ¬ A.ReEntrant)

/-- The hypothesis of Proposition 1: no `q ∈ Q⁺` has `δ⁺(q, b)` defined. -/
def Vacuous (b : α) : Prop := ∀ q, A.Live q → ¬ A.LiveDefined q b

variable {A}

/-- Runs in `A⁺` on `u` from `q` to `r` and on `v` from `r` to `q'` compose to a run in `A⁺` on
`u ++ v` from `q` to `q'`. -/
theorem LiveRun.append {q r q' : σ} {u v : List α} (h : A.LiveRun q u r) (h' : A.LiveRun r v q') :
    A.LiveRun q (u ++ v) q' := by
  induction u generalizing q with
  | nil =>
    cases h
    exact h'
  | cons a u ih =>
    obtain ⟨s, hs, hl, hrun⟩ := h
    exact ⟨s, hs, hl, ih hrun⟩

/-- A nonempty run in `A⁺` from a state of `Q⁺` ends with a transition from a state of `Q⁺` into its
endpoint, which lies in `Q⁺`. -/
theorem LiveRun.last_step {q q' : σ} {u : List α} (hq : A.Live q) (h : A.LiveRun q u q')
    (hu : u ≠ []) :
    ∃ r a, A.Live r ∧ A.step r a = some q' ∧ A.Live q' := by
  induction u generalizing q with
  | nil => exact absurd rfl hu
  | cons a u ih =>
    obtain ⟨s, hs, hl, hrun⟩ := h
    cases u with
    | nil =>
      cases hrun
      exact ⟨q, a, hq, hs, hl⟩
    | cons c u => exact ih hl hrun (List.cons_ne_nil c u)

/-- The remark after Definition 1: re-entrancy is an incoming live transition into `q₀` from a state
of `Q⁺`, which is how an implementation tests it. -/
theorem reEntrant_iff_incoming :
    A.ReEntrant ↔ ∃ q a, A.Live q ∧ A.step q a = some A.init ∧ A.Live A.init := by
  constructor
  · rintro ⟨u, hu, hrun⟩
    have hinit : A.Live A.init := by
      cases u with
      | nil => exact absurd rfl hu
      | cons a u =>
        obtain ⟨s, _, hl, _⟩ := hrun
        exact hl.init
    exact LiveRun.last_step hinit hrun hu
  · rintro ⟨q, a, hq, hstep, hinit⟩
    obtain ⟨u, hu⟩ := hq.exists_liveRun
    exact ⟨u ++ [a], by simp, hu.append ⟨A.init, hstep, hinit, rfl⟩⟩

/-- The core of Lemmas 1 and 3: no accepting run from the initial state consumes a certified symbol
after a nonempty prefix. -/
theorem Certified.not_inside {b : α} (hb : A.Certified b) {u v : List α} {qa : σ} (hu : u ≠ [])
    (h : A.run A.init (u ++ b :: v) = some qa) (ha : A.Accepting qa) : False := by
  obtain ⟨q, q', hrun, hstep, _, hq, hq'⟩ := live_of_accepting_run h ha
  have hqi : q = A.init := hb.1 q hq ⟨q', hstep, hq'⟩
  rw [hqi] at hrun hstep hq
  exact hb.2 ⟨q', hstep, hq'⟩ ⟨u, hu, liveRun_of_run A.reachable_init hrun hq.2⟩

/-- Lemma 3 (Boundaries before the first failure). -/
theorem Certified.boundary_of_lt_con {b : α} (hb : A.Certified b) {w : List α} {i : ℕ}
    (hi : i < A.con w) (hwi : w[i]? = some b) :
    A.Boundary w i := by
  obtain ⟨s, n, t, hbs, hsi, hin, hm⟩ := exists_token_cover hi
  by_cases hs : s = i
  · exact hs ▸ hbs
  · exfalso
    obtain ⟨u, c, v, qa, hc, hlen, hrun, hacc⟩ := hm.split_at (j := i - s) (by omega)
    rw [List.getElem?_drop, show s + (i - s) = i by omega, hwi] at hc
    cases hc
    exact hb.not_inside (by rintro rfl; simp at hlen; omega) hrun hacc

/-- Lemma 1 (Occurrences begin tokens). -/
theorem Certified.boundary {b : α} (hb : A.Certified b) {w : List α} (hw : A.Complete w) {i : ℕ}
    (hwi : w[i]? = some b) : A.Boundary w i := by
  obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.1 hwi
  exact hb.boundary_of_lt_con (by rw [hw]; exact hi) hwi

/-- Proposition 1, first claim. -/
theorem Vacuous.certified {b : α} (h : A.Vacuous b) : A.Certified b :=
  ⟨fun q hq hd ↦ absurd hd (h q hq), fun hd ↦ absurd hd (h A.init hd.live_init)⟩

/-- A symbol below the committed offset is consumed live by some state of `Q⁺`. -/
theorem exists_liveDefined_of_lt_con {b : α} {w : List α} {i : ℕ} (hi : i < A.con w)
    (hwi : w[i]? = some b) :
    ∃ q, A.Live q ∧ A.LiveDefined q b := by
  obtain ⟨s, n, t, _, hsi, hin, hm⟩ := exists_token_cover hi
  obtain ⟨u, c, v, qa, hc, _, hrun, hacc⟩ := hm.split_at (j := i - s) (by omega)
  rw [List.getElem?_drop, show s + (i - s) = i by omega, hwi] at hc
  cases hc
  obtain ⟨q, q', _, hstep, _, hq, hq'⟩ := live_of_accepting_run hrun hacc
  exact ⟨q, hq, q', hstep, hq'⟩

/-- Proposition 1, second claim. -/
theorem Vacuous.not_mem {b : α} (h : A.Vacuous b) {w : List α} (hw : A.Complete w) : b ∉ w := by
  intro hmem
  obtain ⟨i, hi, hwi⟩ := List.mem_iff_getElem.1 hmem
  obtain ⟨q, hq, hd⟩ := exists_liveDefined_of_lt_con (A := A) (w := w) (i := i) (b := b)
    (by rw [hw]; exact hi) (by simp [hi, hwi])
  exact h q hq hd

/-- Corollary 2 (Useful certificates). -/
theorem Certified.not_vacuous_iff {b : α} (hb : A.Certified b) :
    ¬ A.Vacuous b ↔ A.LiveDefined A.init b := by
  constructor
  · intro h
    by_contra hd
    refine h fun q hq hqd ↦ hd ?_
    rwa [hb.1 q hq hqd] at hqd
  · intro hd h
    exact h A.init hd.live_init hd

end Automaton

end SplitPoints
