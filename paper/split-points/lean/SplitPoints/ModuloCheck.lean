module

public import SplitPoints.Check
public import SplitPoints.ModuloSound

/-!
# Finite checks for the notions of Section 5

Sufficient conditions for the notions of Section 5 whose hypotheses are finite checks on a concrete
automaton, and facts about scans that end in a state with no transition on the next symbol.
-/

@[expose] public section

namespace SplitPoints

namespace Automaton

universe u v w

variable {α : Type u} {σ : Type v} {τ : Type w} {A : Automaton α σ τ} {I : τ → Prop}

/-- A set of states closed under transitions, all of whose accepting members accept in `I`, bounds
`T(q)` for each of its members. -/
theorem tokens_of_closed {C : σ → Prop} (hC : ∀ q a q', C q → A.step q a = some q' → C q')
    (hI : ∀ q t, C q → A.accept q = some t → I t) {q : σ} (hq : C q) {t : τ} (h : A.Tokens q t) :
    I t := by
  obtain ⟨v, p, hrun, hacc⟩ := h
  induction v generalizing q with
  | nil =>
    have hqp : q = p := hrun
    exact hI p t (hqp ▸ hq) hacc
  | cons a v ih =>
    obtain ⟨r, hr, _, hrv⟩ := hrun
    exact ih (hC q a r hq hr) hrv

/-- In an automaton all of whose states are live, a run is a run in `A⁺`. -/
theorem liveRun_iff_run (hlive : ∀ q, A.Live q) {q q' : σ} {u : List α} :
    A.LiveRun q u q' ↔ A.run q u = some q' :=
  ⟨LiveRun.run, fun h ↦ liveRun_of_run (hlive q).1 h (hlive q').2⟩

/-- The observation after the empty word from `p` is the observation at `p`. -/
theorem obsAfter_nil [DecidablePred I] {p : σ} {o : Obs τ} :
    A.ObsAfter I p [] o ↔ A.obs I p = o := by
  constructor
  · rintro (⟨r, hr, ho⟩ | ⟨h, _⟩)
    · cases hr
      exact ho
    · exact absurd rfl (h p)
  · exact fun h ↦ Or.inl ⟨p, rfl, h⟩

/-- When `a` leads `p` to a live state `p'`, the observation after `a :: z` from `p` is the
observation after `z` from `p'`. -/
theorem obsAfter_cons_of_step [DecidablePred I] {p p' : σ} {a : α} (hs : A.step p a = some p')
    (hp' : A.Live p') {z : List α} {o : Obs τ} :
    A.ObsAfter I p (a :: z) o ↔ A.ObsAfter I p' z o := by
  have key : ∀ r, A.LiveRun p (a :: z) r ↔ A.LiveRun p' z r := by
    intro r
    constructor
    · rintro ⟨s, hs', _, hr⟩
      rw [hs] at hs'
      cases hs'
      exact hr
    · exact fun hr ↦ ⟨p', hs, hp', hr⟩
  simp only [ObsAfter, key]

/-- When `p` has no transition on `a`, the observation after `a :: z` from `p` is reject. -/
theorem obsAfter_cons_of_none [DecidablePred I] {p : σ} {a : α} (hs : A.step p a = none)
    {z : List α} {o : Obs τ} :
    A.ObsAfter I p (a :: z) o ↔ o = .reject := by
  have key : ∀ r, ¬ A.LiveRun p (a :: z) r := by
    rintro r ⟨s, hs', _⟩
    rw [hs] at hs'
    cases hs'
  constructor
  · rintro (⟨r, hr, _⟩ | ⟨_, ho⟩)
    · exact absurd hr (key r)
    · exact ho
  · exact fun ho ↦ Or.inr ⟨key, ho⟩

/-- In an automaton all of whose states are live, a bisimulation that respects observations is
contained in `≡_I`. -/
theorem EquivMod.of_bisim [DecidablePred I] (hlive : ∀ q, A.Live q) (R : σ → σ → Prop)
    (hobs : ∀ p r, R p r → A.obs I p = A.obs I r)
    (hstep : ∀ p r a, R p r → (A.step p a = none ∧ A.step r a = none) ∨
      ∃ p' r', A.step p a = some p' ∧ A.step r a = some r' ∧ R p' r') {p r : σ} (h : R p r) :
    A.EquivMod I p r := by
  intro z
  induction z generalizing p r with
  | nil =>
    intro o
    rw [obsAfter_nil, obsAfter_nil, hobs p r h]
  | cons a z ih =>
    intro o
    rcases hstep p r a h with ⟨hp, hr⟩ | ⟨p', r', hp, hr, h'⟩
    · rw [obsAfter_cons_of_none hp, obsAfter_cons_of_none hr]
    · rw [obsAfter_cons_of_step hp (hlive p'), obsAfter_cons_of_step hr (hlive r')]
      exact ih h' o

/-- Equivalent states carry the same observation. -/
theorem EquivMod.obs_eq [DecidablePred I] {p r : σ} (h : A.EquivMod I p r) :
    A.obs I p = A.obs I r :=
  (obsAfter_nil.1 ((h [] (A.obs I p)).1 (obsAfter_nil.2 rfl))).symm

/-- When no transition enters the initial state, no nonempty input leads back to it. -/
theorem run_ne_init_of_no_incoming (h : ∀ q a, A.step q a ≠ some A.init) {u : List α}
    (hu : u ≠ []) :
    A.run A.init u ≠ some A.init := by
  intro hrun
  rcases List.eq_nil_or_concat u with rfl | ⟨u', a, rfl⟩
  · exact hu rfl
  · rw [List.concat_eq_append] at hrun
    obtain ⟨r, _, hr⟩ := A.run_append_eq_some.1 hrun
    obtain ⟨r', hr', hnil⟩ := A.run_cons_eq_some.1 hr
    cases hnil
    exact h r a hr'

/-- A run from a state with no transitions reads nothing. -/
theorem run_of_dead {q r : σ} (h : ∀ y, A.step q y = none) {z : List α}
    (hrun : A.run q z = some r) :
    z = [] ∧ r = q := by
  cases z with
  | nil => exact ⟨rfl, (Option.some.inj hrun).symm⟩
  | cons y z =>
    obtain ⟨s, hs, _⟩ := A.run_cons_eq_some.1 hrun
    rw [h y] at hs
    cases hs

/-- If `u` leads to a state accepting `t` that has no transition on the symbol that follows, the
scan of `u r` emits `u` as the token `t` and restarts on `r`. -/
theorem tok_of_run_stuck {u r : List α} {qa : σ} {t : τ} (hu : u ≠ [])
    (hrun : A.run A.init u = some qa) (hacc : A.accept qa = some t)
    (hstuck : ∀ y, r.head? = some y → A.step qa y = none) :
    A.tok (u ++ r) = (t, u.length) :: A.tok r := by
  have hl : A.LongestMatch (u ++ r) u.length t := by
    refine ⟨⟨List.length_pos_iff.2 hu, by simp, qa, by simpa using hrun, hacc⟩, fun n t' hn ↦ ?_⟩
    by_contra hlt
    obtain ⟨_, hle, qb, hrb, _⟩ := hn
    have htake : (u ++ r).take n = u ++ r.take (n - u.length) := by
      rw [List.take_append, List.take_of_length_le (by omega)]
    rw [htake] at hrb
    obtain ⟨q', hq', hrest⟩ := A.run_append_eq_some.1 hrb
    rw [hrun] at hq'
    cases hq'
    cases r with
    | nil =>
      simp at hle
      omega
    | cons y r =>
      obtain ⟨m, hm⟩ : ∃ m, n - u.length = m + 1 := ⟨n - u.length - 1, by omega⟩
      rw [hm, List.take_succ_cons] at hrest
      obtain ⟨s, hs, _⟩ := A.run_cons_eq_some.1 hrest
      rw [hstuck y rfl] at hs
      cases hs
  rw [tok_of_longestMatch hl, List.drop_left' rfl]

/-- The scan of an input no nonempty prefix of which is accepted emits nothing. -/
theorem tok_cons_of_step_none {x : α} {r : List α} (h : A.step A.init x = none) :
    A.tok (x :: r) = [] := by
  refine tok_of_no_match fun n t hm ↦ ?_
  obtain ⟨hn, _, qa, hrun, _⟩ := hm
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [List.take_succ_cons] at hrun
  obtain ⟨s, hs, _⟩ := A.run_cons_eq_some.1 hrun
  rw [h] at hs
  cases hs

/-- The run of a token that is cut before `b`: `u` leads to a state `q`, the symbol `b` leads on to
`p`, and the rest of the token leads from `p` to an accepting state. -/
theorem Match.cut_runs {u v : List α} {b : α} {m : ℕ} {t : τ}
    (h : A.Match (u ++ b :: v) (u.length + 1 + m) t) :
    ∃ q p qa, A.run A.init u = some q ∧ A.step q b = some p ∧ A.run p (v.take m) = some qa ∧
      A.accept qa = some t ∧ m ≤ v.length := by
  obtain ⟨_, hle, qa, hrun, hacc⟩ := h
  have htake : (u ++ b :: v).take (u.length + 1 + m) = u ++ b :: v.take m := by
    rw [List.take_append, List.take_of_length_le (by omega)]
    congr 1
    rw [show u.length + 1 + m - u.length = m + 1 by omega, List.take_succ_cons]
  rw [htake] at hrun
  obtain ⟨q, hq, hrest⟩ := A.run_append_eq_some.1 hrun
  obtain ⟨p, hp, hz⟩ := A.run_cons_eq_some.1 hrest
  refine ⟨q, p, qa, hq, hp, hz, hacc, ?_⟩
  simp only [List.length_append, List.length_cons] at hle
  omega

/-- When `m ≤ |v|` and the first `m` symbols of `v` are `[c]`, then `m = 1` and `v` begins with
`c`. -/
theorem take_eq_singleton {v : List α} {m : ℕ} {c : α} (hm : m ≤ v.length) (h : v.take m = [c]) :
    m = 1 ∧ ∃ v', v = c :: v' := by
  have hlen := congrArg List.length h
  rw [List.length_take, Nat.min_eq_left hm] at hlen
  simp only [List.length_cons, List.length_nil] at hlen
  subst hlen
  cases v with
  | nil => simp at h
  | cons x v' =>
    simp only [List.take_succ_cons, List.take_zero, List.cons.injEq, and_true] at h
    exact ⟨rfl, v', by rw [h]⟩

/-- When `m ≤ |v|` and the first `m` symbols of `v` form the empty word, then `m = 0`. -/
theorem take_eq_nil_of_le {v : List α} {m : ℕ} (hm : m ≤ v.length) (h : v.take m = []) : m = 0 := by
  have hlen := congrArg List.length h
  rw [List.length_take, Nat.min_eq_left hm] at hlen
  exact hlen

end Automaton

end SplitPoints
