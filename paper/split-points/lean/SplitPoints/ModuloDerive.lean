module

public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import SplitPoints.ModuloExamples

/-!
# Deciding the relaxed condition

Section 6.1, deciding the relaxed condition over a finite automaton: one reverse search from the
accepting states whose token is kept settles `T(q) ⊆ I` for every state at once, the sweep over the
marks decides Definition 3, and a search over pairs of states of the completed automaton decides
`≡_I` and with it Definition 4. No cost bound is claimed.
-/

@[expose] public section

namespace SplitPoints

namespace Automaton

universe u v w

variable {α : Type u} {σ : Type v} {τ : Type w}

/-- The reverse search from a seed marks exactly the states from which a run leads into the seed. -/
theorem mem_reverse_iterate {A : Automaton α σ τ} [Fintype α] [Fintype σ] [DecidableEq σ]
    (S : Finset σ) {q : σ} :
    q ∈ A.reversePass^[Fintype.card σ] S ↔ ∃ v p, A.run q v = some p ∧ p ∈ S := by
  have hf : ∀ S : Finset σ, S ⊆ A.reversePass S := fun S ↦ Finset.subset_union_left
  constructor
  · intro h
    refine iterate_invariant (P := fun T : Finset σ ↦ ∀ q ∈ T, ∃ v p, A.run q v = some p ∧ p ∈ S)
      (f := A.reversePass) ?_ ?_ _ q h
    · intro T hT q hq
      rcases Finset.mem_union.1 hq with hq | hq
      · exact hT q hq
      · obtain ⟨a, r, hr, hstep⟩ := (Finset.mem_filter.1 hq).2
        obtain ⟨v, p, hv, hp⟩ := hT r hr
        exact ⟨a :: v, p, A.run_cons_eq_some.2 ⟨r, hstep, hv⟩, hp⟩
    · exact fun q hq ↦ ⟨[], q, rfl, hq⟩
  · rintro ⟨v, p, hv, hp⟩
    have hfix : A.reversePass (A.reversePass^[Fintype.card σ] S) =
      A.reversePass^[Fintype.card σ] S :=
      iterate_card_fixed hf _
    induction v generalizing q with
    | nil =>
      cases Option.some.inj hv
      exact subset_iterate hf _ _ hp
    | cons a v ih =>
      obtain ⟨r, hr, hrv⟩ := A.run_cons_eq_some.1 hv
      rw [← hfix]
      exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, a, r, ih hrv, hr⟩)

variable (A : Automaton α σ τ) [Fintype α] [Fintype σ] [DecidableEq σ]
  (I : τ → Prop) [DecidablePred I]

/-- The reverse search seeded with the accepting states whose token lies outside `I`. -/
def keptMarks : Finset σ :=
  A.reversePass^[Fintype.card σ]
    (Finset.univ.filter fun q ↦ (A.accept q).any fun t ↦ decide (¬ I t))

/-- The sweep for Definition 3 over the marks: every marked state that consumes `b` into a marked
state is the initial state with no incoming transition, or accepts, agrees with the initial state on
`b`, and was not reached by the reverse search from the kept tokens. -/
def CertifiesMod (b : α) : Prop :=
  ∀ q ∈ A.liveMarks, ∀ p ∈ A.liveMarks, A.step q b = some p →
    (q = A.init ∧ ¬ ∃ r ∈ A.liveMarks, ∃ a, A.step r a = some A.init ∧ A.init ∈ A.liveMarks) ∨
      ((A.accept q).isSome = true ∧ A.step A.init b = some p ∧ q ∉ A.keptMarks I)

/-- Whether the sweep for Definition 3 certifies `b` is decidable. -/
instance (b : α) : Decidable (A.CertifiesMod I b) := by
  unfold CertifiesMod
  infer_instance

variable {A I}

/-- The search reaches `q` exactly when some kept token is still reachable from `q`. -/
theorem mem_keptMarks {q : σ} :
    q ∈ A.keptMarks I ↔ ∃ v p t, A.run q v = some p ∧ A.accept p = some t ∧ ¬ I t := by
  rw [keptMarks, mem_reverse_iterate]
  constructor
  · rintro ⟨v, p, hv, hp⟩
    have hp' := (Finset.mem_filter.1 hp).2
    cases hacc : A.accept p with
    | none => simp [hacc] at hp'
    | some t => exact ⟨v, p, t, hv, hacc, by simpa [hacc] using hp'⟩
  · rintro ⟨v, p, t, hv, hacc, ht⟩
    exact ⟨v, p, hv, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [hacc, ht]⟩⟩

/-- For a reachable `q`, `T(q) ⊆ I` exactly when the search did not reach `q`. -/
theorem tokens_subset_iff {q : σ} (hq : A.Reachable q) :
    (∀ t, A.Tokens q t → I t) ↔ q ∉ A.keptMarks I := by
  rw [mem_keptMarks]
  constructor
  · rintro h ⟨v, p, t, hv, hacc, ht⟩
    exact ht (h t ⟨v, p, liveRun_of_run hq hv (Accepting.coAcc ⟨t, hacc⟩), hacc⟩)
  · rintro h t ⟨v, p, hv, hacc⟩
    by_contra ht
    exact h ⟨v, p, t, hv.run, hacc, ht⟩

/-- The sweep decides Definition 3. -/
theorem certifiesMod_iff {b : α} : A.CertifiesMod I b ↔ A.CertifiedMod I b := by
  simp only [CertifiesMod, CertifiedMod, mem_liveMarks, ExactAlt,
    RelaxedAlt, reEntrant_iff_incoming,
    LiveDefined]
  constructor
  · rintro h q hq ⟨p, hs, hp⟩
    rcases h q hq p hp hs with ⟨rfl, hno⟩ | ⟨hacc, hs₀, hk⟩
    · exact Or.inl ⟨rfl, fun ⟨r, a, hr, hra, hi⟩ ↦ hno ⟨r, hr, a, hra, hi⟩⟩
    · exact Or.inr
        ⟨Option.isSome_iff_exists.1 hacc, ⟨p, hp, hs₀, hs⟩, (tokens_subset_iff hq.1).2 hk⟩
  · rintro h q hq p hp hs
    rcases h q hq ⟨p, hs, hp⟩ with ⟨rfl, hno⟩ | ⟨hacc, ⟨p', _, hs₀, hs'⟩, hk⟩
    · exact Or.inl ⟨rfl, fun ⟨r, hr, a, hra, hi⟩ ↦ hno ⟨r, a, hr, hra, hi⟩⟩
    · rw [hs] at hs'
      cases hs'
      exact Or.inr ⟨Option.isSome_iff_exists.2 hacc, hs₀, (tokens_subset_iff hq.1).1 hk⟩

/-! ### The equivalence and the coalesced test -/

section Coalesced

variable (A) (I) [DecidableEq τ]

/-- `δ⁺` completed with a sink, read over the marks; `none` is the sink. -/
def stepSink (x : Option σ) (a : α) : Option σ :=
  x.bind fun q ↦ (A.step q a).filter fun q' ↦ decide (q' ∈ A.liveMarks)

/-- The state of the completed automaton reached on a word. -/
def runSink (x : Option σ) (z : List α) : Option σ := z.foldl A.stepSink x

/-- The observation at a state of the completed automaton, reject at the sink. -/
def obsSink (x : Option σ) : Obs τ :=
  match x with
  | none => .reject
  | some q => A.obs I q

/-- Pairs of states of the completed automaton, stepping together; a pair is marked accepting when
its two observations differ. -/
def pairs : Automaton α (Option σ × Option σ) Unit where
  init := (some A.init, some A.init)
  step x a := some (A.stepSink x.1 a, A.stepSink x.2 a)
  accept x := if A.obsSink I x.1 = A.obsSink I x.2 then none else some ()

/-- The sweep for Definition 4 over the marks. -/
def CertifiesCo (b : α) : Prop :=
  ∀ q ∈ A.liveMarks, ∀ p ∈ A.liveMarks, A.step q b = some p →
    (q = A.init ∧ ¬ ∃ r ∈ A.liveMarks, ∃ a, A.step r a = some A.init ∧ A.init ∈ A.liveMarks) ∨
      (((A.accept q).any fun t ↦ decide (I t)) = true ∧
        (∃ p₀ ∈ A.liveMarks, A.step A.init b = some p₀ ∧ (some p₀, some p) ∉ (A.pairs I).coMarks) ∧
        p ∉ A.keptMarks I)

/-- Whether the sweep for Definition 4 certifies `b` is decidable. -/
instance (b : α) : Decidable (A.CertifiesCo I b) := by
  unfold CertifiesCo
  infer_instance

variable {A I}

omit [DecidableEq τ] in
/-- The completed automaton stays in the sink on every word. -/
theorem runSink_none (z : List α) : A.runSink none z = none := by
  induction z with
  | nil => rfl
  | cons a z ih => exact ih

omit [DecidableEq τ] in
/-- The completed automaton on `a :: z` takes its step on `a` and continues on `z`. -/
theorem runSink_cons (x : Option σ) (a : α) (z : List α) :
    A.runSink x (a :: z) = A.runSink (A.stepSink x a) z := rfl

omit [DecidableEq τ] in
/-- When `a` leads `p` to a live state `p'`, the completed automaton steps from `p` to `p'` on
`a`. -/
theorem stepSink_of_live {p p' : σ} {a : α} (hs : A.step p a = some p') (hp' : A.Live p') :
    A.stepSink (some p) a = some p' := by
  rw [stepSink, Option.bind_some, hs, Option.filter_some]
  simp [mem_liveMarks, hp']

omit [DecidableEq τ] in
/-- When `a` leads `p` to a state that is not live, the completed automaton steps from `p` into the
sink on `a`. -/
theorem stepSink_of_not_live {p p' : σ} {a : α} (hs : A.step p a = some p') (hp' : ¬ A.Live p') :
    A.stepSink (some p) a = none := by
  rw [stepSink, Option.bind_some, hs, Option.filter_some]
  simp [mem_liveMarks, hp']

omit [DecidableEq τ] in
/-- When `p` has no transition on `a`, the completed automaton steps from `p` into the sink on
`a`. -/
theorem stepSink_of_none {p : σ} {a : α} (hs : A.step p a = none) :
    A.stepSink (some p) a = none := by
  rw [stepSink, Option.bind_some, hs]
  rfl

/-- The pair automaton reaches from `(x, y)` on `z` the pair of the states the completed automaton
reaches from `x` and from `y` on `z`. -/
theorem pairs_run (x y : Option σ) (z : List α) :
    (A.pairs I).run (x, y) z = some (A.runSink x z, A.runSink y z) := by
  induction z generalizing x y with
  | nil => rfl
  | cons a z ih =>
    rw [run_cons]
    exact ih _ _

omit [DecidableEq τ] in
/-- The observation after `z` from `p` is the observation at the state the completed automaton
reaches from `p` on `z`. -/
theorem obsAfter_iff_sink {p : σ} {z : List α} {o : Obs τ} :
    A.ObsAfter I p z o ↔ A.obsSink I (A.runSink (some p) z) = o := by
  induction z generalizing p with
  | nil => exact obsAfter_nil
  | cons a z ih =>
    cases hs : A.step p a with
    | none =>
      rw [obsAfter_cons_of_none hs]
      rw [runSink_cons, stepSink_of_none hs, runSink_none]
      exact eq_comm
    | some p' =>
      by_cases hp' : A.Live p'
      · rw [obsAfter_cons_of_step hs hp', ih, runSink_cons, stepSink_of_live hs hp']
      · have hnone : ∀ r, ¬ A.LiveRun p (a :: z) r := by
          rintro r ⟨s, hs', hl, _⟩
          rw [hs] at hs'
          cases hs'
          exact hp' hl
        rw [runSink_cons, stepSink_of_not_live hs hp', runSink_none]
        constructor
        · rintro (⟨r, hr, _⟩ | ⟨_, ho⟩)
          · exact absurd hr (hnone r)
          · exact ho.symm
        · exact fun ho ↦ Or.inr ⟨hnone, ho.symm⟩

/-- The search over pairs decides `≡_I`: two states are equivalent exactly when no pair with
different observations is reachable from them. -/
theorem equivMod_iff {p r : σ} : A.EquivMod I p r ↔ (some p, some r) ∉ (A.pairs I).coMarks := by
  rw [mem_coMarks]
  constructor
  · rintro h ⟨z, x, hrun, ⟨⟩, hacc⟩
    rw [pairs_run] at hrun
    cases Option.some.inj hrun
    have h1 : A.obsSink I (A.runSink (some p) z) = A.obsSink I (A.runSink (some r) z) :=
      obsAfter_iff_sink.1 ((h z _).1 (obsAfter_iff_sink.2 rfl)) |>.symm
    simp [pairs, h1] at hacc
  · intro h z o
    have h1 : A.obsSink I (A.runSink (some p) z) = A.obsSink I (A.runSink (some r) z) := by
      by_contra hne
      exact h ⟨z, _, pairs_run _ _ z, (), by simp [pairs, hne]⟩
    rw [obsAfter_iff_sink, obsAfter_iff_sink, h1]

/-- The sweep decides Definition 4. -/
theorem certifiesCo_iff {b : α} : A.CertifiesCo I b ↔ A.CertifiedCo I b := by
  simp only [CertifiesCo, CertifiedCo, mem_liveMarks, ExactAlt,
    CoalescedAlt, reEntrant_iff_incoming,
    LiveDefined, ← equivMod_iff]
  have hany : ∀ q, ((A.accept q).any fun t ↦ decide (I t)) = true ↔
    ∃ t, A.accept q = some t ∧ I t := by
    intro q
    cases A.accept q <;> simp
  constructor
  · rintro h q hq ⟨p, hs, hp⟩
    rcases h q hq p hp hs with ⟨rfl, hno⟩ | ⟨hacc, ⟨p₀, hp₀, hs₀, heq⟩, hk⟩
    · exact Or.inl ⟨rfl, fun ⟨r, a, hr, hra, hi⟩ ↦ hno ⟨r, hr, a, hra, hi⟩⟩
    · refine Or.inr ⟨(hany q).1 hacc, ⟨p₀, p, hp₀, hs₀, hp, hs, heq⟩, fun p' hs' ↦ ?_⟩
      rw [hs] at hs'
      cases hs'
      exact (tokens_subset_iff hp.1).2 hk
  · rintro h q hq p hp hs
    rcases h q hq ⟨p, hs, hp⟩ with ⟨rfl, hno⟩ | ⟨hacc, ⟨p₀, p', hp₀, hs₀, _, hs', heq⟩, hk⟩
    · exact Or.inl ⟨rfl, fun ⟨r, hr, a, hra, hi⟩ ↦ hno ⟨r, a, hr, hra, hi⟩⟩
    · rw [hs] at hs'
      cases hs'
      exact Or.inr ⟨(hany q).2 hacc, ⟨p₀, hp₀, hs₀, heq⟩, (tokens_subset_iff hp.1).1 (hk p hs)⟩

end Coalesced

end Automaton

namespace Examples

open Automaton

/-- The sweeps on the token set of `ab*`, `b+` and `c`: the search from the kept token reaches only
`q₀` and the state accepting `c`, the sweep for Definition 3 refuses `b` and the sweep for
Definition 4 admits it. -/
theorem runs_sweeps :
    runs.keptMarks Disc = {.q0, .c} ∧ ¬ runs.CertifiesMod Disc .b ∧ runs.CertifiesCo Disc .b := by
  decide

end Examples

end SplitPoints
