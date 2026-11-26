module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Set.Card
public import SplitPoints.FailedScans

/-!
# The reachable states of the scan automata

Section 5.4, the upper bounds after Proposition 6: the states of the automata `S` and `F` that some
input reaches. With `n` live states of which `f` accept and `r = n - f` do not, `S` has at most
`(n + f) 2^r + 1` reachable states and `F` at most `(2n + 1) 2^r + 1`.

The counts are stated with `Set.ncard` of the set of reachable states, over a finite state set.
-/

@[expose] public section

namespace SplitPoints

universe u v w x

namespace Path

variable {α : Type u} {S : Type x} {step : S → α → S → Prop}

/-- A path reads the empty word and stays, or ends with a last step. -/
theorem snoc_cases {s s' : S} {w : List α} {tr : List S} (h : Path step s w tr s') :
    (w = [] ∧ s = s') ∨ ∃ u a tr₁ m, w = u ++ [a] ∧ Path step s u tr₁ m ∧ step m a s' := by
  induction h with
  | nil s => exact Or.inl ⟨rfl, rfl⟩
  | @cons s m s' a w tr hs hp ih =>
    right
    rcases ih with ⟨rfl, rfl⟩ | ⟨u, c, tr₁, m', rfl, hp', hs'⟩
    · exact ⟨[], a, [], s, rfl, Path.nil s, hs⟩
    · exact ⟨a :: u, c, m :: tr₁, m', rfl, Path.cons hs hp', hs'⟩

end Path

namespace Automaton

variable {α : Type u} {σ : Type v} {τ : Type w} (A : Automaton α σ τ)

/-- The live states `Q⁺`, as a set. -/
def liveSet : Set σ := {q | A.Live q}

/-- The live states that accept. -/
def acceptSet : Set σ := {q | A.Live q ∧ A.Accepting q}

/-- The live states that do not accept. -/
def restSet : Set σ := {q | A.Live q ∧ ¬ A.Accepting q}

/-- `n`: the number of live states. -/
noncomputable def liveCount : ℕ := A.liveSet.ncard

/-- `f`: the number of live states that accept. -/
noncomputable def acceptCount : ℕ := A.acceptSet.ncard

/-- `r`: the number of live states that do not accept. -/
noncomputable def restCount : ℕ := A.restSet.ncard

/-- `n = f + r`. -/
theorem liveCount_eq [Finite σ] : A.liveCount = A.acceptCount + A.restCount := by
  have hu : A.liveSet = A.acceptSet ∪ A.restSet := by
    ext q
    by_cases h : A.Accepting q <;> simp [liveSet, acceptSet, restSet, h]
  have hd : Disjoint A.acceptSet A.restSet := Set.disjoint_left.2 fun q h₁ h₂ ↦ h₂.2 h₁.2
  rw [liveCount, hu, Set.ncard_union_eq hd]
  rfl

/-- A state of `S` is reachable: some word leads to it from `(∅, fresh)`. -/
def SReachable (s : Set σ × Option σ) : Prop := ∃ w tr, A.SPath (∅, none) w tr s

/-- The states `(O, q)` with `q` live and not fresh and no accepting obligation. -/
def tokenStates : Set (Set σ × Option σ) :=
  (fun p : Set σ × σ ↦ (p.1, some p.2)) '' (𝒫 A.restSet ×ˢ A.liveSet)

/-- The fresh states `(O ∪ {q}, fresh)` in which the live state `q` is the only accepting
obligation. -/
def freshStates : Set (Set σ × Option σ) :=
  (fun p : Set σ × σ ↦ (insert p.2 p.1, none)) '' (𝒫 A.restSet ×ˢ A.acceptSet)

variable {A}

/-- The state `(∅, fresh)` of `S` is reachable. -/
theorem SReachable.init : A.SReachable (∅, none) := ⟨[], [], Path.nil _⟩

/-- A successor of a reachable state of `S` is reachable. -/
theorem SReachable.step {s s' : Set σ × Option σ} {a : α} (h : A.SReachable s)
    (hs : A.SStep s a s') :
    A.SReachable s' := by
  obtain ⟨w, tr, hp⟩ := h
  exact ⟨_, _, Path.append hp (Path.cons hs (Path.nil _))⟩

/-- When no member of `O'` accepts, `O'` consists of live states that do not accept. -/
theorem oblStep_subset_restSet {O : Set σ} {a : α} (h : ∀ r ∈ A.oblStep O a, ¬ A.Accepting r) :
    A.oblStep O a ⊆ A.restSet := fun r hr ↦ ⟨hr.choose_spec.2.2, h r hr⟩

/-- A property of the initial state that the transitions of `S` preserve holds of every reachable
state. -/
theorem SReachable.induction {P : Set σ × Option σ → Prop} (h₀ : P (∅, none))
    (hstep : ∀ s a s', P s → A.SStep s a s' → P s') {s : Set σ × Option σ} (h : A.SReachable s) :
    P s := by
  obtain ⟨w, tr, hp⟩ := h
  generalize ((∅, none) : Set σ × Option σ) = s₀ at h₀ hp
  induction hp with
  | nil s => exact h₀
  | cons hs _ ih => exact ih (hstep _ _ _ h₀ hs)

/-- The image of the empty set of obligations on any symbol is empty. -/
theorem oblStep_empty_eq (a : α) : A.oblStep ∅ a = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨_, ho, _⟩ ↦ ho

/-- A transition of `S` enters a state of one of the two forms. -/
theorem SStep.target_mem {s s' : Set σ × Option σ} {a : α} (h : A.SStep s a s') :
    s' ∈ A.tokenStates ∪ A.freshStates := by
  obtain ⟨hprov, q', -, hlive, rfl | ⟨hacc, rfl⟩⟩ := h
  · exact Or.inl ⟨(_, q'), ⟨oblStep_subset_restSet hprov, hlive⟩, rfl⟩
  · exact Or.inr ⟨(_, q'), ⟨oblStep_subset_restSet hprov, hlive, hacc⟩, rfl⟩

/-- A reachable state of `S` is the initial one or of one of the two forms. -/
theorem SReachable.mem {s : Set σ × Option σ} (h : A.SReachable s) :
    s ∈ insert (∅, none) (A.tokenStates ∪ A.freshStates) := by
  obtain ⟨w, tr, hp⟩ := h
  rcases Path.snoc_cases hp with ⟨-, rfl⟩ | ⟨u, a, tr₁, m, -, -, hs⟩
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ hs.target_mem

/-- In a reachable state `(O, q)` of `S` with `q` not fresh, `q` is live and the obligations are
live states none of which accepts. -/
theorem SReachable.token {O : Set σ} {q : σ} (h : A.SReachable (O, some q)) :
    A.Live q ∧ ∀ o ∈ O, A.Live o ∧ ¬ A.Accepting o := by
  rcases h.mem with h | ⟨p, ⟨hO, hq⟩, h⟩ | ⟨p, -, h⟩
  · cases h
  · cases h
    exact ⟨hq, hO⟩
  · cases h

/-- A reachable fresh state of `S` other than the initial one is `(O' ∪ {q'}, fresh)` with `q'` live
and accepting and `O'` a set of live states none of which accepts. -/
theorem SReachable.fresh {X : Set σ} (h : A.SReachable (X, none)) (hne : X ≠ ∅) :
    ∃ O' q', X = insert q' O' ∧ A.Live q' ∧ A.Accepting q' ∧ ∀ o ∈ O',
      A.Live o ∧ ¬ A.Accepting o := by
  rcases h.mem with h | ⟨p, -, h⟩ | ⟨p, ⟨hO, hq⟩, h⟩
  · cases h
    exact absurd rfl hne
  · cases h
  · cases h
    exact ⟨p.1, p.2, rfl, hq.1, hq.2, hO⟩

/-- In a reachable fresh state of `S` other than the initial one all obligations are live and
exactly one of them accepts. -/
theorem SReachable.fresh_unique {X : Set σ} (h : A.SReachable (X, none)) (hne : X ≠ ∅) :
    (∀ o ∈ X, A.Live o) ∧ ∃ q' ∈ X, A.Accepting q' ∧ ∀ o ∈ X, A.Accepting o → o = q' := by
  obtain ⟨O', q', rfl, hlive, hacc, hO⟩ := h.fresh hne
  refine ⟨?_, q', Set.mem_insert _ _, hacc, ?_⟩
  · rintro o (rfl | ho)
    · exact hlive
    · exact (hO o ho).1
  · rintro o (rfl | ho) hoacc
    · rfl
    · exact absurd hoacc (hO o ho).2

variable (A)

/-- There are at most `n 2^r` states of the first form. -/
theorem ncard_tokenStates_le [Finite σ] : A.tokenStates.ncard ≤ A.liveCount * 2 ^ A.restCount := by
  refine (Set.ncard_image_le).trans ?_
  rw [Set.ncard_prod, Set.ncard_powerset, Nat.mul_comm]
  rfl

/-- There are at most `f 2^r` states of the second form. -/
theorem ncard_freshStates_le [Finite σ] :
    A.freshStates.ncard ≤ A.acceptCount * 2 ^ A.restCount := by
  refine (Set.ncard_image_le).trans ?_
  rw [Set.ncard_prod, Set.ncard_powerset, Nat.mul_comm]
  rfl

/-- `S` has at most `(n + f) 2^r + 1` reachable states. -/
theorem ncard_sReachable_le [Finite σ] :
    {s | A.SReachable s}.ncard ≤ (A.liveCount + A.acceptCount) * 2 ^ A.restCount + 1 := by
  have hsub : {s | A.SReachable s} ⊆
    insert (∅, none) (A.tokenStates ∪ A.freshStates) := fun s hs ↦ hs.mem
  have h₁ := Set.ncard_le_ncard hsub
  have h₂ := Set.ncard_insert_le ((∅, none) : Set σ × Option σ) (A.tokenStates ∪ A.freshStates)
  have h₃ := Set.ncard_union_le A.tokenStates A.freshStates
  have h₄ := A.ncard_tokenStates_le
  have h₅ := A.ncard_freshStates_le
  rw [Nat.add_mul]
  omega

/-! ### The failure states of `F` -/

/-- A state of `F` is reachable: some word leads to it from `(∅, fresh)`. -/
def FReachable (f : FState σ) : Prop := ∃ w tr, A.FPath (.scan (∅, none)) w tr f

/-- The failure states `(O, q, fail)` with no accepting obligation and `q` either `⊥` or a live
state that does not accept. -/
def failStates : Set (FState σ) :=
  (fun p : Set σ × Option σ ↦ FState.fail p.1 p.2) ''
    (𝒫 A.restSet ×ˢ insert none (some '' A.restSet))

variable {A}

/-- A run of `F` that ends in a state of `S` is a run of `S`. -/
theorem FPath.to_spath {w : List α} {s s' : Set σ × Option σ} {tr : List (FState σ)}
    (h : A.FPath (.scan s) w tr (.scan s')) : ∃ tr', A.SPath s w tr' s' := by
  induction w generalizing s tr with
  | nil =>
    obtain ⟨-, h⟩ := Path.nil_iff.1 h
    cases h
    exact ⟨[], Path.nil _⟩
  | cons a w ih =>
    obtain ⟨m, tr', rfl, hstep, hrest⟩ := Path.cons_iff.1 h
    cases m with
    | scan s₂ =>
      obtain ⟨tr₂, hp⟩ := ih hrest
      exact ⟨_, Path.cons hstep hp⟩
    | fail O q =>
      obtain ⟨⟨O', q', h⟩, -⟩ := FPath.of_fail hrest
      cases h

/-- The reachable states that `F` shares with `S` are the reachable states of `S`. -/
theorem fReachable_scan_iff {s : Set σ × Option σ} : A.FReachable (.scan s) ↔ A.SReachable s :=
  ⟨fun ⟨w, _, hp⟩ ↦ ⟨w, FPath.to_spath hp⟩, fun ⟨w, _, hp⟩ ↦ ⟨w, _, FPath.of_spath hp⟩⟩

/-- A reachable failure state `(O, q, fail)` of `F` has no accepting obligation, its obligations are
live, and `q` is `⊥` or a live state that does not accept. -/
theorem FReachable.fail {O : Set σ} {q : Option σ} (h : A.FReachable (.fail O q)) :
    (∀ o ∈ O, A.Live o ∧ ¬ A.Accepting o) ∧ ∀ p, q = some p → A.Live p ∧ ¬ A.Accepting p := by
  obtain ⟨w, tr, hp⟩ := h
  rcases Path.snoc_cases hp with ⟨-, h⟩ | ⟨u, a, tr₁, m, -, -, hs⟩
  · cases h
  · refine ⟨?_, fun p hp ↦ ?_⟩
    · cases m with
      | scan s =>
        obtain ⟨-, hprov, rfl, -⟩ := hs
        exact oblStep_subset_restSet hprov
      | fail O₀ q₀ =>
        obtain ⟨hprov, rfl, -⟩ := hs
        exact oblStep_subset_restSet hprov
    · subst hp
      exact FStep.fail_state hs

/-- Every reachable failure state of `F` lies in `failStates`: no obligation accepts and `q` is `⊥`
or a live state that does not accept. -/
theorem FReachable.fail_mem {O : Set σ} {q : Option σ} (h : A.FReachable (.fail O q)) :
    FState.fail O q ∈ A.failStates := by
  refine ⟨(O, q), ⟨h.fail.1, ?_⟩, rfl⟩
  cases q with
  | none => exact Set.mem_insert _ _
  | some p => exact Set.mem_insert_of_mem _ ⟨p, h.fail.2 p rfl, rfl⟩

variable (A)

/-- There are at most `(r + 1) 2^r` failure states of that form. -/
theorem ncard_failStates_le [Finite σ] :
    A.failStates.ncard ≤ (A.restCount + 1) * 2 ^ A.restCount := by
  refine (Set.ncard_image_le).trans ?_
  rw [Set.ncard_prod, Set.ncard_powerset, Nat.mul_comm]
  refine Nat.mul_le_mul_right _ ((Set.ncard_insert_le _ _).trans (Nat.succ_le_succ ?_))
  exact Set.ncard_image_le

/-- `F` has at most `(r + 1) 2^r` reachable failure states. -/
theorem ncard_fReachable_fail_le [Finite σ] :
    {x | A.FReachable x ∧ ∃ O q, x = FState.fail O q}.ncard ≤
      (A.restCount + 1) * 2 ^ A.restCount := by
  refine le_trans (Set.ncard_le_ncard ?_ ((Set.toFinite _).image _)) A.ncard_failStates_le
  rintro x ⟨hx, O, q, rfl⟩
  exact hx.fail_mem

/-- `F` has at most `(2n + 1) 2^r + 1` reachable states. -/
theorem ncard_fReachable_le [Finite σ] :
    {x | A.FReachable x}.ncard ≤ (2 * A.liveCount + 1) * 2 ^ A.restCount + 1 := by
  have hsub : {x | A.FReachable x} ⊆ FState.scan '' {s | A.SReachable s} ∪ A.failStates := by
    rintro (s | ⟨O, q⟩) hx
    · exact Or.inl ⟨s, fReachable_scan_iff.1 hx, rfl⟩
    · exact Or.inr hx.fail_mem
  have h₁ := Set.ncard_le_ncard hsub (((Set.toFinite _).image _).union ((Set.toFinite _).image _))
  have h₂ := Set.ncard_union_le (FState.scan '' {s | A.SReachable s}) A.failStates
  have h₃ : (FState.scan '' {s | A.SReachable s}).ncard ≤ _ := Set.ncard_image_le
  have h₄ := A.ncard_sReachable_le
  have h₅ := A.ncard_failStates_le
  have h₆ : (2 * A.liveCount + 1) * 2 ^ A.restCount =
      (A.liveCount + A.acceptCount) * 2 ^ A.restCount + (A.restCount + 1) * 2 ^ A.restCount := by
    rw [← Nat.add_mul, A.liveCount_eq]
    congr 1
    omega
  omega

/-!
### The token set `a`, `ab`, `b`

All four states are live, three accept, and seven states of `S` are reachable, against the bound of
fifteen.
-/

namespace AB

open Examples Examples.Sym

/-- The state `q0` is live. -/
theorem live_q0 : aut.Live .q0 := live_of_runs [] [a] (by decide) (by decide)

/-- The state `qb` is live. -/
theorem live_qb : aut.Live .qb := live_of_runs [b] [] (by decide) (by decide)

/-- The live states are all four states `q0`, `qa`, `qab` and `qb`. -/
theorem liveSet_eq : aut.liveSet = {.q0, .qa, .qab, .qb} := by
  ext q
  cases q <;> simp [liveSet, live_q0, live_qa, live_qab, live_qb]

/-- A state accepts exactly when it is not `q0`. -/
theorem accepting_iff (q : Q) : aut.Accepting q ↔ q ≠ .q0 := by
  cases q
  · exact ⟨fun ⟨_, h⟩ ↦ (by cases h), fun h ↦ absurd rfl h⟩
  · exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨1, rfl⟩⟩
  · exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨2, rfl⟩⟩
  · exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨3, rfl⟩⟩

/-- The live states that accept are `qa`, `qab` and `qb`. -/
theorem acceptSet_eq : aut.acceptSet = {.qa, .qab, .qb} := by
  ext q
  cases q <;> simp [acceptSet, accepting_iff, live_qa, live_qab, live_qb]

/-- The only live state that does not accept is `q0`. -/
theorem restSet_eq : aut.restSet = {.q0} := by
  ext q
  cases q <;> simp [restSet, accepting_iff, live_q0]

/-- Over the tokens `a`, `ab` and `b`: `n = 4`, `f = 3` and `r = 1`. -/
theorem cards : aut.liveCount = 4 ∧ aut.acceptCount = 3 ∧ aut.restCount = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [liveCount, liveSet_eq]
    simp [Set.ncard_insert_of_notMem]
  · rw [acceptCount, acceptSet_eq]
    simp [Set.ncard_insert_of_notMem]
  · rw [restCount, restSet_eq, Set.ncard_singleton]

/-- The seven reachable states of `S`. -/
def sStates : Set (Set Q × Option Q) :=
  {(∅, none), (∅, some .qa), ({.qa}, none), (∅, some .qb), ({.qb}, none),
    (∅, some .qab), ({.qab}, none)}

/-- Every transition of the automaton enters an accepting state, so obligations that pass a symbol
leave nothing. -/
theorem oblStep_eq_empty {O : Set Q} {x : Sym} (h : ∀ r ∈ aut.oblStep O x, ¬ aut.Accepting r) :
    aut.oblStep O x = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun r hr ↦ h r hr ?_
  obtain ⟨o, -, hstep, -⟩ := hr
  cases o <;> cases x <;> cases hstep <;> exact ⟨_, rfl⟩

/-- The seven reachable states of `S` are closed under the transitions of `S`. -/
theorem sStates_closed (s : Set Q × Option Q) (x : Sym) (s' : Set Q × Option Q) (hs : s ∈ sStates)
    (h : aut.SStep s x s') : s' ∈ sStates := by
  obtain ⟨hprov, q', hq', -, h⟩ := h
  rw [oblStep_eq_empty hprov] at h
  simp only [sStates, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases x <;> cases hq' <;>
    rcases h with rfl | ⟨-, rfl⟩ <;> simp [sStates]

/-- The reachable states of `S` over the tokens `a`, `ab` and `b` are exactly these seven. -/
theorem sReachable_eq : {s | aut.SReachable s} = sStates := by
  refine Set.Subset.antisymm (fun s hs ↦ ?_) ?_
  · exact SReachable.induction (Set.mem_insert _ _) (fun s x s' ↦ sStates_closed s x s') hs
  · have hprov : ∀ (O : Set Q) (x : Sym), aut.oblStep O x = ∅ →
      ∀ r ∈ aut.oblStep O x, ¬ aut.Accepting r :=
      fun O x h r hr ↦ absurd (h ▸ hr) (Set.notMem_empty r)
    have e := oblStep_empty_eq (A := aut)
    have ha : aut.SReachable (∅, some .qa) := by
      have := SReachable.init.step ⟨hprov ∅ a (e a), .qa, rfl, live_qa, Or.inl rfl⟩
      rwa [e] at this
    have ha' : aut.SReachable ({.qa}, none) := by
      have := SReachable.init.step ⟨hprov ∅ a (e a), .qa, rfl, live_qa, Or.inr ⟨⟨1, rfl⟩, rfl⟩⟩
      rwa [e, insert_empty_eq] at this
    have hb : aut.SReachable (∅, some .qb) := by
      have := SReachable.init.step ⟨hprov ∅ b (e b), .qb, rfl, live_qb, Or.inl rfl⟩
      rwa [e] at this
    have hb' : aut.SReachable ({.qb}, none) := by
      have := SReachable.init.step ⟨hprov ∅ b (e b), .qb, rfl, live_qb, Or.inr ⟨⟨3, rfl⟩, rfl⟩⟩
      rwa [e, insert_empty_eq] at this
    have hab : aut.SReachable (∅, some .qab) := by
      have := ha.step ⟨hprov ∅ b (e b), .qab, rfl, live_qab, Or.inl rfl⟩
      rwa [e] at this
    have hab' : aut.SReachable ({.qab}, none) := by
      have := ha.step ⟨hprov ∅ b (e b), .qab, rfl, live_qab, Or.inr ⟨⟨2, rfl⟩, rfl⟩⟩
      rwa [e, insert_empty_eq] at this
    intro s hs
    simp only [sStates, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [SReachable.init, ha, ha', hb, hb', hab, hab']

/-- Seven states of `S` are reachable, and the bound `(n + f) 2^r + 1` is fifteen. -/
theorem ncard_sReachable :
    {s | aut.SReachable s}.ncard = 7 ∧
      (aut.liveCount + aut.acceptCount) * 2 ^ aut.restCount + 1 = 15 := by
  obtain ⟨h₁, h₂, h₃⟩ := cards
  refine ⟨?_, by simp [h₁, h₂, h₃]⟩
  rw [sReachable_eq, sStates]
  simp [Set.ncard_insert_of_notMem]

end AB

end Automaton

end SplitPoints
