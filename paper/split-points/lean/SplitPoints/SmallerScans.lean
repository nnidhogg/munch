module

public import Mathlib.Data.Set.Card.Arithmetic
public import Mathlib.Tactic.Ring
public import SplitPoints.ScanBounds

/-!
# The smaller automaton for the complete scans

Section 5.4, the smaller automata after Proposition 6. Among the reachable states of `S`, a state
`(O, q)` with `q` not fresh and `q ∈ O` reaches no fresh state and is deleted, and a fresh state
`(O ∪ {q}, fresh)` other than the initial one is merged with `(O, q)`. The merged automaton accepts
exactly the completely tokenizable words with at most `f 2^r + r 2^(r-1) + 1` reachable states.

The counts are stated with `Set.ncard` of the set of reachable states, over a finite state set.
-/

@[expose] public section

namespace SplitPoints

universe u v w

/-- The states of the merged automaton for the complete scans: the initial state `none`, and
`(O, q)`, which stands for the state `(O, q)` of `S` and, when `q` accepts, also for
`(O ∪ {q}, fresh)`. -/
abbrev MSState (σ : Type v) : Type v := Option (Set σ × σ)

namespace Automaton

variable {α : Type u} {σ : Type v} {τ : Type w} (A : Automaton α σ τ)

/-- The states of `S` a merged state stands for: the initial state for itself, `(O, q)` for `(O, q)`
and, when `q` accepts, for `(O ∪ {q}, fresh)`. -/
def Stands : MSState σ → Set σ × Option σ → Prop
  | none, s => s = (∅, none)
  | some (O, q), s => s = (O, some q) ∨ A.Accepting q ∧ s = (insert q O, none)

/-- The transitions of the merged automaton: those of `S` that leave a state the source stands for
and enter a state `(O', q')` with `q'` not fresh and `q' ∉ O'`. The transitions of `S` into a fresh
state are those into its partner, so they need no clause. -/
def MSStep (m : MSState σ) (a : α) (m' : MSState σ) : Prop :=
  ∃ O' q', m' = some (O', q') ∧ q' ∉ O' ∧ ∃ s, A.Stands m s ∧ A.SStep s a (O', some q')

/-- The final states of the merged automaton: the initial state and the merged states. -/
def MSFinal : MSState σ → Prop
  | none => True
  | some (_, q) => A.Accepting q

/-- A run of the merged automaton with the states it enters. -/
abbrev MSPath (m : MSState σ) (w : List α) (tr : List (MSState σ)) (m' : MSState σ) : Prop :=
  Path A.MSStep m w tr m'

/-- The merged automaton accepts `w`: a run from the initial state ends in a final state. -/
def MSAccepts (w : List α) : Prop := ∃ tr m, A.MSPath none w tr m ∧ A.MSFinal m

/-- A state of the merged automaton is reachable. -/
def MSReachable (m : MSState σ) : Prop := ∃ w tr, A.MSPath none w tr m

variable {A}

/-- A state is final exactly when it stands for a fresh state of `S`. -/
theorem msFinal_iff {m : MSState σ} : A.MSFinal m ↔ ∃ X, A.Stands m (X, none) := by
  rcases m with _ | ⟨O, q⟩
  · exact ⟨fun _ ↦ ⟨∅, rfl⟩, fun _ ↦ trivial⟩
  · constructor
    · exact fun h ↦ ⟨_, Or.inr ⟨h, rfl⟩⟩
    · rintro ⟨X, h | ⟨h, -⟩⟩
      · cases h
      · exact h

/-- Every transition of `S` to `(O', q')` with `q'` accepting comes with one from the same state on
the same symbol to `(O' ∪ {q'}, fresh)`. -/
theorem SStep.fresh_of_token {s : Set σ × Option σ} {a : α} {O' : Set σ} {q' : σ}
    (h : A.SStep s a (O', some q')) (hacc : A.Accepting q') :
    A.SStep s a (insert q' O', none) := by
  obtain ⟨hprov, q'', hq'', hlive, h | ⟨-, h⟩⟩ := h
  · cases h
    exact ⟨hprov, _, hq'', hlive, Or.inr ⟨hacc, rfl⟩⟩
  · cases h

/-- Every transition of `S` to a fresh state `(O' ∪ {q'}, fresh)` comes with one from the same state
on the same symbol to `(O', q')`, where `q'` accepts and no member of `O'` does. -/
theorem SStep.token_of_fresh {s : Set σ × Option σ} {a : α} {X : Set σ}
    (h : A.SStep s a (X, none)) :
    ∃ O' q', X = insert q' O' ∧ A.Accepting q' ∧ q' ∉ O' ∧ A.SStep s a (O', some q') := by
  obtain ⟨hprov, q', hq', hlive, h | ⟨hacc, h⟩⟩ := h
  · cases h
  · cases h
    exact ⟨_, q', rfl, hacc, fun hmem ↦ hprov q' hmem hacc, hprov, q', hq', hlive, Or.inl rfl⟩

/-- A state `(O, q)` of `S` with `q` not fresh and `q ∈ O` reaches only states of the same kind, so
no fresh state. -/
theorem SPath.stuck {w : List α} {O : Set σ} {q : σ} {tr : List (Set σ × Option σ)}
    {s' : Set σ × Option σ} (h : A.SPath (O, some q) w tr s') (hq : q ∈ O) :
    ∃ O' q', s' = (O', some q') ∧ q' ∈ O' := by
  induction w generalizing O q tr with
  | nil =>
    obtain ⟨-, rfl⟩ := Path.nil_iff.1 h
    exact ⟨O, q, rfl, hq⟩
  | cons a w ih =>
    obtain ⟨m, tr', rfl, ⟨hprov, q', hq', hlive, hm⟩, hrest⟩ := Path.cons_iff.1 h
    have hmem : q' ∈ A.oblStep O a := ⟨q, hq, hq', hlive⟩
    rcases hm with rfl | ⟨hacc, -⟩
    · exact ih hrest hmem
    · exact absurd hacc (hprov q' hmem)

/-- No run of `S` from a state `(O, q)` with `q ∈ O` ends in a fresh state. -/
theorem SPath.not_fresh {w : List α} {O X : Set σ} {q : σ} {tr : List (Set σ × Option σ)}
    (hq : q ∈ O) :
    ¬ A.SPath (O, some q) w tr (X, none) := fun h ↦ by
  obtain ⟨_, _, h', -⟩ := SPath.stuck h hq
  cases h'

/-- The two states of a pair have exactly the same predecessor-symbol pairs: when `q'` accepts and
no member of `O'` does, the transitions of `S` into `(O', q')` and into `(O' ∪ {q'}, fresh)` leave
the same states on the same symbols. -/
theorem sstep_token_iff_fresh {s : Set σ × Option σ} {a : α} {O' : Set σ} {q' : σ}
    (hacc : A.Accepting q') (hO : ∀ o ∈ O', ¬ A.Accepting o) :
    A.SStep s a (O', some q') ↔ A.SStep s a (insert q' O', none) := by
  refine ⟨fun h ↦ h.fresh_of_token hacc, fun h ↦ ?_⟩
  obtain ⟨O'', q'', heq, hacc'', hq'', hstep⟩ := h.token_of_fresh
  have hq : q'' = q' := by
    have hmem : q'' ∈ insert q' O' := heq ▸ Set.mem_insert q'' O''
    exact hmem.resolve_right fun hm ↦ hO q'' hm hacc''
  subst hq
  have hOO : O'' = O' := by
    ext o
    constructor
    · intro ho
      have hmem : o ∈ insert q'' O' := heq ▸ Set.mem_insert_of_mem q'' ho
      exact hmem.resolve_left fun h ↦ hq'' (h ▸ ho)
    · intro ho
      have hmem : o ∈ insert q'' O'' := heq ▸ Set.mem_insert_of_mem q'' ho
      exact hmem.resolve_left fun h ↦ hO o ho (h ▸ hacc)
  exact hOO ▸ hstep

/-- The states of `S` that are kept: `(O, q)` with `q` not fresh is kept when `q ∉ O`. -/
def Kept (s : Set σ × Option σ) : Prop := ∀ q, s.2 = some q → q ∉ s.1

/-- A state of `S` from which a fresh state is reached is kept. -/
theorem SPath.kept {w : List α} {s : Set σ × Option σ} {X : Set σ} {tr : List (Set σ × Option σ)}
    (h : A.SPath s w tr (X, none)) : Kept s := by
  obtain ⟨O, q⟩ := s
  rintro q rfl hq
  obtain ⟨O', q', h', -⟩ := SPath.stuck h hq
  cases h'

/-- A kept state of `S` is entered from kept states only. -/
theorem Kept.of_sstep {s s' : Set σ × Option σ} {a : α} (h : A.SStep s a s') (hk : Kept s') :
    Kept s := by
  obtain ⟨O, q⟩ := s
  rintro q rfl hq
  obtain ⟨O', q', rfl, hq'⟩ := SPath.stuck (Path.cons h (Path.nil _)) hq
  exact hk q' rfl hq'

/-- The two states of a merged pair have the same predecessors: a transition of the merged automaton
into a state enters, in `S`, every state that it stands for, from one state the source stands for.
-/
theorem MSStep.lift {m m' : MSState σ} {a : α} (h : A.MSStep m a m') {s' : Set σ × Option σ}
    (hs' : A.Stands m' s') : ∃ s, A.Stands m s ∧ A.SStep s a s' := by
  obtain ⟨O', q', rfl, -, s, hs, hstep⟩ := h
  rcases hs' with rfl | ⟨hacc, rfl⟩
  · exact ⟨s, hs, hstep⟩
  · exact ⟨s, hs, hstep.fresh_of_token hacc⟩

/-- A transition of `S` into a kept state, from a state a merged state stands for, is a transition
of the merged automaton. -/
theorem MSStep.of_sstep {m : MSState σ} {s s' : Set σ × Option σ} {a : α} (hs : A.Stands m s)
    (h : A.SStep s a s') (hk : Kept s') : ∃ m', A.MSStep m a m' ∧ A.Stands m' s' := by
  obtain ⟨O', q'⟩ := s'
  cases q' with
  | some q' => exact ⟨some (O', q'), ⟨O', q', rfl, hk q' rfl, s, hs, h⟩, Or.inl rfl⟩
  | none =>
    obtain ⟨O'', q', rfl, hacc, hq', hstep⟩ := h.token_of_fresh
    exact ⟨some (O'', q'), ⟨O'', q', rfl, hq', s, hs, hstep⟩, Or.inr ⟨hacc, rfl⟩⟩

/-- A run of the merged automaton lifts to `S` from its last state backward: for every state of `S`
the last state stands for there is a run of `S` on the same word that ends there and starts in a
state the first state stands for. -/
theorem MSPath.lift {m m' : MSState σ} {w : List α} {tr : List (MSState σ)} (h : A.MSPath m w tr m')
    {s' : Set σ × Option σ} (hs' : A.Stands m' s') :
    ∃ s tr', A.Stands m s ∧ A.SPath s w tr' s' := by
  induction h with
  | nil m => exact ⟨s', [], hs', Path.nil _⟩
  | cons hstep _ ih =>
    obtain ⟨s₁, tr₁, hs₁, hp⟩ := ih hs'
    obtain ⟨s, hs, hstep'⟩ := hstep.lift hs₁
    exact ⟨s, _, hs, Path.cons hstep' hp⟩

/-- A run of `S` into a kept state is a run of the merged automaton. -/
theorem MSPath.of_spath {w : List α} {s s' : Set σ × Option σ} {tr : List (Set σ × Option σ)}
    (h : A.SPath s w tr s') (hk : Kept s') {m : MSState σ} (hs : A.Stands m s) :
    ∃ tr' m', A.MSPath m w tr' m' ∧ A.Stands m' s' := by
  induction h generalizing m with
  | nil s => exact ⟨[], m, Path.nil _, hs⟩
  | @cons s s₁ s' a w tr hstep hp ih =>
    have hk₁ : Kept s₁ := by
      clear ih hstep hs
      induction hp with
      | nil s => exact hk
      | cons hstep' _ ih' => exact Kept.of_sstep hstep' (ih' hk)
    obtain ⟨m₁, hm, hs₁⟩ := MSStep.of_sstep hs hstep hk₁
    obtain ⟨tr', m', hp', hs'⟩ := ih hk hs₁
    exact ⟨_, m', Path.cons hm hp', hs'⟩

/-- The initial merged state stands only for the state `(∅, fresh)` of `S`. -/
theorem stands_none {s : Set σ × Option σ} : A.Stands none s ↔ s = (∅, none) := Iff.rfl

/-- The merged automaton accepts exactly the words that `S` accepts. -/
theorem msAccepts_iff_sAccepts (w : List α) : A.MSAccepts w ↔ A.SAccepts w := by
  constructor
  · rintro ⟨tr, m, hp, hfin⟩
    obtain ⟨X, hX⟩ := msFinal_iff.1 hfin
    obtain ⟨s, tr', hs, hp'⟩ := hp.lift hX
    cases stands_none.1 hs
    exact ⟨tr', X, hp'⟩
  · rintro ⟨tr, O, hp⟩
    obtain ⟨tr', m', hp', hs'⟩ := MSPath.of_spath hp (fun q hq ↦ by cases hq) (stands_none.2 rfl)
    exact ⟨tr', m', hp', msFinal_iff.2 ⟨O, hs'⟩⟩

/-- **The smaller automaton for the complete scans.** The merged automaton accepts exactly the
completely tokenizable words. -/
theorem merged_complete_scans (A : Automaton α σ τ) (w : List α) : A.MSAccepts w ↔ A.Complete w :=
  (msAccepts_iff_sAccepts w).trans (complete_scans A w).1

/-- The reachable states of the merged automaton other than the initial one are the reachable states
`(O, q)` of `S` with `q` not fresh and `q ∉ O`. -/
theorem msReachable_some_iff {O : Set σ} {q : σ} :
    A.MSReachable (some (O, q)) ↔ A.SReachable (O, some q) ∧ q ∉ O := by
  constructor
  · rintro ⟨w, tr, hp⟩
    obtain ⟨s, tr', hs, hp'⟩ := hp.lift (s' := (O, some q)) (Or.inl rfl)
    cases stands_none.1 hs
    refine ⟨⟨w, tr', hp'⟩, ?_⟩
    rcases Path.snoc_cases hp with ⟨-, h⟩ | ⟨u, a, tr₁, m, -, -, O', q', h, hq', -⟩
    · cases h
    · cases h
      exact hq'
  · rintro ⟨⟨w, tr, hp⟩, hq⟩
    obtain ⟨tr', m', hp', hs'⟩ :=
      MSPath.of_spath hp (fun q' h' ↦ by cases h'; exact hq) (stands_none.2 rfl)
    rcases m' with _ | ⟨O₂, q₂⟩
    · cases stands_none.1 hs'
    · rcases hs' with h | ⟨-, h⟩
      · cases h
        exact ⟨w, tr', hp'⟩
      · cases h

/-! ### The count -/

variable (A)

/-- The pairs `(O, q)` with `q` live and accepting and `O` a set of live states that do not accept.
-/
def acceptKept : Set (Set σ × σ) := 𝒫 A.restSet ×ˢ A.acceptSet

/-- The pairs `(O, q)` with `q` live and not accepting and `O` a set of other live states that do
not accept. -/
def restKept : Set (Set σ × σ) := {p | p.2 ∈ A.restSet ∧ p.1 ⊆ A.restSet \ {p.2}}

/-- At most `f 2^r` kept states have an accepting `q`. -/
theorem ncard_acceptKept_le [Finite σ] : A.acceptKept.ncard ≤ A.acceptCount * 2 ^ A.restCount := by
  rw [acceptKept, Set.ncard_prod, Set.ncard_powerset, Nat.mul_comm]
  exact Nat.le_refl _

/-- At most `r 2^(r-1)` kept states have a `q` that does not accept, since `O` then lies among the
other `r - 1` states that do not accept. -/
theorem ncard_restKept_le [Finite σ] : A.restKept.ncard ≤ A.restCount * 2 ^ (A.restCount - 1) := by
  have hfin : A.restSet.Finite := Set.toFinite _
  have hsub : A.restKept ⊆ ⋃ q ∈
    hfin.toFinset, (fun O : Set σ ↦ (O, q)) '' 𝒫 (A.restSet \ {q}) := by
    rintro ⟨O, q⟩ ⟨hq, hO⟩
    exact Set.mem_biUnion (hfin.mem_toFinset.2 hq) ⟨O, hO, rfl⟩
  refine (Set.ncard_le_ncard hsub).trans ((Finset.set_ncard_biUnion_le _ _).trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ (2 ^ (A.restCount - 1)) fun q hq ↦ ?_).trans ?_
  · refine (Set.ncard_image_le).trans ?_
    rw [Set.ncard_powerset, Set.ncard_sdiff_singleton_of_mem (hfin.mem_toFinset.1 hq)]
    exact Nat.le_refl _
  · rw [← Set.ncard_eq_toFinset_card A.restSet hfin, smul_eq_mul]
    exact Nat.le_refl _

variable {A}

/-- A reachable state of the merged automaton is the initial one or a kept pair. -/
theorem MSReachable.mem {m : MSState σ} (h : A.MSReachable m) :
    m ∈ insert none (some '' (A.acceptKept ∪ A.restKept)) := by
  obtain ⟨w, tr, hp⟩ := h
  rcases Path.snoc_cases hp with ⟨-, rfl⟩ | ⟨u, a, tr₁, m₀, -, -, O', q', rfl, hq', s, -, hstep⟩
  · exact Set.mem_insert _ _
  · obtain ⟨hprov, q'', -, hlive, h | ⟨-, h⟩⟩ := hstep
    · cases h
      refine Set.mem_insert_of_mem _ ⟨(_, q'), ?_, rfl⟩
      by_cases hacc : A.Accepting q'
      · exact Or.inl ⟨oblStep_subset_restSet hprov, hlive, hacc⟩
      · exact Or.inr
          ⟨⟨hlive, hacc⟩, fun o ho ↦
          ⟨oblStep_subset_restSet hprov ho, fun (h : o = q') ↦ hq' (h ▸ ho)⟩⟩
    · cases h

variable (A)

/-- **The smaller automaton for the complete scans, its size.** The merged automaton has at most
`f 2^r + r 2^(r-1) + 1` reachable states. -/
theorem ncard_msReachable_le [Finite σ] :
    {m | A.MSReachable m}.ncard ≤
      A.acceptCount * 2 ^ A.restCount + A.restCount * 2 ^ (A.restCount - 1) + 1 := by
  have hsub : {m | A.MSReachable m} ⊆
    insert none (some '' (A.acceptKept ∪ A.restKept)) := fun m hm ↦ hm.mem
  have h₁ := Set.ncard_le_ncard hsub
  have h₂ := Set.ncard_insert_le (none : MSState σ) (some '' (A.acceptKept ∪ A.restKept))
  have h₃ : (some '' (A.acceptKept ∪ A.restKept)).ncard ≤ _ := Set.ncard_image_le
  have h₄ := Set.ncard_union_le A.acceptKept A.restKept
  have h₅ := A.ncard_acceptKept_le
  have h₆ := A.ncard_restKept_le
  omega

/-- `f 2^r + r 2^(r-1) = (n + f) 2^(r-1)` for `r ≥ 1`, with `n = f + r`. -/
theorem merged_bound_eq (f r : ℕ) (hr : 1 ≤ r) :
    f * 2 ^ r + r * 2 ^ (r - 1) = (f + r + f) * 2 ^ (r - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [Nat.add_sub_cancel, pow_succ]
  ring

/-- For `r ≥ 1` the merged automaton has at most `(n + f) 2^(r-1) + 1` reachable states. -/
theorem ncard_msReachable_le' [Finite σ] (hr : 1 ≤ A.restCount) :
    {m | A.MSReachable m}.ncard ≤ (A.liveCount + A.acceptCount) * 2 ^ (A.restCount - 1) + 1 := by
  rw [A.liveCount_eq, ← merged_bound_eq _ _ hr]
  exact A.ncard_msReachable_le

/-- When every live state accepts, `r = 0`, the merged automaton has at most `n + 1` reachable
states. -/
theorem ncard_msReachable_le_of_restCount_eq_zero [Finite σ] (hr : A.restCount = 0) :
    {m | A.MSReachable m}.ncard ≤ A.liveCount + 1 := by
  have := A.ncard_msReachable_le
  rw [A.liveCount_eq]
  simp only [hr] at this ⊢
  omega

/-!
### The token set `a`, `ab`, `b`

The merged automaton has four reachable states, against seven of `S` and the bound of eight.
-/

namespace AB

open Examples Examples.Sym

/-- The merged automaton accepts `ab` and `ba` and rejects `c` and `ac`. -/
theorem ms_accepts_and_rejects :
    aut.MSAccepts [a, b] ∧ aut.MSAccepts [b, a] ∧ ¬ aut.MSAccepts [c] ∧ ¬ aut.MSAccepts [a, c] :=
  ⟨(merged_complete_scans aut [a, b]).2 (by decide : aut.con [a, b] = 2),
    (merged_complete_scans aut [b, a]).2 (by decide : aut.con [b, a] = 2),
    fun h ↦ absurd ((merged_complete_scans aut [c]).1 h) (by decide : aut.con [c] ≠ 1),
    fun h ↦ absurd ((merged_complete_scans aut [a, c]).1 h) (by decide : aut.con [a, c] ≠ 2)⟩

/-- The reachable states of the merged automaton over the tokens `a`, `ab` and `b` are the initial
state and one merged state for each token. -/
theorem msReachable_eq :
    {m | aut.MSReachable m} = {none, some (∅, .qa), some (∅, .qb), some (∅, .qab)} := by
  ext m
  rcases m with _ | ⟨O, q⟩
  · exact ⟨fun _ ↦ Set.mem_insert _ _, fun _ ↦ ⟨[], [], Path.nil _⟩⟩
  · have h : aut.SReachable (O, some q) ↔ (O, some q) ∈ sStates := by rw [← sReachable_eq]; rfl
    rw [Set.mem_ofPred_eq, msReachable_some_iff, h]
    simp only [sStates, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, Option.some.injEq]
    constructor
    · rintro ⟨h | h | h | h | h | h | h, -⟩ <;> simp_all
    · rintro (h | h | h | h) <;> simp_all

/-- Four states of the merged automaton are reachable, and the bound `f 2^r + r 2^(r-1) + 1` is
eight. -/
theorem ncard_msReachable :
    {m | aut.MSReachable m}.ncard = 4 ∧
      aut.acceptCount * 2 ^ aut.restCount + aut.restCount * 2 ^ (aut.restCount - 1) + 1 = 8 := by
  obtain ⟨-, h₂, h₃⟩ := cards
  refine ⟨?_, by simp [h₂, h₃]⟩
  rw [msReachable_eq]
  simp [Set.ncard_insert_of_notMem]

end AB

end Automaton

end SplitPoints
