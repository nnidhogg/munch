module

public import Mathlib.Basic.Finite.Prod
public import Mathlib.Basic.Finite.Sigma
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Data.Fintype.Powerset
public import SplitWindows.Quotient

/-!
# The chosen-origin automaton

Section 6.2: the chosen-origin automaton, Theorem 4 (it accepts exactly the windows the model
certifies, it is unambiguous, a state has at most two successors per byte, and its states number at
most `2 ^ n + n * 2 ^ (n - 1)`) and the combinatorial content of Corollary 1 (a certified window of
length below that count exists when any does).

The two invariants of the paper's proof are the lemmas `ChosenRun.of_U` and `ChosenRun.of_V`: every
run follows the clouds of the model, so a run is the list `chosenTrack` of states read off the
clouds and the chosen origin.
-/

@[expose] public section

namespace SplitPoints

universe u v w

/-- The states of the chosen-origin automaton. `U S`: no origin is chosen yet and the cloud occupies
the states of `S`. `V S q`: the chosen origin sits at `q` and the pairs carrying any other origin
occupy the states of `S`. -/
inductive ChosenState (σ : Type v) : Type v
  /-- No origin is chosen yet. -/
  | U (S : Set σ)
  /-- The chosen origin sits at `q`. -/
  | V (S : Set σ) (q : σ)

/-- The states of the chosen-origin automaton over a finite state type form a finite type. -/
instance {σ : Type v} [Finite σ] : Finite (ChosenState σ) :=
  Finite.of_injective
    (fun t : ChosenState σ ↦
      match t with
      | .U S => (Sum.inl S : Set σ ⊕ Set σ × σ)
      | .V S q => Sum.inr (S, q))
    (by rintro (S | ⟨S, q⟩) (S' | ⟨S', q'⟩) h <;> simp_all)

namespace Automaton

open ChosenState

variable {α : Type u} {σ : Type v} {τ : Type w} (A : Automaton α σ τ)

/-! ### The automaton -/

/-- The live image of `S` under `b`, with no state set aside. -/
def plainImage (S : Set σ) (b : α) : Set σ := {q' | A.Live q' ∧ ∃ q ∈ S, A.step q b = some q'}

/-- The seed of a `V` step: the state `δ(q₀, b)` when it is live and the support `S` contains an
accepting state. The set has at most one element. -/
def seed (S : Set σ) (b : α) : Set σ :=
  {r | A.Live r ∧ A.step A.init b = some r ∧ ∃ p ∈ S, A.Accepting p}

/-- The initial state `U(Q⁺)`. -/
def chosenInit : ChosenState σ := U {q | A.Live q}

/-- The transitions of the chosen-origin automaton, as the paragraph before Theorem 4 gives them. At
`U S` let `T = liveImage S b`, the live image with the contribution of `q₀` set aside when the
rename fires. Without a birth the successor is `U T`, when `T` is non-empty. With a birth at `r`,
declining it moves to `U (T ∪ {r})` and choosing it moves to `V T r`, allowed only when `r ∉ T`. At
`V S q` let `q' = δ(q, b)`, which must be live, and let `T` be the live image of `S` together with
the seed read from `S ∪ {q}`; the successor is `V T q'`, and there is none when `q' ∈ T`. -/
def ChosenStep : ChosenState σ → α → ChosenState σ → Prop
  | U S, b, U S' =>
    (A.birth S b = ∅ ∧ (A.liveImage S b).Nonempty ∧ S' = A.liveImage S b) ∨
      ∃ r ∈ A.birth S b, S' = A.liveImage S b ∪ {r}
  | U S, b, V S' q' => q' ∈ A.birth S b ∧ q' ∉ A.liveImage S b ∧ S' = A.liveImage S b
  | V _ _, _, U _ => False
  | V S q, b, V S' q' =>
    A.step q b = some q' ∧ A.Live q' ∧ q' ∉ A.plainImage S b ∪ A.seed (insert q S) b ∧
      S' = A.plainImage S b ∪ A.seed (insert q S) b

/-- A run of the automaton from `s` over a word, with the list `ts` of the states entered, one per
byte, and the state `t` it ends in. -/
def ChosenRun : ChosenState σ → List α → List (ChosenState σ) → ChosenState σ → Prop
  | s, [], ts, t => ts = [] ∧ t = s
  | s, b :: z, ts, t => ∃ s' ts', A.ChosenStep s b s' ∧ ts = s' :: ts' ∧ ChosenRun s' z ts' t

/-- The automaton accepts `W`: some run from `U(Q⁺)` over `W` ends in an accepting state `V(∅, q)`.
-/
def ChosenAccepts (W : List α) : Prop := ∃ ts q, A.ChosenRun A.chosenInit W ts (V ∅ q)

/-- The state set of the automaton: `U(S)` for `S ⊆ Q⁺`, and `V(S, q)` for `q ∈ Q⁺` and
`S ⊆ Q⁺ \ {q}`. -/
def chosenStates : Set (ChosenState σ) :=
  {t | (∃ S, S ⊆ {q | A.Live q} ∧ t = U S) ∨
    ∃ S q, A.Live q ∧ S ⊆ {q' | A.Live q'} \ {q} ∧ t = V S q}

/-! ### What a run tracks -/

/-- The states of a cloud occupied by pairs with an origin other than `o`. -/
def rest (C : Set (σ × Option ℕ)) (o : ℕ) : Set σ := {q | ∃ ω, ω ≠ some o ∧ (q, ω) ∈ C}

/-- The state after `u` of the run that chooses the origin `o`: the support of the cloud while `o`
is not born, and from its birth on the state of `o` beside the support of the other origins. -/
def chosenState (o : ℕ) (u : List α) : ChosenState σ :=
  if u.length ≤ o then U (occ (A.cloud u))
  else V (rest (A.cloud u) o) ((A.run A.init (u.drop o)).getD A.init)

/-- The states that the run choosing `o` enters over `z`, after the prefix `u`. -/
def chosenTrack (o : ℕ) : List α → List α → List (ChosenState σ)
  | _, [] => []
  | u, b :: z => A.chosenState o (u ++ [b]) :: chosenTrack o (u ++ [b]) z

variable {A}

/-- While `o` is not born, that is `|u| ≤ o`, the run choosing `o` is after `u` in the `U` state of
the support of the cloud after `u`. -/
theorem chosenState_of_le {o : ℕ} {u : List α} (h : u.length ≤ o) :
    A.chosenState o u = U (occ (A.cloud u)) :=
  ite_eq_left h

/-- When the cloud after `u` has the origin `o` at `q`, the run choosing `o` is after `u` in the `V`
state at `q` over the states of the other origins. -/
theorem chosenState_of_mem {o : ℕ} {u : List α} {q : σ} (h : (q, some o) ∈ A.cloud u) :
    A.chosenState o u = V (rest (A.cloud u) o) q := by
  obtain ⟨ho, hrun, -⟩ := mem_cloud_some.1 h
  rw [chosenState, ite_eq_right (by omega), hrun.run]
  rfl

/-- The run choosing `o` is in a `U` state exactly while `o` is not born. -/
theorem chosenState_eq_U_iff {o : ℕ} {u : List α} :
    (∃ S, A.chosenState o u = U S) ↔ u.length ≤ o := by
  constructor
  · rintro ⟨S, h⟩
    by_contra hlt
    rw [chosenState, ite_eq_right hlt] at h
    cases h
  · exact fun h ↦ ⟨_, chosenState_of_le h⟩

/-- The state at index `i` of the track over `z` after `u` is, for `i < |z|`, the state of the run
choosing `o` after `u` and the first `i + 1` bytes of `z`, and is absent otherwise. -/
theorem getElem?_chosenTrack (o : ℕ) (u z : List α) (i : ℕ) :
    (A.chosenTrack o u z)[i]? = if i < z.length then
      some (A.chosenState o (u ++ z.take (i + 1))) else none := by
  induction z generalizing u i with
  | nil => simp [chosenTrack]
  | cons b z ih =>
    cases i with
    | zero => simp [chosenTrack]
    | succ i => simp [chosenTrack, ih]

/-- The support of the initial cloud is the set of live states. -/
theorem occ_cloud_nil : occ (A.cloud []) = {q | A.Live q} := by
  ext q
  exact ⟨fun ⟨_, h⟩ ↦ h.1, fun h ↦ ⟨none, h, rfl⟩⟩

/-- The birth place of `S` under `b` has at most one element. -/
theorem birth_subsingleton {S : Set σ} {b : α} {r r' : σ} (h : r ∈ A.birth S b)
    (h' : r' ∈ A.birth S b) :
    r = r' :=
  Option.some.inj (h.2.1.symm.trans h'.2.1)

/-- A birth place `r` of `S` under `b` is the only one: the birth set is `{r}`. -/
theorem birth_eq_singleton {S : Set σ} {b : α} {r : σ} (h : r ∈ A.birth S b) :
    A.birth S b = {r} := by
  ext r'
  rw [Set.mem_singleton_iff]
  exact ⟨fun h' ↦ birth_subsingleton h' h, fun h' ↦ h' ▸ h⟩

/-- After the first byte no pair sits at a state where the rename is in force. -/
theorem not_renames_of_mem_cloud {u : List α} {q : σ} {ω : Option ℕ} (hu : u ≠ [])
    (h : (q, ω) ∈ A.cloud u) :
    ¬ A.Renames q := by
  rintro ⟨rfl, hnre⟩
  apply hnre
  cases ω with
  | none =>
    obtain ⟨p, hp, hrun, -⟩ := mem_cloud_none.1 h
    exact reEntrant_of_liveRun hp hrun hu
  | some o =>
    obtain ⟨ho, hrun, -⟩ := mem_cloud_some.1 h
    have hne : u.drop o ≠ [] := by
      intro hnil
      have := congrArg List.length hnil
      simp at this
      omega
    exact reEntrant_of_liveRun (hrun.live_of_ne_nil hne) hrun hne

/-- A pair of a cloud follows every live run from its state, once the first byte is read. -/
theorem mem_cloud_append {u z : List α} {q q' : σ} {ω : Option ℕ} (hu : u ≠ [])
    (h : (q, ω) ∈ A.cloud u) (hrun : A.LiveRun q z q') :
    (q', ω) ∈ A.cloud (u ++ z) := by
  cases ω with
  | none =>
    obtain ⟨p, hp, hr, hre⟩ := mem_cloud_none.1 h
    exact mem_cloud_none.2 ⟨p, hp, hr.append hrun, fun _ hpi ↦ hre hu hpi⟩
  | some o =>
    obtain ⟨ho, hr, hg⟩ := mem_cloud_some.1 h
    refine mem_cloud_some.2 ⟨by simp; omega, ?_, ?_⟩
    · rw [List.drop_append_of_le_length (Nat.le_of_lt ho)]
      exact hr.append hrun
    · rwa [List.take_append_of_le_length (Nat.le_of_lt ho)]

/-- The empty cloud stays empty over every word. -/
theorem cloudAux_empty (j : ℕ) (z : List α) : A.cloudAux ∅ j z = ∅ := by
  induction z generalizing j with
  | nil => rfl
  | cons b z ih => rw [cloudAux, cloudStep_empty, ih]

/-- The empty cloud is absorbing, so a non-empty cloud has non-empty clouds at every prefix. -/
theorem cloud_nonempty_of_append {u z : List α} (h : (A.cloud (u ++ z)).Nonempty) :
    (A.cloud u).Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  rw [cloud, cloudAux_append] at h
  change (A.cloudAux (A.cloud u) (0 + u.length) z).Nonempty at h
  rw [hne, cloudAux_empty] at h
  exact Set.not_nonempty_empty h

/-- In an aligned cloud with the origin `o` at `q`, the support is `q` together with the states of
the pairs with an origin other than `o`. -/
theorem occ_eq_insert_rest {C : Set (σ × Option ℕ)} {j o : ℕ} {q : σ} (hC : Aligned C j)
    (hq : (q, some o) ∈ C) :
    occ C = insert q (rest C o) := by
  ext p
  constructor
  · rintro ⟨ω, hp⟩
    by_cases hω : ω = some o
    · subst hω
      exact Or.inl (hC.single hp hq)
    · exact Or.inr ⟨ω, hω, hp⟩
  · rintro (rfl | ⟨ω, -, hp⟩)
    · exact ⟨_, hq⟩
    · exact ⟨ω, hp⟩

/-- Stepping at a fresh offset: the pairs with an origin other than the fresh one occupy the live
image of the support. -/
theorem rest_cloudStep_fresh {C : Set (σ × Option ℕ)} {j : ℕ} (hC : Aligned C j) (b : α) :
    rest (A.cloudStep C b j) j = A.liveImage (occ C) b := by
  ext q'
  constructor
  · rintro ⟨ω, hω, h⟩
    cases ω with
    | none =>
      obtain ⟨hl, q, hq, hs⟩ := mem_cloudStep_none.1 h
      exact ⟨hl, q, ⟨none, hq⟩, hs⟩
    | some o =>
      rcases mem_cloudStep_some.1 h with ⟨hl, q, hq, hs⟩ | ⟨ho, -⟩
      · exact ⟨hl, q, ⟨_, hq⟩, hs⟩
      · exact absurd (congrArg some ho) hω
  · rintro ⟨hl, q, ⟨ω, hq⟩, hs⟩
    cases ω with
    | none => exact ⟨none, (Option.some_ne_none j).symm, mem_cloudStep_none.2 ⟨hl, q, hq, hs⟩⟩
    | some o =>
      refine ⟨some o, fun h ↦ ?_, mem_cloudStep_some.2 (Or.inl ⟨hl, q, hq, hs⟩)⟩
      have := hC.fresh hq
      have := Option.some.inj h
      omega

/-- Stepping a cloud in which no rename is in force: the pairs with an origin other than `o` occupy
the live image of their old states, together with the seed, which the gate reads from the whole
support. -/
theorem rest_cloudStep_old {C : Set (σ × Option ℕ)} {j o : ℕ} {q : σ} (hC : Aligned C j)
    (hnr : ∀ p ∈ occ C, ¬ A.Renames p) (hq : (q, some o) ∈ C) (b : α) :
    rest (A.cloudStep C b j) o = A.plainImage (rest C o) b ∪ A.seed (insert q (rest C o)) b := by
  ext q'
  constructor
  · rintro ⟨ω, hω, h⟩
    cases ω with
    | none =>
      obtain ⟨hl, p, hp, hs, -⟩ := mem_cloudStep_none.1 h
      exact Or.inl ⟨hl, p, ⟨none, hω, hp⟩, hs⟩
    | some o' =>
      rcases mem_cloudStep_some.1 h with ⟨hl, p, hp, hs, -⟩ | ⟨-, hl, hs, hren | hacc⟩
      · exact Or.inl ⟨hl, p, ⟨some o', hω, hp⟩, hs⟩
      · exact absurd ⟨rfl, hren.2⟩ (hnr _ hren.1)
      · exact Or.inr ⟨hl, hs, by rwa [← occ_eq_insert_rest hC hq]⟩
  · rintro (⟨hl, p, ⟨ω, hω, hp⟩, hs⟩ | ⟨hl, hs, hacc⟩)
    · cases ω with
      | none => exact ⟨none, hω, mem_cloudStep_none.2 ⟨hl, p, hp, hs, hnr p ⟨_, hp⟩⟩⟩
      | some o' => exact ⟨some o', hω, mem_cloudStep_some.2 (Or.inl ⟨hl, p, hp, hs, hnr p ⟨_, hp⟩⟩)⟩
    · refine ⟨some j, fun h ↦ ?_, mem_cloudStep_some.2 (Or.inr ⟨rfl, hl, hs, Or.inr ?_⟩)⟩
      · have := hC.fresh hq
        have := Option.some.inj h
        omega
      · rwa [occ_eq_insert_rest hC hq]

/-- The chosen pair moves with its state, and the other origins are tracked by the `V` step. -/
theorem cloud_follow {u : List α} {o : ℕ} {q q' : σ} {b : α} (hq : (q, some o) ∈ A.cloud u)
    (hs : A.step q b = some q') (hl : A.Live q') :
    (q', some o) ∈ A.cloud (u ++ [b]) ∧
      rest (A.cloud (u ++ [b])) o =
        A.plainImage (rest (A.cloud u) o) b ∪ A.seed (insert q (rest (A.cloud u) o)) b := by
  have hu : u ≠ [] := by
    rintro rfl
    exact absurd (origin_lt_of_mem_cloud hq) (Nat.not_lt_zero _)
  have hnr : ∀ p ∈ occ (A.cloud u), ¬ A.Renames p := fun p ⟨_, hp⟩ ↦ not_renames_of_mem_cloud hu hp
  rw [cloud_snoc]
  exact ⟨mem_cloudStep_some.2 (Or.inl ⟨hl, q, hq, hs, hnr q ⟨_, hq⟩⟩),
    rest_cloudStep_old (aligned_cloud u) hnr hq b⟩

/-- A birth puts the fresh origin `|u|` at its birth place, and the other origins occupy the live
image of the support. -/
theorem cloud_birth {u : List α} {r : σ} {b : α} (hb : r ∈ A.birth (occ (A.cloud u)) b) :
    (r, some u.length) ∈ A.cloud (u ++ [b]) ∧
      rest (A.cloud (u ++ [b])) u.length = A.liveImage (occ (A.cloud u)) b := by
  rw [cloud_snoc]
  exact ⟨mem_cloudStep_some.2 (Or.inr ⟨rfl, hb⟩), rest_cloudStep_fresh (aligned_cloud u) b⟩

/-! ### Runs -/

/-- Runs compose: a run from `s` over `x` ending in `m`, followed by a run from `m` over `y` ending
in `t`, is a run from `s` over `x ++ y` ending in `t` that enters the states of both. -/
theorem ChosenRun.append {s m t : ChosenState σ} {x y : List α} {ts₁ ts₂ : List (ChosenState σ)}
    (h₁ : A.ChosenRun s x ts₁ m) (h₂ : A.ChosenRun m y ts₂ t) :
    A.ChosenRun s (x ++ y) (ts₁ ++ ts₂) t := by
  induction x generalizing s ts₁ with
  | nil =>
    obtain ⟨rfl, rfl⟩ := h₁
    exact h₂
  | cons a x ih =>
    obtain ⟨s', ts', hstep, rfl, hrun⟩ := h₁
    exact ⟨s', ts' ++ ts₂, hstep, rfl, ih hrun⟩

/-- A run from `s` over `x ++ y` ending in `t` splits into a run over `x` ending in some state `m`
and a run from `m` over `y` ending in `t`. -/
theorem ChosenRun.split {s t : ChosenState σ} {x y : List α} {ts : List (ChosenState σ)}
    (h : A.ChosenRun s (x ++ y) ts t) :
    ∃ m ts₁ ts₂, A.ChosenRun s x ts₁ m ∧ A.ChosenRun m y ts₂ t := by
  induction x generalizing s ts with
  | nil => exact ⟨s, [], ts, ⟨rfl, rfl⟩, h⟩
  | cons a x ih =>
    obtain ⟨s', ts', hstep, rfl, hrun⟩ := h
    obtain ⟨m, ts₁, ts₂, h₁, h₂⟩ := ih hrun
    exact ⟨m, s' :: ts₁, ts₂, ⟨s', ts₁, hstep, rfl, h₁⟩, h₂⟩

/-- The invariant of a `V` state. A run from `V(S, q)`, where the cloud after `u` has the chosen
origin `o` at `q` and the other origins on `S`, stays on the track of `o`: it ends in the state of
`o` beside the support of the other origins. -/
theorem ChosenRun.of_V {o : ℕ} {u z : List α} {q : σ} {ts : List (ChosenState σ)}
    {t : ChosenState σ} (hq : (q, some o) ∈ A.cloud u) (hqn : q ∉ rest (A.cloud u) o)
    (h : A.ChosenRun (V (rest (A.cloud u) o) q) z ts t) :
    ts = A.chosenTrack o u z ∧ ∃ q', t = V (rest (A.cloud (u ++ z)) o) q' ∧
      (q', some o) ∈ A.cloud (u ++ z) ∧
      q' ∉ rest (A.cloud (u ++ z)) o := by
  induction z generalizing u q ts with
  | nil =>
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, q, by rw [List.append_nil], by rwa [List.append_nil], by rwa [List.append_nil]⟩
  | cons b z ih =>
    obtain ⟨s', ts', hstep, rfl, hrun⟩ := h
    cases s' with
    | U S' => exact False.elim hstep
    | V S' q' =>
      obtain ⟨hs, hl, hnT, rfl⟩ := hstep
      obtain ⟨hq', hT⟩ := cloud_follow hq hs hl
      rw [← hT] at hrun hnT
      obtain ⟨hts, q'', ht, hm, hn⟩ := ih hq' hnT hrun
      have e : u ++ b :: z = u ++ [b] ++ z := by simp
      rw [e]
      refine ⟨?_, q'', ht, hm, hn⟩
      change _ :: ts' = A.chosenState o (u ++ [b]) :: A.chosenTrack o (u ++ [b]) z
      rw [chosenState_of_mem hq', hts, hT]

/-- The invariant of a `U` state. A run from `U(S)`, where `S` is the support of the cloud after
`u`, either chooses nothing and ends in the support of the cloud, or leaves `U` at some depth `o`
and then stays on the track of the origin `o`. -/
theorem ChosenRun.of_U {u z : List α} {ts : List (ChosenState σ)} {t : ChosenState σ}
    (h : A.ChosenRun (U (occ (A.cloud u))) z ts t) :
    (ts = A.chosenTrack (u.length + z.length) u z ∧ t = U (occ (A.cloud (u ++ z)))) ∨
      ∃ o q', u.length ≤ o ∧ o < u.length + z.length ∧ ts = A.chosenTrack o u z ∧
        t = V (rest (A.cloud (u ++ z)) o) q' ∧ (q', some o) ∈ A.cloud (u ++ z) ∧
        q' ∉ rest (A.cloud (u ++ z)) o := by
  induction z generalizing u ts with
  | nil =>
    obtain ⟨rfl, rfl⟩ := h
    exact Or.inl ⟨rfl, by rw [List.append_nil]⟩
  | cons b z ih =>
    obtain ⟨s', ts', hstep, rfl, hrun⟩ := h
    have hocc : occ (A.cloud (u ++ [b])) =
      A.liveImage (occ (A.cloud u)) b ∪ A.birth (occ (A.cloud u)) b := by
      rw [cloud_snoc, occ_cloudStep]
    have e : u ++ b :: z = u ++ [b] ++ z := by simp
    have hlen : (u ++ [b]).length + z.length = u.length + (b :: z).length := by
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    cases s' with
    | U S' =>
      have hS' : S' = occ (A.cloud (u ++ [b])) := by
        rcases hstep with ⟨hb, -, rfl⟩ | ⟨r, hr, rfl⟩
        · rw [hocc, hb, Set.union_empty]
        · rw [hocc, birth_eq_singleton hr]
      subst hS'
      rcases ih hrun with ⟨hts, ht⟩ | ⟨o, q', ho₁, ho₂, hts, ht, hm, hn⟩
      · left
        rw [e, ← hlen]
        refine ⟨?_, ht⟩
        change _ :: ts' = A.chosenState _ (u ++ [b]) :: A.chosenTrack _ (u ++ [b]) z
        rw [chosenState_of_le (Nat.le_add_right _ _), hts]
      · right
        rw [e]
        refine ⟨o, q', ?_, by omega, ?_, ht, hm, hn⟩
        · rw [List.length_append, List.length_singleton] at ho₁
          omega
        · change _ :: ts' = A.chosenState o (u ++ [b]) :: A.chosenTrack o (u ++ [b]) z
          rw [chosenState_of_le ho₁, hts]
    | V S' q' =>
      obtain ⟨hb, hn, rfl⟩ := hstep
      obtain ⟨hq', hrest⟩ := cloud_birth hb
      rw [← hrest] at hrun hn
      obtain ⟨hts, q'', ht, hm, hn'⟩ := ChosenRun.of_V hq' hn hrun
      right
      rw [e]
      refine ⟨u.length, q'', Nat.le_refl _, by simp, ?_, ht, hm, hn'⟩
      change _ :: ts' = A.chosenState u.length (u ++ [b]) :: A.chosenTrack u.length (u ++ [b]) z
      rw [chosenState_of_mem hq', hts, hrest]

/-- An accepting run certifies its window at the depth where it left `U`, and it is the track of
that origin. -/
theorem ChosenRun.sound {W : List α} {ts : List (ChosenState σ)} {q : σ}
    (h : A.ChosenRun A.chosenInit W ts (V ∅ q)) :
    ∃ o, A.ModelCertifies W o ∧ ts = A.chosenTrack o [] W := by
  rw [chosenInit, ← occ_cloud_nil] at h
  rcases h.of_U with ⟨-, ht⟩ | ⟨o, q', -, ho, hts, ht, hm, -⟩
  · cases ht
  · rw [List.nil_append] at ht hm
    rw [List.length_nil, Nat.zero_add] at ho
    have hrest : rest (A.cloud W) o = ∅ := by
      injection ht with hS
      exact hS.symm
    refine ⟨o, ⟨⟨_, hm⟩, ho, ?_⟩, hts⟩
    rintro ⟨r, ω⟩ hp
    by_contra hne
    have hr : r ∈ rest (A.cloud W) o := ⟨ω, hne, hp⟩
    rw [hrest] at hr
    exact hr

/-- From the birth of the certified origin on, the run that follows it exists and accepts. -/
theorem exists_chosenRun_V {o : ℕ} {u z : List α} {q : σ} (hq : (q, some o) ∈ A.cloud u)
    (hc : A.ModelCertifies (u ++ z) o) :
    ∃ ts q', A.ChosenRun (V (rest (A.cloud u) o) q) z ts (V ∅ q') := by
  induction z generalizing u q with
  | nil =>
    rw [List.append_nil] at hc
    have hrest : rest (A.cloud u) o = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 ?_
      rintro r ⟨ω, hω, hp⟩
      exact hω (hc.2.2 _ hp)
    exact ⟨[], q, rfl, by rw [hrest]⟩
  | cons b z ih =>
    have hc' : A.ModelCertifies (u ++ [b] ++ z) o := by simpa using hc
    obtain ⟨⟨⟨qe, ω⟩, he⟩, -, hall⟩ := hc'
    have hω : ω = some o := hall _ he
    subst hω
    have ho : o < u.length := origin_lt_of_mem_cloud hq
    obtain ⟨-, hrun, -⟩ := mem_cloud_some.1 he
    rw [List.append_assoc, List.drop_append_of_le_length (Nat.le_of_lt ho)] at hrun
    obtain ⟨q₁, h₁, q', hs, hl, hz⟩ := liveRun_append_iff.1 hrun
    have hqq : q₁ = q := Option.some.inj (h₁.run.symm.trans (mem_cloud_some.1 hq).2.1.run)
    subst hqq
    obtain ⟨hq', hT⟩ := cloud_follow hq hs hl
    have hnT : q' ∉ rest (A.cloud (u ++ [b])) o := by
      rintro ⟨ω, hω, hmem⟩
      exact hω (hall _ (mem_cloud_append (by simp) hmem hz))
    obtain ⟨ts, q'', hr⟩ := ih hq' (by simpa using hc)
    refine ⟨_ :: ts, q'', _, ts, ?_, rfl, hr⟩
    exact ⟨hs, hl, by rw [← hT]; exact hnT, hT⟩

/-- Before the birth of the certified origin the run declines every birth, chooses the origin at its
birth, and accepts. -/
theorem exists_chosenRun_U {o : ℕ} {u z : List α} (hu : u.length ≤ o)
    (hc : A.ModelCertifies (u ++ z) o) :
    ∃ ts q', A.ChosenRun (U (occ (A.cloud u))) z ts (V ∅ q') := by
  induction z generalizing u with
  | nil =>
    have := hc.2.1
    rw [List.append_nil] at this
    omega
  | cons b z ih =>
    have hc' : A.ModelCertifies (u ++ [b] ++ z) o := by simpa using hc
    have hocc : occ (A.cloud (u ++ [b])) =
      A.liveImage (occ (A.cloud u)) b ∪ A.birth (occ (A.cloud u)) b := by
      rw [cloud_snoc, occ_cloudStep]
    rcases Nat.lt_or_ge u.length o with hlt | hge
    · obtain ⟨ts, q', hr⟩ := ih (u := u ++ [b]) (by simp; omega) hc'
      refine ⟨_ :: ts, q', _, ts, ?_, rfl, hr⟩
      change (_ ∧ _ ∧ _) ∨ ∃ r ∈ _, _ = _
      rw [hocc]
      by_cases hb : A.birth (occ (A.cloud u)) b = ∅
      · have hne : (A.cloud (u ++ [b])).Nonempty := cloud_nonempty_of_append hc'.1
        rw [nonempty_iff_occ, hocc, hb, Set.union_empty] at hne
        exact Or.inl ⟨hb, hne, by rw [hb, Set.union_empty]⟩
      · obtain ⟨r, hr⟩ := Set.nonempty_iff_ne_empty.2 hb
        exact Or.inr ⟨r, hr, by rw [birth_eq_singleton hr]⟩
    · have ho : o = u.length := Nat.le_antisymm hge hu
      subst ho
      obtain ⟨⟨⟨qe, ω⟩, he⟩, -, hall⟩ := hc'
      have hω : ω = some u.length := hall _ he
      subst hω
      obtain ⟨-, hrun, hg⟩ := mem_cloud_some.1 he
      rw [List.append_assoc, List.drop_left] at hrun
      rw [List.append_assoc, List.take_left] at hg
      obtain ⟨r, hs, hl, hz⟩ := hrun
      have hb : r ∈ A.birth (occ (A.cloud u)) b := ⟨hl, hs, Or.inr (gate_iff.1 hg)⟩
      obtain ⟨hq', hrest⟩ := cloud_birth hb
      have hn : r ∉ rest (A.cloud (u ++ [b])) u.length := by
        rintro ⟨ω, hω, hmem⟩
        exact hω (hall _ (mem_cloud_append (by simp) hmem hz))
      obtain ⟨ts, q', hr⟩ := exists_chosenRun_V hq' (by simpa using hc)
      refine ⟨_ :: ts, q', _, ts, ?_, rfl, hr⟩
      exact ⟨hb, by rw [← hrest]; exact hn, hrest⟩

/-! ### Theorem 4 and Corollary 1 -/

/-- Theorem 4, first claim: the automaton accepts exactly the windows the model certifies. -/
theorem chosenAccepts_iff (W : List α) : A.ChosenAccepts W ↔ ∃ o, A.ModelCertifies W o := by
  constructor
  · rintro ⟨ts, q, h⟩
    obtain ⟨o, ho, -⟩ := h.sound
    exact ⟨o, ho⟩
  · rintro ⟨o, ho⟩
    have h := exists_chosenRun_U (u := []) (Nat.zero_le o) (by simpa using ho)
    rwa [occ_cloud_nil] at h

/-- A window is certified at one origin only. -/
theorem modelCertifies_unique {W : List α} {o o' : ℕ} (h : A.ModelCertifies W o)
    (h' : A.ModelCertifies W o') :
    o = o' := by
  obtain ⟨p, hp⟩ := h.1
  exact Option.some.inj ((h.2.2 p hp).symm.trans (h'.2.2 p hp))

/-- Every accepting run over a window certified at `o` is the track of `o`. -/
theorem ChosenRun.eq_chosenTrack {W : List α} {o : ℕ} {ts : List (ChosenState σ)} {q : σ}
    (hc : A.ModelCertifies W o) (h : A.ChosenRun A.chosenInit W ts (V ∅ q)) :
    ts = A.chosenTrack o [] W := by
  obtain ⟨o', ho', hts⟩ := h.sound
  rw [modelCertifies_unique hc ho']
  exact hts

/-- Theorem 4, unambiguity: a certified window has exactly one accepting run. -/
theorem existsUnique_chosenRun {W : List α} {o : ℕ} (hc : A.ModelCertifies W o) :
    ∃! ts, ∃ q, A.ChosenRun A.chosenInit W ts (V ∅ q) := by
  obtain ⟨ts, q, h⟩ := (chosenAccepts_iff W).2 ⟨o, hc⟩
  exact ⟨ts, ⟨q, h⟩, fun ts' ⟨_, h'⟩ ↦ (h'.eq_chosenTrack hc).trans (h.eq_chosenTrack hc).symm⟩

/-- Theorem 4, unambiguity: the accepting run chooses the window's origin at that origin's birth.
Its state after the byte at offset `i` is a `U` state exactly when `i` lies before the origin, so it
leaves `U` on the byte at the origin. -/
theorem ChosenRun.leaves_U_at_origin {W : List α} {o : ℕ} {ts : List (ChosenState σ)} {q : σ}
    (hc : A.ModelCertifies W o) (h : A.ChosenRun A.chosenInit W ts (V ∅ q)) {i : ℕ}
    (hi : i < W.length) :
    ts[i]? = some (A.chosenState o (W.take (i + 1))) ∧ ((∃ S, ts[i]? = some (U S)) ↔ i < o) := by
  have hts : ts[i]? = some (A.chosenState o (W.take (i + 1))) := by
    rw [h.eq_chosenTrack hc, getElem?_chosenTrack, ite_eq_left hi, List.nil_append]
  refine ⟨hts, ?_⟩
  rw [hts]
  have hlen : (W.take (i + 1)).length = i + 1 := by
    rw [List.length_take]
    omega
  constructor
  · rintro ⟨S, hS⟩
    have := chosenState_eq_U_iff.1 ⟨S, Option.some.inj hS⟩
    omega
  · intro hio
    exact ⟨_, congrArg some (chosenState_of_le (by omega))⟩

/-- Theorem 4: a state has at most two successors per byte. -/
theorem chosenStep_two (s : ChosenState σ) (b : α) :
    ∃ t₁ t₂, ∀ t, A.ChosenStep s b t → t = t₁ ∨ t = t₂ := by
  cases s with
  | U S =>
    by_cases hb : ∃ r, r ∈ A.birth S b
    · obtain ⟨r, hr⟩ := hb
      refine ⟨U (A.liveImage S b ∪ {r}), V (A.liveImage S b) r, fun t ht ↦ ?_⟩
      cases t with
      | U S' =>
        rcases ht with ⟨he, -⟩ | ⟨r', hr', rfl⟩
        · rw [he] at hr
          exact absurd hr (Set.notMem_empty r)
        · rw [birth_subsingleton hr' hr]
          exact Or.inl rfl
      | V S' q' =>
        obtain ⟨hq', -, rfl⟩ := ht
        rw [birth_subsingleton hq' hr]
        exact Or.inr rfl
    · refine ⟨U (A.liveImage S b), U (A.liveImage S b), fun t ht ↦ ?_⟩
      cases t with
      | U S' =>
        rcases ht with ⟨-, -, rfl⟩ | ⟨r', hr', -⟩
        · exact Or.inl rfl
        · exact absurd ⟨r', hr'⟩ hb
      | V S' q' => exact absurd ⟨q', ht.1⟩ hb
  | V S q =>
    cases hs : A.step q b with
    | none =>
      refine ⟨U ∅, U ∅, fun t ht ↦ ?_⟩
      cases t with
      | U S' => exact False.elim ht
      | V S' q' =>
        have := ht.1
        rw [hs] at this
        cases this
    | some q' =>
      refine ⟨V (A.plainImage S b ∪ A.seed (insert q S) b) q',
        V (A.plainImage S b ∪ A.seed (insert q S) b) q',
        fun t ht ↦ ?_⟩
      cases t with
      | U S' => exact False.elim ht
      | V S' q'' =>
        obtain ⟨hs', -, -, rfl⟩ := ht
        rw [hs] at hs'
        cases hs'
        exact Or.inl rfl

/-- Every state a run from `U(Q⁺)` reaches is a state of the automaton as the paper counts them. -/
theorem ChosenRun.mem_chosenStates {W : List α} {ts : List (ChosenState σ)} {t : ChosenState σ}
    (h : A.ChosenRun A.chosenInit W ts t) : t ∈ A.chosenStates := by
  rw [chosenInit, ← occ_cloud_nil] at h
  rcases h.of_U with ⟨-, rfl⟩ | ⟨o, q', -, -, -, rfl, hm, hn⟩
  · exact Or.inl ⟨_, occ_cloud_subset _, rfl⟩
  · refine Or.inr ⟨_, q', live_of_mem_cloud hm, ?_, rfl⟩
    rintro r ⟨ω, hω, hr⟩
    refine ⟨live_of_mem_cloud hr, ?_⟩
    rintro rfl
    exact hn ⟨ω, hω, hr⟩

/-- Theorem 4, the count: with `n` live states the automaton has at most
`K = 2 ^ n + n * 2 ^ (n - 1)` states, `2 ^ n` of the form `U(S)` and `n * 2 ^ (n - 1)` of the form
`V(S, q)`. -/
theorem ncard_chosenStates_le [Finite σ] :
    A.chosenStates.ncard ≤
      2 ^ {q | A.Live q}.ncard + {q | A.Live q}.ncard * 2 ^ ({q | A.Live q}.ncard - 1) := by
  classical
  let L : Set σ := {q | A.Live q}
  let g : (Σ q : L, ↥(𝒫 (L \ {q.1}))) → ChosenState σ := fun x ↦ V x.2.1 x.1.1
  have hsub : A.chosenStates ⊆ U '' 𝒫 L ∪ Set.range g := by
    rintro t (⟨S, hS, rfl⟩ | ⟨S, q, hq, hS, rfl⟩)
    · exact Or.inl ⟨S, hS, rfl⟩
    · exact Or.inr ⟨⟨⟨q, hq⟩, ⟨S, hS⟩⟩, rfl⟩
  have hU : (U '' 𝒫 L : Set (ChosenState σ)).ncard ≤ 2 ^ L.ncard :=
    (Set.ncard_image_le (Set.toFinite _)).trans (Set.ncard_powerset L).le
  have hV : (Set.range g).ncard ≤ L.ncard * 2 ^ (L.ncard - 1) := by
    let _ : Fintype L := Fintype.ofFinite L
    refine (ncard_range_le_card g).trans (le_of_eq ?_)
    rw [Nat.card_sigma]
    have hterm : ∀ q : L, Nat.card ↥(𝒫 (L \ {q.1})) = 2 ^ (L.ncard - 1) := fun q ↦ by
      rw [Nat.card_coe_set_eq, Set.ncard_powerset, Set.ncard_sdiff_singleton_of_mem q.2]
    rw [Finset.sum_const_nat fun q _ ↦ hterm q, Finset.card_univ, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq]
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
    ((Set.ncard_union_le _ _).trans (Nat.add_le_add hU hV))

/-- Theorem 4, the count, on the states reachable from the initial state. -/
theorem ncard_chosenReachable_le [Finite σ] :
    {t | ∃ W ts, A.ChosenRun A.chosenInit W ts t}.ncard ≤
      2 ^ {q | A.Live q}.ncard + {q | A.Live q}.ncard * 2 ^ ({q | A.Live q}.ncard - 1) :=
  (Set.ncard_le_ncard (show {t | ∃ W ts, A.ChosenRun A.chosenInit W ts t} ⊆ A.chosenStates from
    fun _ ⟨_, _, h⟩ ↦ h.mem_chosenStates) (Set.toFinite _)).trans ncard_chosenStates_le

/-- A shortest accepting path repeats no state: an accepted window at least as long as the number of
states has a shorter accepted window. -/
theorem exists_shorter_chosenAccepts [Finite σ] {W : List α} (h : A.ChosenAccepts W)
    (hW : A.chosenStates.ncard ≤ W.length) : ∃ W', A.ChosenAccepts W' ∧ W'.length < W.length := by
  obtain ⟨ts, q, hrun⟩ := h
  have hsplit : ∀ i : ℕ, ∃ m, (∃ ts₁, A.ChosenRun A.chosenInit (W.take i) ts₁ m) ∧
      ∃ ts₂, A.ChosenRun m (W.drop i) ts₂ (V ∅ q) := by
    intro i
    have h' := hrun
    rw [← List.take_append_drop i W] at h'
    obtain ⟨m, ts₁, ts₂, h₁, h₂⟩ := h'.split
    exact ⟨m, ⟨ts₁, h₁⟩, ts₂, h₂⟩
  choose f hf₁ hf₂ using hsplit
  have hcard : A.chosenStates.ncard < (↑(Finset.range (W.length + 1)) : Set ℕ).ncard := by
    rw [Set.ncard_coe_finset, Finset.card_range]
    omega
  obtain ⟨i, hi, i', hi', hne, heq⟩ := Set.exists_ne_map_eq_of_ncard_lt_of_maps_to hcard
    (f := f) (fun i _ ↦ (hf₁ i).choose_spec.mem_chosenStates)
  have key : ∀ i i' : ℕ, i < i' → i' ≤ W.length → f i = f i' →
      ∃ W', A.ChosenAccepts W' ∧ W'.length < W.length := by
    intro i i' hlt hle heq
    obtain ⟨ts₁, h₁⟩ := hf₁ i
    obtain ⟨ts₂, h₂⟩ := hf₂ i'
    rw [← heq] at h₂
    refine ⟨W.take i ++ W.drop i', ⟨_, q, h₁.append h₂⟩, ?_⟩
    rw [List.length_append, List.length_take, List.length_drop]
    omega
  rw [Finset.mem_coe, Finset.mem_range] at hi hi'
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact key i i' hlt (by omega) heq
  · exact key i' i hgt (by omega) heq.symm

/-- Corollary 1, the bound: if a certified window exists, one of length at most `K - 1` exists,
where `K = 2 ^ n + n * 2 ^ (n - 1)` and `n` is the number of live states. -/
theorem exists_short_modelCertifies [Finite σ] (h : ∃ W o, A.ModelCertifies W o) :
    ∃ W o, A.ModelCertifies W o ∧
      W.length ≤
        2 ^ {q | A.Live q}.ncard + {q | A.Live q}.ncard * 2 ^ ({q | A.Live q}.ncard - 1) - 1 := by
  have hmin : ∀ N : ℕ, ∀ W : List α, W.length = N → A.ChosenAccepts W →
      ∃ W', A.ChosenAccepts W' ∧ W'.length < A.chosenStates.ncard := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro W hN hW
      rcases Nat.lt_or_ge W.length A.chosenStates.ncard with hlt | hge
      · exact ⟨W, hW, hlt⟩
      · obtain ⟨W', hW', hlen⟩ := exists_shorter_chosenAccepts hW hge
        exact ih W'.length (hN ▸ hlen) W' rfl hW'
  obtain ⟨W, o, hc⟩ := h
  obtain ⟨W', hW', hlen⟩ := hmin W.length W rfl ((chosenAccepts_iff W).2 ⟨o, hc⟩)
  obtain ⟨o', ho'⟩ := (chosenAccepts_iff W').1 hW'
  have := ncard_chosenStates_le (A := A)
  exact ⟨W', o', ho', by omega⟩

end Automaton

end SplitPoints
