module

public import SplitWindows.Counts
public import SplitWindows.GapReduction

/-!
# Corollary 7, long refutations

The families of Corollary 7 (Long refutations). Over the cycle sources of Section 6.4 the token
automaton of the second reduction has `(m² + 3m + 8) / 2` states, all but one of them live when
`m ≥ 2`, and a shortest completely tokenizable input at which gap `m` of the window is a boundary
has `lcm(1, …, m) + m + 2` bytes. For sources that share one transition table and one accepting
state, the token automaton can hold the table once: that automaton has `|Q| + m + 4` states, accepts
the same words, hence has the same scans, and every state of it is live when the table is strongly
connected with more than one state. The existence of tables whose shortest words are exponentially
long is a cited result and is not part of this file.
-/

@[expose] public section

namespace SplitWindows

namespace GapReduction

open SplitPoints SplitPoints.Automaton Reduction

/-! ### The cycle sources -/

/-- Over the cycle sources the token automaton has `Σ_{i=1}^m i + m + 4` states, which is
`(m² + 3m + 8) / 2`. -/
theorem card_st_cycle (m : ℕ) : 2 * Nat.card (St (cycle m)) = m ^ 2 + 3 * m + 8 := by
  have hQ : ∀ i : Fin m, Nat.card ((cycle m).Q i) = i + 1 := fun i ↦ by
    change Nat.card (Fin (i + 1)) = i + 1
    simp
  have : ∀ i, Finite ((cycle m).Q i) := fun i ↦ inferInstanceAs (Finite (Fin (i + 1)))
  rw [card_st]
  simp only [hQ]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ i + 1) m]
  have := Finset.sum_range_id_mul_two (m + 1)
  rw [Finset.sum_range_succ', Nat.add_sub_cancel] at this
  simp only [Nat.add_zero] at this
  nlinarith [this]

/-- A cycle source of at least two states rejects some word from each of its states. -/
theorem cycle_rejects (m : ℕ) (i : Fin m) (hi : 1 ≤ (i : ℕ)) (q : (cycle m).Q i) :
    ∃ w, (cycle m).srun i q w ∉ (cycle m).F i := by
  have hq : Fin.val (n := i + 1) q < i + 1 := Fin.isLt (n := i + 1) q
  refine ⟨List.replicate (i + 1 - Fin.val (n := i + 1) q) false, fun h ↦ ?_⟩
  have h' : Fin.val (n := i + 1) ((cycle m).srun i q _) = i := h
  have e := cycle_srun m i q (List.replicate (i + 1 - Fin.val (n := i + 1) q) false)
  rw [List.length_replicate, Nat.add_sub_cancel' (Nat.le_of_lt hq), Nat.mod_self] at e
  have := h'.symm.trans e
  omega

/-- The first cycle source, a single state, accepts every word. -/
theorem cycle_zero_acc (m : ℕ) (i : Fin m) (hi : (i : ℕ) = 0) (q : (cycle m).Q i) (w : List Bool) :
    (cycle m).srun i q w ∈ (cycle m).F i := by
  have e := cycle_srun m i q w
  have h0 : (Fin.val (n := i + 1) q + w.length) % ((i : ℕ) + 1) = 0 := by
    simp only [hi, zero_add]
    exact Nat.mod_one _
  exact (e.trans h0).trans hi.symm

/-- Over the cycle sources with `m ≥ 2`, every state of the token automaton is live but the copy of
the single state of the first cycle. -/
theorem live_cycle_iff {m : ℕ} (hm : 2 ≤ m) (h0 : 0 < m) (q : St (cycle m)) :
    (aut (cycle m)).Live q ↔ ∀ c : (cycle m).Q ⟨0, h0⟩, q ≠ St.C ⟨0, h0⟩ c := by
  cases q with
  | root => simp [live_root]
  | U => simp [live_U]
  | D => simp [live_D]
  | V j =>
    have hj := j.isLt
    have hlive : (aut (cycle m)).Live (.V j) := by
      refine live_V _ j (Or.inr ⟨⟨m - 1, by omega⟩, by simp only; omega, [], fun h ↦ ?_⟩)
      have h1 := (cycle_acc m _ []).1 h
      have h2 := Nat.le_of_dvd (by simp) h1
      simp only [List.length_nil] at h2
      omega
    simp [hlive]
  | C i q =>
    rw [live_C_iff]
    constructor
    · rintro ⟨-, w, hw⟩ c hc
      have hi : (i : ℕ) = 0 := by
        have := congrArg (fun p : St (cycle m) ↦ match p with | .C i _ => (i : ℕ) | _ => 0) hc
        simpa using this
      exact hw (cycle_zero_acc m i hi q w)
    · intro h
      have hi : 1 ≤ (i : ℕ) := by
        by_contra hi0
        have hi' : i = ⟨0, h0⟩ := Fin.ext (by simp only; omega)
        subst hi'
        exact h q rfl
      exact ⟨cycle_trim m i q, cycle_rejects m i hi q⟩

/-- Over the cycle sources the live states are finitely many. -/
theorem finite_live_cycle (m : ℕ) : {q | (aut (cycle m)).Live q}.Finite :=
  have : ∀ i, Finite ((cycle m).Q i) := fun i ↦ inferInstanceAs (Finite (Fin (i + 1)))
  Set.toFinite _

/-- Over the cycle sources with `m ≥ 2` the live states number one fewer than the states:
`(m² + 3m + 6) / 2`. -/
theorem ncard_live_cycle {m : ℕ} (hm : 2 ≤ m) :
    2 * {q | (aut (cycle m)).Live q}.ncard = m ^ 2 + 3 * m + 6 := by
  have h0 : 0 < m := by omega
  have : ∀ i, Finite ((cycle m).Q i) := fun i ↦ inferInstanceAs (Finite (Fin (i + 1)))
  have hset : {q | (aut (cycle m)).Live q} =
    {St.C ⟨0, h0⟩ (⟨0, Nat.succ_pos _⟩ : Fin (0 + 1))}ᶜ := by
    ext q
    rw [Set.mem_ofPred_eq, live_cycle_iff hm h0, Set.mem_compl_iff, Set.mem_singleton_iff]
    constructor
    · intro h
      exact h _
    · intro h c hc
      apply h
      rw [hc]
      congr 1
      exact Subsingleton.elim (α := Fin 1) _ _
  have h1 := Set.ncard_add_ncard_compl
    ({St.C ⟨0, h0⟩ (⟨0, Nat.succ_pos _⟩ : Fin (0 + 1))} : Set (St (cycle m)))
  rw [Set.ncard_singleton, ← hset] at h1
  have h2 := card_st_cycle m
  omega

/-- Corollary 7 over the cycle sources: a shortest completely tokenizable input with an occurrence
of the window at which gap `m` is a boundary has `lcm(1, …, m) + m + 2` bytes. -/
theorem cycle_least_refutation (m : ℕ) :
    IsLeast {n | ∃ u v : List Sym, (aut (cycle m)).Complete (u ++ window m ++ v) ∧
      (aut (cycle m)).Boundary (u ++ window m ++ v) (u.length + m) ∧
        (u ++ window m ++ v).length = n}
      (Nat.lcmUpto m + m + 2) := by
  have hpos := Nat.lcmUpto_pos m
  have h : Nat.lcmUpto m + m + 2 = Nat.lcmUpto m - 1 + m + 3 := by omega
  rw [h]
  exact least_refutation (cycle m) (cycle_least m)

/-! ### The automaton that holds a shared table once -/

/-- The states of the token automaton that holds the table once: the root, the level states, `U`,
`D`, and the states of `Q`. -/
inductive SSt (Q : Type) (m : ℕ) where
  /-- The root `q₀`. -/
  | root
  /-- The level state reached on `x^(j+1)`. -/
  | V (j : Fin (m + 1))
  /-- The state `U` of the bottom tokens. -/
  | U
  /-- The end state `D`. -/
  | D
  /-- The state `q` of the shared table. -/
  | N (q : Q)

variable {Q : Type} {m : ℕ} (δ : Q → Bool → Q) (s : Fin m → Q) (r : Q)

/-- The target of `#` from a level state: `U` from the first, and the start state `s i` from
`V (i + 1)`. -/
def safterHash : Fin (m + 1) → SSt Q m
  | ⟨0, _⟩ => .U
  | ⟨i + 1, h⟩ => .N (s ⟨i, Nat.lt_of_succ_lt_succ h⟩)

open Classical in
/-- The transitions of the automaton that holds the table once: a state `q` of the table follows `δ`
on the two letters and has a transition on `$`, to `D`, exactly when `q ≠ r`. -/
noncomputable def sstep : SSt Q m → Sym → Option (SSt Q m)
  | .root, .x => some (.V ⟨0, Nat.succ_pos m⟩)
  | .root, .b _ => none
  | .root, .hash => none
  | .root, .dollar => none
  | .V j, .x => if h : (j : ℕ) < m then some (.V ⟨j + 1, Nat.succ_lt_succ h⟩) else none
  | .V j, .hash => some (safterHash s j)
  | .V _, .b _ => none
  | .V _, .dollar => none
  | .U, .b _ => some .U
  | .U, .dollar => some .D
  | .U, .x => none
  | .U, .hash => none
  | .D, .b _ => none
  | .D, .x => none
  | .D, .hash => none
  | .D, .dollar => none
  | .N q, .b c => some (.N (δ q c))
  | .N q, .dollar => if q = r then none else some .D
  | .N _, .x => none
  | .N _, .hash => none

/-- The token automaton that holds the table once. -/
noncomputable def saut : Automaton Sym (SSt Q m) Unit where
  step := sstep δ s r
  init := .root
  accept
    | .V j => if (j : ℕ) = 0 then some () else none
    | .D => some ()
    | .root => none
    | .U => none
    | .N _ => none

/-- The map that merges the `m` copies of the table. -/
def merge : St (shared δ s r) → SSt Q m
  | .root => .root
  | .V j => .V j
  | .U => .U
  | .D => .D
  | .C _ q => .N q

open Classical in
/-- Merging the copies of the table commutes with the transitions: the automaton that holds the
table once steps from the merge of `p` on `c` to the merge of the state the automaton of the
reduction steps to, and nowhere when that is undefined. -/
theorem merge_step (p : St (shared δ s r)) (c : Sym) :
    (saut δ s r).step (merge δ s r p) c = ((aut (shared δ s r)).step p c).map (merge δ s r) := by
  cases p with
  | root => cases c <;> rfl
  | U => cases c <;> rfl
  | D => cases c <;> rfl
  | V j =>
    cases c with
    | b c => rfl
    | dollar => rfl
    | x => by_cases h : (j : ℕ) < m <;> simp [saut, sstep, aut, step, merge, h]
    | hash =>
      obtain ⟨j, hj⟩ := j
      cases j <;> rfl
  | C i q =>
    cases c with
    | b c => rfl
    | x => rfl
    | hash => rfl
    | dollar =>
      have e1 : (saut δ s r).step (merge δ s r (.C i q)) Sym.dollar = if q =
        r then none else some .D := rfl
      have e2 : (aut (shared δ s r)).step (.C i q) Sym.dollar = if q =
        r then none else some .D := rfl
      rw [e1, e2]
      by_cases h : q = r
      · rw [ite_eq_left h, ite_eq_left h]
        rfl
      · rw [ite_eq_right h, ite_eq_right h]
        rfl

/-- The merge of a state accepts as the state does in the automaton of the reduction. -/
theorem merge_accept (p : St (shared δ s r)) :
    (saut δ s r).accept (merge δ s r p) = (aut (shared δ s r)).accept p := by
  cases p <;> rfl

/-- The automaton that holds the table once accepts the words the automaton of the reduction accepts
over the sources `(Q, δ, s i, {r})`. -/
theorem word_shared (f : List Sym) : (aut (shared δ s r)).Word f ↔ (saut δ s r).Word f :=
  word_hom (merge δ s r) (merge_step δ s r) rfl (merge_accept δ s r) f

/-- The reduction for the automaton that holds the table once: gap `m` is a boundary at some
occurrence of the window in a completely tokenizable input exactly when some word sends every `s i`
to `r`. -/
theorem exists_boundary_iff_shared :
    (∃ u v : List Sym, (saut δ s r).Complete (u ++ window m ++ v) ∧
      (saut δ s r).Boundary (u ++ window m ++ v) (u.length + m)) ↔
        ∃ w : List Bool, ∀ i, w.foldl δ (s i) = r := by
  have h := exists_boundary_iff (shared δ s r)
  simp only [complete_congr (word_shared δ s r), boundary_congr (word_shared δ s r)] at h
  exact h

/-- Gap `m` of the window is crossed over the automaton that holds the table once exactly when no
word sends every `s i` to `r`. -/
theorem crossed_iff_shared :
    (saut δ s r).Crossed (window m) m ↔ ¬ ∃ w : List Bool, ∀ i, w.foldl δ (s i) = r := by
  rw [← crossed_congr (word_shared δ s r)]
  exact crossed_iff (shared δ s r)

/-- The window occurs in a completely tokenizable input over the automaton that holds the table
once. -/
theorem occurs_window_shared : (saut δ s r).Occurs (window m) :=
  (occurs_congr (word_shared δ s r) _).1 (occurs_window _)

/-- Corollary 7's first claim for the automaton that holds the table once: if `ℓ` is the length of a
shortest word that sends every `s i` to `r`, a shortest completely tokenizable input with an
occurrence of the window at which gap `m` is a boundary has length `ℓ + m + 3`. -/
theorem least_refutation_shared {ℓ : ℕ}
    (hℓ : IsLeast {n | ∃ w : List Bool, (∀ i, w.foldl δ (s i) = r) ∧ w.length = n} ℓ) :
    IsLeast {n | ∃ u v : List Sym, (saut δ s r).Complete (u ++ window m ++ v) ∧
      (saut δ s r).Boundary (u ++ window m ++ v) (u.length + m) ∧ (u ++ window m ++ v).length = n}
      (ℓ + m + 3) := by
  have h := least_refutation (shared δ s r) hℓ
  simp only [complete_congr (word_shared δ s r), boundary_congr (word_shared δ s r)] at h
  exact h

/-- The states of the automaton that holds the table once, sorted by kind. -/
def sstEquiv (Q : Type) (m : ℕ) : SSt Q m ≃ (Fin 3 ⊕ Fin (m + 1)) ⊕ Q where
  toFun
    | .root => .inl (.inl 0)
    | .U => .inl (.inl 1)
    | .D => .inl (.inl 2)
    | .V j => .inl (.inr j)
    | .N q => .inr q
  invFun
    | .inl (.inl 0) => .root
    | .inl (.inl 1) => .U
    | .inl (.inl 2) => .D
    | .inl (.inr j) => .V j
    | .inr q => .N q
  left_inv := by rintro (_ | j | _ | _ | q) <;> rfl
  right_inv := by
    rintro ((j | j) | q)
    · fin_cases j <;> rfl
    · rfl
    · rfl

/-- The automaton that holds the table once has a finite state type over a finite table. -/
instance [Finite Q] : Finite (SSt Q m) := Finite.of_equiv _ (sstEquiv Q m).symm

/-- The automaton that holds the table once has `|Q| + m + 4` states. -/
theorem card_sSt [Finite Q] : Nat.card (SSt Q m) = Nat.card Q + m + 4 := by
  rw [Nat.card_congr (sstEquiv Q m), Nat.card_sum, Nat.card_sum]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
  omega

/-- Every state of the automaton that holds the table once is live when the table is strongly
connected with more than one state and there is at least one source. -/
theorem live_all_shared (hsc : ∀ p q : Q, ∃ w : List Bool, w.foldl δ p = q) (hne : ∃ p q : Q, p ≠ q)
    (hm : 1 ≤ m) (q : SSt Q m) : (saut δ s r).Live q := by
  have hom : ∀ p, (aut (shared δ s r)).Live p → (saut δ s r).Live (merge δ s r p) := fun p hp ↦
    Live.hom (merge δ s r) (merge_step δ s r) rfl (merge_accept δ s r) hp
  obtain ⟨q', hq'⟩ : ∃ q' : Q, q' ≠ r := by
    obtain ⟨p, q, hpq⟩ := hne
    by_cases hp : p = r
    · exact ⟨q, fun hq ↦ hpq (hp.trans hq.symm)⟩
    · exact ⟨p, hp⟩
  have hrej : ∀ p : Q, ∃ w : List Bool, w.foldl δ p ≠ r := fun p ↦ by
    obtain ⟨w, hw⟩ := hsc p q'
    exact ⟨w, by rw [hw]; exact hq'⟩
  cases q with
  | root => exact hom .root (live_root _)
  | U => exact hom .U (live_U _)
  | D => exact hom .D (live_D _)
  | V j =>
    have hj := j.isLt
    obtain ⟨w, hw⟩ := hrej (s ⟨m - 1, by omega⟩)
    exact hom (.V j) (live_V _ j (Or.inr ⟨⟨m - 1, by omega⟩, by simp only; omega, w, hw⟩))
  | N q =>
    obtain ⟨w, hw⟩ := hsc (s ⟨0, by omega⟩) q
    obtain ⟨w', hw'⟩ := hrej q
    exact hom (.C ⟨0, by omega⟩ q) ((live_C_iff _).2 ⟨⟨w, hw⟩, w', hw'⟩)

end GapReduction

end SplitWindows
