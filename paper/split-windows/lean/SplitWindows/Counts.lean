module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Intervals
public import SplitWindows.Reduction

/-!
# The state counts of Sections 6.3 and 6.4

The state counts of Sections 6.3 and 6.4: the token automaton of the reduction has
`Σ |Q_i| + 2m + 6` states, the cycle family has `n_m = (m² + 5m + 12) / 2` of them, all live, its
shortest model-certified windows are the windows `r^(m+1) t w #` for the common words `w` of
`L_m - 1` letters, and the rows of Table 2 are the values of the formulas at `m = 1, …, 9`.
-/

@[expose] public section

namespace SplitWindows

namespace Reduction

open SplitPoints SplitPoints.Automaton

variable {m : ℕ} (S : Sources m)

/-- The states of the token automaton, sorted by kind: the root, `E`, `G` and `Y`, the timers and
the headers, and the source copies. -/
def stEquiv : St S ≃ (Fin 4 ⊕ (Fin (m + 1) ⊕ Fin (m + 1))) ⊕ (Σ i, S.Q i) where
  toFun
    | .root => .inl (.inl 0)
    | .E => .inl (.inl 1)
    | .G => .inl (.inl 2)
    | .Y => .inl (.inl 3)
    | .T j => .inl (.inr (.inl j))
    | .H j => .inl (.inr (.inr j))
    | .C i q => .inr ⟨i, q⟩
  invFun
    | .inl (.inl 0) => .root
    | .inl (.inl 1) => .E
    | .inl (.inl 2) => .G
    | .inl (.inl 3) => .Y
    | .inl (.inr (.inl j)) => .T j
    | .inl (.inr (.inr j)) => .H j
    | .inr ⟨i, q⟩ => .C i q
  left_inv := by rintro (_ | _ | _ | _ | j | j | ⟨i, q⟩) <;> rfl
  right_inv := by
    rintro ((j | j | j) | ⟨i, q⟩)
    · fin_cases j <;> rfl
    · rfl
    · rfl
    · rfl

/-- The states of the token automaton form a finite type when every source automaton has finitely
many states. -/
instance [∀ i, Finite (S.Q i)] : Finite (St S) := Finite.of_equiv _ (stEquiv S).symm

/-- The construction has `Σ |Q_i| + 2m + 6` states. -/
theorem card_st [∀ i, Finite (S.Q i)] : Nat.card (St S) = ∑ i, Nat.card (S.Q i) + 2 * m + 6 := by
  rw [Nat.card_congr (stEquiv S), Nat.card_sum, Nat.card_sum, Nat.card_sum, Nat.card_sigma]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
  omega

/-- Every state of a cycle source is reachable from its start. -/
theorem cycle_trim (m : ℕ) : (cycle m).Trim := by
  intro i (q : Fin (i + 1))
  refine ⟨List.replicate q false, ?_⟩
  have h := cycle_srun m i ⟨0, Nat.succ_pos _⟩ (List.replicate q false)
  rw [List.length_replicate, Nat.zero_add, Nat.mod_eq_of_lt q.isLt] at h
  exact Fin.ext h

/-- The cycle family has `n_m = Σ_{i=1}^m i + 2m + 6` states, which is `(m² + 5m + 12) / 2`. -/
theorem card_st_cycle (m : ℕ) : 2 * Nat.card (St (cycle m)) = m ^ 2 + 5 * m + 12 := by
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

/-- Every state of the cycle family's automaton is live, so its live states number `n_m`. -/
theorem ncard_live_cycle (m : ℕ) : 2 * {q | (aut (cycle m)).Live q}.ncard = m ^ 2 + 5 * m + 12 := by
  have : {q | (aut (cycle m)).Live q} = Set.univ :=
    Set.eq_univ_of_forall (live_all _ (cycle_trim m))
  rw [this, Set.ncard_univ, card_st_cycle]

/-- The live states of the cycle family's automaton are finitely many. -/
theorem finite_live_cycle (m : ℕ) : {q | (aut (cycle m)).Live q}.Finite :=
  have : ∀ i, Finite ((cycle m).Q i) := fun i ↦ inferInstanceAs (Finite (Fin (i + 1)))
  Set.toFinite _

/-- The window `r^(m+1) t a^(L_m - 1) #` of the cycle family, with `a` the first source letter: it
is model-certified at its last byte and it has the least length `L_m + m + 2`. -/
theorem cycle_window (m : ℕ) :
    (aut (cycle m)).ModelCertifies (block (m + 1) (List.replicate (Nat.lcmUpto m - 1) false))
        ((block (m + 1) (List.replicate (Nat.lcmUpto m - 1) false)).length - 1) ∧
      (block (m + 1)
        (List.replicate (Nat.lcmUpto m - 1) false)).length = Nat.lcmUpto m + m + 2 := by
  have hpos := Nat.lcmUpto_pos m
  refine ⟨common_word_to_window _ ((cycle_common m _).2 ?_), ?_⟩
  · rw [List.length_replicate, Nat.sub_add_cancel hpos]
  · rw [length_block, List.length_replicate]
    omega

/-- Every model-certified window of the least length `L_m + m + 2` of the cycle family is
`r^(m+1) t w #` for a word `w` of `L_m - 1` letters that every source accepts, and its origin is its
last byte. -/
theorem cycle_shortest_window (m : ℕ) {W : List Sym} {o : ℕ}
    (h : (aut (cycle m)).ModelCertifies W o) (hlen : W.length = Nat.lcmUpto m + m + 2) :
    ∃ w : List Bool, (cycle m).Common w ∧ w.length + 1 = Nat.lcmUpto m ∧ W = block (m + 1) w ∧
      o = W.length - 1 := by
  obtain ⟨P, L, w, hpre, -, hL, hw⟩ := window_to_common_word _ ⟨o, h⟩
  have hdvd := Nat.le_of_dvd (Nat.succ_pos _) ((cycle_common m w).1 hw)
  have hle := hpre.length_le
  rw [List.length_append, length_block] at hle
  have hP : P = [] := List.length_eq_zero_iff.1 (by omega)
  subst hP
  obtain rfl : L = m + 1 := by omega
  have hW : W = block (m + 1) w :=
    (hpre.eq_of_length (by rw [List.nil_append, length_block]; omega)).symm
  refine ⟨w, hw, by omega, hW, ?_⟩
  have hc := common_word_to_window (cycle m) hw
  rw [← hW] at hc
  obtain ⟨p, hp⟩ := h.1
  exact Option.some.inj ((h.2.2 p hp).symm.trans (hc.2.2 p hp))

/-- The rows of Table 2: `m`, the states `n_m`, `L_m = lcm(1, …, m)` and the shortest window
`L_m + m + 2`. -/
def table2 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(1, 9, 1, 4), (2, 13, 2, 6), (3, 18, 6, 11), (4, 24, 12, 18), (5, 31, 60, 67), (6, 39, 60, 68),
    (7, 48, 420, 429), (8, 58, 840, 850), (9, 69, 2520, 2531)]

/-- Every row of Table 2 is the value of the formulas at its `m`. -/
theorem table2_rows :
    ∀ row ∈ table2, 2 * row.2.1 = row.1 ^ 2 + 5 * row.1 + 12 ∧ row.2.2.1 = Nat.lcmUpto row.1 ∧
      row.2.2.2 = Nat.lcmUpto row.1 + row.1 + 2 := by
  decide

end Reduction

end SplitWindows
