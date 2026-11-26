module

public import SplitWindows.Counts

/-!
# The density remark after Table 2

The density remark after Table 2 in Section 6.4: the sizes `n_m = (m² + 5m + 12) / 2` of the cycle
family satisfy `n_(m+1) - n_m = m + 3 ≤ n_m`, so for every `n ≥ 9` the member with the largest
`n_m ≤ n` has `n < 2 n_m`.
-/

@[expose] public section

namespace SplitWindows

namespace Reduction

/-- Consecutive members of the cycle family differ by `m + 3` states: `n_(m+1) = n_m + m + 3`. -/
theorem card_st_cycle_succ (m : ℕ) :
    Nat.card (St (cycle (m + 1))) = Nat.card (St (cycle m)) + m + 3 := by
  have h := card_st_cycle m
  have h' := card_st_cycle (m + 1)
  nlinarith [h, h']

/-- The difference is at most the smaller member: `m + 3 ≤ n_m`. -/
theorem add_three_le_card_st_cycle (m : ℕ) : m + 3 ≤ Nat.card (St (cycle m)) := by
  have h := card_st_cycle m
  nlinarith [h]

/-- The sizes of the family increase with `m`. -/
theorem card_st_cycle_strictMono : StrictMono fun m ↦ Nat.card (St (cycle m)) :=
  strictMono_nat_of_lt_succ fun m ↦ by
    rw [card_st_cycle_succ]
    omega

/-- The smallest member, `m = 1`, has nine states. -/
theorem card_st_cycle_one : Nat.card (St (cycle 1)) = 9 := by
  have h := card_st_cycle 1
  omega

/-- The density remark: for every `n ≥ 9` some member `m ≥ 1` of the family has `n_m ≤ n < n_(m+1)`,
and that member has `n < 2 n_m`. -/
theorem exists_cycle_dense {n : ℕ} (hn : 9 ≤ n) :
    ∃ m, 1 ≤ m ∧ Nat.card (St (cycle m)) ≤ n ∧ n < Nat.card (St (cycle (m + 1))) ∧
      n < 2 * Nat.card (St (cycle m)) := by
  have key : ∃ m, 1 ≤ m ∧ Nat.card (St (cycle m)) ≤ n ∧ n < Nat.card (St (cycle (m + 1))) := by
    induction n, hn using Nat.le_induction with
    | base =>
      refine ⟨1, Nat.le_refl 1, Nat.le_of_eq card_st_cycle_one, ?_⟩
      rw [card_st_cycle_succ, card_st_cycle_one]
      omega
    | succ n _ ih =>
      obtain ⟨m, hm, hle, hlt⟩ := ih
      by_cases h : n + 1 < Nat.card (St (cycle (m + 1)))
      · exact ⟨m, hm, by omega, h⟩
      · refine ⟨m + 1, by omega, by omega, ?_⟩
        rw [card_st_cycle_succ]
        omega
  obtain ⟨m, hm, hle, hlt⟩ := key
  refine ⟨m, hm, hle, hlt, ?_⟩
  have := add_three_le_card_st_cycle m
  rw [card_st_cycle_succ] at hlt
  omega

/-- The member found is the one with the largest `n_m ≤ n`. -/
theorem le_of_card_st_cycle_le {n m m' : ℕ} (hlt : n < Nat.card (St (cycle (m + 1))))
    (h : Nat.card (St (cycle m')) ≤ n) : m' ≤ m := by
  by_contra hgt
  have := card_st_cycle_strictMono.monotone (show m + 1 ≤ m' by omega)
  omega

end Reduction

end SplitWindows
