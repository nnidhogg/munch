module

public import Mathlib.Data.List.Induction
public import Mathlib.Data.Set.Basic
public import SplitPoints

/-!
# The scanner, token by token

The scanner layer of the split-points paper, read token by token: the token that covers an offset,
the words of the token language, and the tokens of a completely tokenizable input as a factorization
of it.
-/

@[expose] public section

namespace SplitPoints

namespace Automaton

universe u v w

variable {α : Type u} {σ : Type v} {τ : Type w} (A : Automaton α σ τ)

/-- A word of the token language `X`: nonempty and accepted from `q₀`. -/
def Word (f : List α) : Prop := f ≠ [] ∧ ∃ q, A.run A.init f = some q ∧ A.Accepting q

/-- The token of the scan of `x` that contains offset `p` begins at `s`: token number `k` begins at
`s`, at or before `p`, and ends after `p`. -/
def Covers (x : List α) (s p : ℕ) : Prop := ∃ k, A.offs x k = s ∧ s ≤ p ∧ p < A.offs x (k + 1)

variable {A}

/-- The offset after `k + 1` tokens is the offset after `k` tokens plus the length of token `k`, or
plus `0` when there is none. -/
theorem offs_succ_eq (x : List α) (k : ℕ) :
    A.offs x (k + 1) = A.offs x k + lens ((A.tok x)[k]?.toList) := by
  simp only [offs, List.take_add_one, lens_append]

/-- The offset after `k` tokens is at most the offset after `k + 1`. -/
theorem offs_le_succ (x : List α) (k : ℕ) : A.offs x k ≤ A.offs x (k + 1) := by
  rw [offs_succ_eq]
  exact Nat.le_add_right _ _

/-- The offset after `k` tokens is monotone in `k`. -/
theorem offs_mono (x : List α) {k k' : ℕ} (h : k ≤ k') : A.offs x k ≤ A.offs x k' := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (offs_le_succ x _)

/-- At a boundary the scan emits the longest match of the rest of the input. -/
theorem offs_succ_of_longestMatch {x : List α} {k n : ℕ} {t : τ}
    (h : A.LongestMatch (x.drop (A.offs x k)) n t) : A.offs x (k + 1) = A.offs x k + n := by
  have hd := tok_drop (A := A) x k
  rw [tok_of_longestMatch h] at hd
  have hk : (A.tok x)[k]? = some (t, n) := by
    have := congrArg List.head? hd
    simpa [List.head?_drop] using this
  rw [offs_succ_eq, hk]
  simp [lens]

/-- A token that is emitted is the longest match where it begins. -/
theorem exists_longestMatch_of_offs_lt {x : List α} {k : ℕ} (h : A.offs x k < A.offs x (k + 1)) :
    ∃ n t, A.LongestMatch (x.drop (A.offs x k)) n t ∧ A.offs x (k + 1) = A.offs x k + n := by
  rcases A.tok_cases (x.drop (A.offs x k)) with ⟨hnil, -⟩ | ⟨n, t, hl, -⟩
  · have hd := tok_drop (A := A) x k
    rw [hnil] at hd
    have hk : (A.tok x)[k]? = none := by
      have := congrArg List.head? hd
      simpa [List.head?_drop] using this
    rw [offs_succ_eq, hk] at h
    simp [lens] at h
  · exact ⟨n, t, hl, offs_succ_of_longestMatch hl⟩

/-- The start of the token that contains an offset is a boundary. -/
theorem Covers.boundary {x : List α} {s p : ℕ} (h : A.Covers x s p) : A.Boundary x s := by
  obtain ⟨k, hk, -⟩ := h
  exact ⟨k, hk⟩

/-- The token that contains an offset begins at or before it. -/
theorem Covers.le {x : List α} {s p : ℕ} (h : A.Covers x s p) : s ≤ p := by
  obtain ⟨k, -, hk, -⟩ := h
  exact hk

/-- An offset contained in a token lies below the scanner's final committed offset. -/
theorem Covers.lt_con {x : List α} {s p : ℕ} (h : A.Covers x s p) : p < A.con x := by
  obtain ⟨k, -, -, hk⟩ := h
  exact Nat.lt_of_lt_of_le hk (offs_le_con x _)

/-- The covering token is unique. -/
theorem Covers.unique {x : List α} {s s' p : ℕ} (h : A.Covers x s p) (h' : A.Covers x s' p) :
    s = s' := by
  obtain ⟨k, rfl, hk1, hk2⟩ := h
  obtain ⟨k', rfl, hk1', hk2'⟩ := h'
  rcases Nat.lt_trichotomy k k' with hlt | rfl | hlt
  · have := offs_mono (A := A) x (show _ + 1 ≤ _ from hlt)
    omega
  · rfl
  · have := offs_mono (A := A) x (show _ + 1 ≤ _ from hlt)
    omega

/-- No token begins strictly inside the covering token, up to the covered offset. -/
theorem Covers.not_boundary {x : List α} {s p i : ℕ} (h : A.Covers x s p) (hsi : s < i)
    (hip : i ≤ p) :
    ¬ A.Boundary x i := by
  rintro ⟨k', rfl⟩
  obtain ⟨k, rfl, -, hk2⟩ := h
  rcases Nat.lt_or_ge k k' with hlt | hge
  · have := offs_mono (A := A) x (show _ + 1 ≤ _ from hlt)
    omega
  · have := offs_mono (A := A) x hge
    omega

/-- Every offset below the committed offset is covered by a token. -/
theorem exists_covers {x : List α} {p : ℕ} (hp : p < A.con x) : ∃ s, A.Covers x s p := by
  have key : ∀ k, p < A.offs x (k + 1) → ∃ s, A.Covers x s p := by
    intro k
    induction k with
    | zero => exact fun h ↦ ⟨0, 0, offs_zero x, Nat.zero_le _, h⟩
    | succ k ih =>
      intro h
      by_cases hk : p < A.offs x (k + 1)
      · exact ih hk
      · exact ⟨_, k + 1, rfl, Nat.le_of_not_lt hk, h⟩
  exact key (A.tok x).length
    (Nat.lt_of_lt_of_le hp (by rw [← offs_length x]; exact offs_le_succ x _))

/-- A match at a boundary lies inside the token the scan emits there. -/
theorem Covers.of_match {x : List α} {s p n : ℕ} {t : τ} (hs : A.Boundary x s)
    (hm : A.Match (x.drop s) n t) (hsp : s ≤ p) (hpn : p < s + n) :
    A.Covers x s p := by
  obtain ⟨k, rfl⟩ := hs
  rcases A.tok_cases (x.drop (A.offs x k)) with ⟨-, hno⟩ | ⟨n', t', hl, -⟩
  · exact absurd hm (hno n t)
  · have := hl.2 n t hm
    exact ⟨k, rfl, hsp, by rw [offs_succ_of_longestMatch hl]; omega⟩

/-- The covering token, read through the boundaries alone: `s` is the last boundary at or before
`p`. -/
theorem covers_iff {x : List α} {s p : ℕ} :
    A.Covers x s p ↔
      A.Boundary x s ∧ s ≤ p ∧ p < A.con x ∧ ∀ i, s < i → i ≤ p → ¬ A.Boundary x i := by
  constructor
  · intro h
    exact ⟨h.boundary, h.le, h.lt_con, fun i ↦ h.not_boundary⟩
  · rintro ⟨hs, hsp, hp, hno⟩
    obtain ⟨s', hs'⟩ := exists_covers hp
    rcases Nat.lt_trichotomy s s' with hlt | rfl | hlt
    · exact absurd hs'.boundary (hno s' hlt hs'.le)
    · exact hs'
    · exact absurd hs (hs'.not_boundary hlt hsp)

/-- The input from an offset of an occurrence on: the rest of the window, then what follows it. -/
theorem drop_occurrence (u W v : List α) {c : ℕ} (hc : c ≤ W.length) :
    (u ++ W ++ v).drop (u.length + c) = W.drop c ++ v := by
  rw [List.append_assoc, ← List.drop_drop, List.drop_left, List.drop_append_of_le_length hc]

/-- The tokens of a completely tokenizable input are a factorization of it into words of `X`, and
the token boundaries are the factor boundaries. -/
theorem Complete.exists_factorization {x : List α} (hx : A.Complete x) :
    ∃ fs : List (List α), (∀ f ∈ fs, A.Word f) ∧ fs.flatten = x ∧
      ∀ k, A.offs x k = (fs.take k).flatten.length := by
  induction hn : x.length using Nat.strongRecOn generalizing x with
  | ind m ih =>
    rcases A.tok_cases x with ⟨hnil, -⟩ | ⟨n, t, hl, -⟩
    · have h0 : x = [] := by
        have : A.con x = 0 := con_of_tok_nil hnil
        rw [Complete, this] at hx
        exact List.length_eq_zero_iff.1 hx.symm
      subst h0
      exact ⟨[], by simp, rfl, fun k ↦ by simp [offs_of_tok_nil hnil]⟩
    · obtain ⟨hpos, hle, qa, hrun, hacc⟩ := hl.1
      have hx' : A.Complete (x.drop n) := by
        have := con_of_longestMatch hl
        rw [Complete] at hx ⊢
        rw [List.length_drop]
        omega
      obtain ⟨fs, hfs, hflat, hoffs⟩ :=
        ih (x.drop n).length (by rw [List.length_drop]; omega) hx' rfl
      refine ⟨x.take n :: fs, ?_, ?_, ?_⟩
      · intro f hf
        rcases List.mem_cons.1 hf with rfl | hf
        · refine ⟨?_, qa, hrun, _, hacc⟩
          intro h
          have h2 : (x.take n).length = n := by rw [List.length_take]; omega
          rw [h, List.length_nil] at h2
          omega
        · exact hfs f hf
      · rw [List.flatten_cons, hflat, List.take_append_drop]
      · intro k
        cases k with
        | zero => simp
        | succ k =>
          rw [offs_succ hl, hoffs k]
          simp [List.length_take]
          omega

end Automaton

end SplitPoints
