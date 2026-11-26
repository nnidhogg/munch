module

public import SplitPoints.Scanner

/-!
# Committed offset, boundaries and complete tokenization

Committed offset, token boundaries and complete tokenization (Section 3), and the two structural
facts the certificate rests on: every offset below the committed offset lies in an emitted token,
and the scan of a prefix agrees with the scan of the whole input up to any boundary the prefix
contains (Lemma 2).
-/

@[expose] public section

namespace SplitPoints

universe u v w

variable {α : Type u} {σ : Type v} {τ : Type w}

/-- The sum of the lengths in a token sequence. -/
def lens (ts : List (τ × ℕ)) : ℕ := (ts.map Prod.snd).sum

/-- The empty token sequence has total length `0`. -/
@[simp] theorem lens_nil : lens ([] : List (τ × ℕ)) = 0 := rfl

/-- The total length of `p :: ts` is the length `p.2` plus the total length of `ts`. -/
@[simp] theorem lens_cons (p : τ × ℕ) (ts : List (τ × ℕ)) : lens (p :: ts) = p.2 + lens ts := by
  simp [lens]

/-- The total length of a concatenation is the sum of the total lengths. -/
@[simp] theorem lens_append (ts ts' : List (τ × ℕ)) : lens (ts ++ ts') = lens ts + lens ts' := by
  simp [lens]

/-- The first `k` tokens of a sequence have total length at most that of the whole sequence. -/
theorem lens_take_le (ts : List (τ × ℕ)) (k : ℕ) : lens (ts.take k) ≤ lens ts := by
  conv => rhs; rw [← List.take_append_drop k ts, lens_append]
  exact Nat.le_add_right _ _

/-- Dropping the first `n` symbols of a prefix of `w` leaves a prefix of `w` with its first `n`
symbols dropped. -/
theorem prefix_drop {v w : List α} (hv : v <+: w) (n : ℕ) : v.drop n <+: w.drop n := by
  obtain ⟨s, rfl⟩ := hv
  rcases Nat.le_total n v.length with hn | hn
  · exact ⟨s, by rw [List.drop_append_of_le_length hn]⟩
  · rw [List.drop_eq_nil_of_le hn]
    exact List.nil_prefix

namespace Automaton

variable (A : Automaton α σ τ)

/-- `con(w)`: the scanner's final committed offset, the sum of the emitted lengths. -/
def con (w : List α) : ℕ := lens (A.tok w)

/-- The cumulative sum of the first `k` emitted lengths. -/
def offs (w : List α) (k : ℕ) : ℕ := lens ((A.tok w).take k)

/-- A token boundary of `w`: `0` or a cumulative sum of the emitted lengths. -/
def Boundary (w : List α) (i : ℕ) : Prop := ∃ k, A.offs w k = i

/-- `w` is completely tokenizable. -/
def Complete (w : List α) : Prop := A.con w = w.length

/-- Complete tokenizability of a word is decidable. -/
instance (w : List α) : Decidable (A.Complete w) := inferInstanceAs (Decidable (A.con w = w.length))

variable {A}

/-- The cumulative sum of no emitted lengths is `0`. -/
@[simp] theorem offs_zero (w : List α) : A.offs w 0 = 0 := by simp [offs]

/-- Every cumulative sum of emitted lengths is at most `con(w)`. -/
theorem offs_le_con (w : List α) (k : ℕ) : A.offs w k ≤ A.con w := lens_take_le _ _

/-- The cumulative sum of all emitted lengths is `con(w)`. -/
theorem offs_length (w : List α) : A.offs w (A.tok w).length = A.con w := by
  simp [offs, con]

/-- When the scanner emits no token on `w`, `con(w) = 0`. -/
theorem con_of_tok_nil {w : List α} (h : A.tok w = []) : A.con w = 0 := by
  simp [con, h]

/-- When the scanner emits no token on `w`, every cumulative sum of emitted lengths is `0`. -/
theorem offs_of_tok_nil {w : List α} (h : A.tok w = []) (k : ℕ) : A.offs w k = 0 := by
  simp [offs, h]

/-- When the longest match at the start of `w` has length `n`, `con(w)` is `n` plus the committed
offset of `w` with its first `n` symbols dropped. -/
theorem con_of_longestMatch {w : List α} {n : ℕ} {t : τ} (h : A.LongestMatch w n t) :
    A.con w = n + A.con (w.drop n) := by
  simp [con, tok_of_longestMatch h]

/-- When the longest match at the start of `w` has length `n`, the sum of the first `k + 1` emitted
lengths on `w` is `n` plus the sum of the first `k` on `w` with its first `n` symbols dropped. -/
theorem offs_succ {w : List α} {n : ℕ} {t : τ} (h : A.LongestMatch w n t) (k : ℕ) :
    A.offs w (k + 1) = n + A.offs (w.drop n) k := by
  simp [offs, tok_of_longestMatch h]

/-- The scanner emits no token on `w` exactly when no prefix of `w` is a match. -/
theorem tok_eq_nil_iff {w : List α} : A.tok w = [] ↔ ∀ n t, ¬ A.Match w n t := by
  constructor
  · intro h
    rcases A.tok_cases w with ⟨_, hno⟩ | ⟨n, t, _, htok⟩
    · exact hno
    · rw [h] at htok
      cases htok
  · exact tok_of_no_match

/-- The committed offset never passes the end of the input. -/
theorem con_le_length (w : List α) : A.con w ≤ w.length := by
  induction w using tok_induction (A := A) with
  | halt w _ htok => simp [con_of_tok_nil htok]
  | emit w n t hl _ ih =>
    have := hl.1.le_length
    rw [con_of_longestMatch hl]
    rw [List.length_drop] at ih
    omega

/-- Tokens are positive-length. -/
theorem tok_pos (w : List α) : ∀ p ∈ A.tok w, 0 < p.2 := by
  induction w using tok_induction (A := A) with
  | halt w _ htok => simp [htok]
  | emit w n t hl htok ih =>
    intro p hp
    rw [htok] at hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact hl.1.pos
    · exact ih p hp

/-- The scan restarts in the initial state at every boundary: the tokens after the first `k` are the
tokens of the rest of the input. -/
theorem tok_drop (w : List α) (k : ℕ) : (A.tok w).drop k = A.tok (w.drop (A.offs w k)) := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    rcases A.tok_cases w with ⟨htok, _⟩ | ⟨n, t, hl, htok⟩
    · rw [offs_of_tok_nil htok, List.drop_zero, htok, List.drop_nil]
    · rw [offs_succ hl, htok, List.drop_succ_cons, ih, List.drop_drop]

/-- Offset `0` is a token boundary of every word. -/
theorem boundary_zero (w : List α) : A.Boundary w 0 := ⟨0, offs_zero w⟩

/-- `con(w)` is always a boundary. -/
theorem boundary_con (w : List α) : A.Boundary w (A.con w) := ⟨_, offs_length w⟩

/-- `|w|` is a boundary exactly when `w` is completely tokenizable. -/
theorem boundary_length_iff (w : List α) : A.Boundary w w.length ↔ A.Complete w := by
  constructor
  · rintro ⟨k, hk⟩
    have := offs_le_con (A := A) w k
    have := con_le_length (A := A) w
    exact Nat.le_antisymm ‹_› (by omega)
  · intro h
    exact h ▸ boundary_con w

/-- Every token boundary of `w` is at most `con(w)`. -/
theorem Boundary.le_con {w : List α} {i : ℕ} (h : A.Boundary w i) : i ≤ A.con w := by
  obtain ⟨k, rfl⟩ := h
  exact offs_le_con w k

/-- When the longest match at the start of `w` has length `n`, a token boundary `s` of `w` with its
first `n` symbols dropped gives the token boundary `n + s` of `w`. -/
theorem Boundary.shift {w : List α} {n s : ℕ} {t : τ} (hl : A.LongestMatch w n t)
    (h : A.Boundary (w.drop n) s) : A.Boundary w (n + s) := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k + 1, by rw [offs_succ hl, hk]⟩

/-- Every offset below the committed offset lies in an emitted token: some token starts at a
boundary `s` at or before it and ends after it. -/
theorem exists_token_cover {w : List α} {i : ℕ} (hi : i < A.con w) :
    ∃ s n t, A.Boundary w s ∧ s ≤ i ∧ i < s + n ∧ A.Match (w.drop s) n t := by
  induction w using tok_induction (A := A) generalizing i with
  | halt w _ htok =>
    rw [con_of_tok_nil htok] at hi
    omega
  | emit w n t hl _ ih =>
    rw [con_of_longestMatch hl] at hi
    by_cases hin : i < n
    · exact ⟨0, n, t, boundary_zero w, Nat.zero_le i, by omega, by simpa using hl.1⟩
    · obtain ⟨s, n', t', hb, hsi, hlt, hm⟩ := ih (i := i - n) (by omega)
      refine ⟨n + s, n', t', hb.shift hl, by omega, by omega, ?_⟩
      rwa [List.drop_drop] at hm

/-- Lemma 2 in the form the later proofs use, for every input: a prefix of `w` that contains the
boundary after `k` tokens emits those `k` tokens and then scans its remainder from the initial
state. -/
theorem tok_prefix {v w : List α} (hv : v <+: w) (k : ℕ) (hk : A.offs w k ≤ v.length) :
    A.tok v = (A.tok w).take k ++ A.tok (v.drop (A.offs w k)) := by
  induction k generalizing v w with
  | zero => simp
  | succ k ih =>
    rcases A.tok_cases w with ⟨htok, _⟩ | ⟨n, t, hl, htok⟩
    · rw [offs_of_tok_nil htok, htok]
      simp
    · rw [offs_succ hl] at hk ⊢
      have hl' : A.LongestMatch v n t := hl.to_prefix hv (by omega)
      rw [tok_of_longestMatch hl', htok, List.take_succ_cons, List.cons_append,
        ih (prefix_drop hv n) (by rw [List.length_drop]; omega), List.drop_drop]

/-- Lemma 2 (Prefix stability) for every input: completeness of the tokenization of `w` is not used.
A prefix `v` of `w` that contains a boundary `s` of `w` emits the tokens `w` emits on `[0, s)`, has
`s` as a boundary, and scans its remainder from the initial state. -/
theorem prefix_stability {v w : List α} {s : ℕ} (hs : A.Boundary w s) (hv : v <+: w)
    (hlen : s ≤ v.length) :
    ∃ k, k ≤ (A.tok w).length ∧ A.offs w k = s ∧
      (A.tok v).take k = (A.tok w).take k ∧ A.offs v k = s ∧
      A.tok v = (A.tok w).take k ++ A.tok (v.drop s) := by
  obtain ⟨k₀, hk₀⟩ := hs
  obtain ⟨k, hk, hoffs⟩ : ∃ k, k ≤ (A.tok w).length ∧ A.offs w k = s := by
    rcases Nat.le_total k₀ (A.tok w).length with h | h
    · exact ⟨k₀, h, hk₀⟩
    · exact ⟨(A.tok w).length, Nat.le_refl _,
        by rw [← hk₀, offs, offs, List.take_of_length_le h, List.take_length]⟩
  have hp := tok_prefix (A := A) hv k (by omega)
  rw [hoffs] at hp
  have htake : (A.tok v).take k = (A.tok w).take k := by
    rw [hp, List.take_append_of_le_length
      (by rw [List.length_take]; omega), List.take_take, Nat.min_self]
  exact ⟨k, hk, hoffs, htake, by rw [offs, htake, ← hoffs, offs], hp⟩

/-- If the end of `x` is a boundary of the scan of `x ++ y`, the scan splits there, and `x` is
completely tokenizable. -/
theorem tok_append_of_boundary {x y : List α} (h : A.Boundary (x ++ y) x.length) :
    A.tok (x ++ y) = A.tok x ++ A.tok y ∧ A.Complete x := by
  obtain ⟨k, hk⟩ := h
  have hp := tok_prefix (A := A) (List.prefix_append x y) k (by omega)
  rw [hk, List.drop_length, tok_nil, List.append_nil] at hp
  have hd := tok_drop (A := A) (x ++ y) k
  rw [hk, List.drop_left] at hd
  refine ⟨?_, ?_⟩
  · rw [hp, ← hd, List.take_append_drop]
  · rw [Complete, con, hp, ← hk, offs]

/-- A prefix that contains the committed offset of `w` emits the tokens of `w` and halts at the same
offset. -/
theorem tok_prefix_of_con_le {v w : List α} (hv : v <+: w) (h : A.con w ≤ v.length) :
    A.tok v = A.tok w := by
  have hp := tok_prefix (A := A) hv (A.tok w).length (by rw [offs_length]; exact h)
  have hd := tok_drop (A := A) w (A.tok w).length
  rw [offs_length] at hp hd
  rw [List.drop_length] at hd
  have hnil : A.tok (v.drop (A.con w)) = [] := by
    rw [tok_eq_nil_iff]
    intro n t hm
    exact tok_eq_nil_iff.1 hd.symm n t (hm.of_prefix (prefix_drop hv _))
  rw [hp, hnil, List.take_length, List.append_nil]

/-- A match contains each of its offsets on an accepting run from the initial state. -/
theorem Match.split_at {w : List α} {n j : ℕ} {t : τ} (h : A.Match w n t) (hj : j < n) :
    ∃ u c v qa, w[j]? = some c ∧ u.length = j ∧
      A.run A.init (u ++ c :: v) = some qa ∧ A.Accepting qa := by
  obtain ⟨_, hn, qa, hrun, hacc⟩ := h
  have hjw : j < w.length := by omega
  refine ⟨w.take j, w[j], (w.take n).drop (j + 1), qa, by simp [hjw], by simp; omega, ?_, ⟨t, hacc⟩⟩
  have : w.take j ++ w[j] :: (w.take n).drop (j + 1) = w.take n := by
    have h1 : (w.take n).take j = w.take j := by rw [List.take_take]; congr 1; omega
    have h2 : j < (w.take n).length := by simp; omega
    have h3 : (w.take n)[j] = w[j] := by simp
    rw [← h1, ← h3, ← List.drop_eq_getElem_cons h2, List.take_append_drop]
  rw [this]
  exact hrun

end Automaton

end SplitPoints
