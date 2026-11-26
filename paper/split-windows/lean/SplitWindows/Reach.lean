module

public import Mathlib.Order.Lattice.Nat
public import SplitWindows.Examples
public import SplitWindows.GivenWindow
public import SplitWindows.Profile
public import SplitWindows.Scan

/-!
# Reach and its limits

Section 11, reach and its limits. The anchors of a completely tokenizable input at a width and at
every finite width, the reach as the longest spacing of consecutive anchors with the two ends of the
input counting as anchors, and the floor, the length of the longest token. The reach at a width is
at least the all-width reach, which is at least the floor; with a maximum token length `L` the
all-width reach is at most the larger of the first anchor and the floor plus `L - 1`, by Corollary
8. The examples: `aa` over `{a}`, `aaaaabbba` over `{a, aa, bbb}`, and a token set with one-byte
commas and digits and with string literals, in which every gap of every prefix of `,1,1,1…` is open.
-/

@[expose] public section

namespace SplitPoints

/-! ### The longest spacing of a set of positions -/

/-- `d` is a spacing of the positions `S` in an input of length `n`: the distance of two consecutive
marks, where the marks are `0`, `n` and the members of `S`, and consecutive means that no member of
`S` lies strictly between them. -/
def IsSpacing (S : Set ℕ) (n d : ℕ) : Prop :=
  0 < d ∧ ∃ a, (a = 0 ∨ a ∈ S) ∧ (a + d = n ∨ a + d ∈ S) ∧ ∀ i, a < i → i < a + d → i ∉ S

/-- The longest spacing of `S` in an input of length `n`. -/
noncomputable def longestSpacing (S : Set ℕ) (n : ℕ) : ℕ := sSup {d | IsSpacing S n d}

/-- An interval of `d` bytes inside the input with no member of `S` strictly inside it. -/
def FreeRun (S : Set ℕ) (n d : ℕ) : Prop := ∃ a, a + d ≤ n ∧ ∀ i, a < i → i < a + d → i ∉ S

variable {S S' : Set ℕ} {n d R : ℕ}

/-- A spacing of positions that lie inside the input is the length of an interval free of `S` inside
the input. -/
theorem IsSpacing.freeRun (hS : ∀ p ∈ S, p < n) (h : IsSpacing S n d) : FreeRun S n d := by
  obtain ⟨-, a, -, hend, hfree⟩ := h
  refine ⟨a, ?_, hfree⟩
  rcases hend with h | h
  · exact Nat.le_of_eq h
  · exact Nat.le_of_lt (hS _ h)

/-- The spacings of positions that lie inside an input of length `n` are bounded above. -/
theorem bddAbove_isSpacing (hS : ∀ p ∈ S, p < n) : BddAbove {d | IsSpacing S n d} := by
  refine ⟨n, fun d hd ↦ ?_⟩
  obtain ⟨a, ha, -⟩ := IsSpacing.freeRun hS hd
  omega

/-- A non-empty interval free of `S` extends to two consecutive marks. -/
theorem FreeRun.exists_isSpacing (h : FreeRun S n d) (hd : 0 < d) :
    ∃ d', d ≤ d' ∧ IsSpacing S n d' := by
  classical
  obtain ⟨a, han, hfree⟩ := h
  have hP0 : (fun l ↦ l = 0 ∨ l ∈ S) 0 := Or.inl rfl
  have hl := Nat.findGreatest_spec (P := fun l ↦ l = 0 ∨ l ∈ S) (Nat.zero_le a) hP0
  have hla := Nat.findGreatest_le (P := fun l ↦ l = 0 ∨ l ∈ S) a
  have hex : ∃ r, a + d ≤ r ∧ (r = n ∨ r ∈ S) := ⟨n, han, Or.inl rfl⟩
  obtain ⟨hr1, hr2⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex - Nat.findGreatest (fun l ↦ l = 0 ∨ l ∈ S) a, by omega, by omega,
    Nat.findGreatest (fun l ↦ l = 0 ∨ l ∈ S) a, hl, ?_, fun i hi1 hi2 hi ↦ ?_⟩
  · rw [Nat.add_sub_cancel' (by omega)]
    exact hr2
  · rw [Nat.add_sub_cancel' (by omega)] at hi2
    rcases Nat.lt_or_ge a i with hai | hai
    · rcases Nat.lt_or_ge i (a + d) with hid | hid
      · exact hfree i hai hid hi
      · exact Nat.find_min hex hi2 ⟨hid, Or.inr hi⟩
    · exact Nat.findGreatest_is_greatest hi1 hai (Or.inr hi)

/-- The longest spacing is at least every interval free of `S`. -/
theorem le_longestSpacing (hS : ∀ p ∈ S, p < n) (h : FreeRun S n d) : d ≤ longestSpacing S n := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact Nat.zero_le _
  · obtain ⟨d', hdd', hd'⟩ := h.exists_isSpacing hd
    exact Nat.le_trans hdd' (le_csSup (bddAbove_isSpacing hS) hd')

/-- The longest spacing is at most a bound on every interval free of `S`. -/
theorem longestSpacing_le (hS : ∀ p ∈ S, p < n) (h : ∀ d, FreeRun S n d → d ≤ R) :
    longestSpacing S n ≤ R :=
  csSup_le' fun d hd ↦ h d (IsSpacing.freeRun hS hd)

/-- The longest spacing is the length of the longest interval free of `S`. -/
theorem longestSpacing_eq (hS : ∀ p ∈ S, p < n) :
    longestSpacing S n = sSup {d | FreeRun S n d} := by
  have hbdd : BddAbove {d | FreeRun S n d} := ⟨n, fun d ⟨a, ha, _⟩ ↦ by omega⟩
  exact Nat.le_antisymm (longestSpacing_le hS fun d hd ↦ le_csSup hbdd hd)
    (csSup_le' fun d hd ↦ le_longestSpacing hS hd)

/-- More positions give a shorter longest spacing, or the same. -/
theorem longestSpacing_anti (hS : ∀ p ∈ S, p < n) (hS' : ∀ p ∈ S', p < n) (h : S' ⊆ S) :
    longestSpacing S n ≤ longestSpacing S' n :=
  longestSpacing_le hS fun _ ⟨a, ha, hfree⟩ ↦
    le_longestSpacing hS' ⟨a, ha, fun i h1 h2 hi ↦ hfree i h1 h2 (h hi)⟩

/-- The longest spacing of a non-empty input is a spacing: it is attained by two consecutive marks.
-/
theorem isSpacing_longestSpacing (hS : ∀ p ∈ S, p < n) (hn : 0 < n) :
    IsSpacing S n (longestSpacing S n) := by
  refine Nat.sSup_mem ?_ (bddAbove_isSpacing hS)
  have h1 : FreeRun S n 1 := ⟨0, hn, fun i h1 h2 ↦ by omega⟩
  obtain ⟨d', -, hd'⟩ := h1.exists_isSpacing Nat.one_pos
  exact ⟨d', hd'⟩

/-- With no position at all the longest spacing is the whole input. -/
theorem longestSpacing_empty (n : ℕ) : longestSpacing ∅ n = n :=
  Nat.le_antisymm (longestSpacing_le (by simp) fun d ⟨a, ha, _⟩ ↦ by omega)
    (le_longestSpacing (by simp) ⟨0, by omega, by simp⟩)

end SplitPoints

namespace SplitPoints

namespace Automaton

universe u v w

variable {α : Type u} {σ : Type v} {τ : Type w} (A : Automaton α σ τ)

/-! ### Anchors, reach and floor -/

/-- `p` is an anchor of `x` at width `H`: a position `t + g` with `0 < t + g < |x|` such that some
window `x[t .. t + h)` with `h ≤ H` has its gap `g` forced. The window is `W` in `x = u W v`, with
`t = |u|`, and the gap ranges over `0, …, h`. -/
def AnchorAt (H : ℕ) (x : List α) (p : ℕ) : Prop :=
  0 < p ∧ p < x.length ∧ ∃ (u W v : List α) (g : ℕ), x = u ++ W ++ v ∧ W.length ≤ H ∧ g ≤ W.length ∧
    A.Forced W g ∧ p = u.length + g

/-- `p` is an all-width anchor of `x`: an anchor at some finite width. -/
def AnchorAll (x : List α) (p : ℕ) : Prop := ∃ H, A.AnchorAt H x p

/-- The reach `R_H(x)`: the longest spacing of the anchors of `x` at width `H`, with `0` and `|x|`
counting as anchors. -/
noncomputable def reach (H : ℕ) (x : List α) : ℕ := longestSpacing {p | A.AnchorAt H x p} x.length

/-- The all-width reach `R_∞(x)`: the longest spacing of the all-width anchors of `x`. -/
noncomputable def reachAll (x : List α) : ℕ := longestSpacing {p | A.AnchorAll x p} x.length

/-- The floor `F(x)`: the length of the longest token of the tokenization of `x`. -/
def tokenFloor (x : List α) : ℕ := ((A.tok x).map Prod.snd).foldr max 0

/-- The first all-width anchor of `x`, taken as `|x|` when there is none. -/
noncomputable def firstAnchor (x : List α) : ℕ := sInf ({p | A.AnchorAll x p} ∪ {x.length})

variable {A}

/-- An anchor at width `H` is an anchor at every larger width. -/
theorem AnchorAt.mono {H H' : ℕ} {x : List α} {p : ℕ} (h : A.AnchorAt H x p) (hH : H ≤ H') :
    A.AnchorAt H' x p := by
  obtain ⟨h0, hp, u, W, v, g, hx, hW, hg, hf, hpg⟩ := h
  exact ⟨h0, hp, u, W, v, g, hx, Nat.le_trans hW hH, hg, hf, hpg⟩

/-- An anchor at some width is an all-width anchor. -/
theorem AnchorAt.anchorAll {H : ℕ} {x : List α} {p : ℕ} (h : A.AnchorAt H x p) :
    A.AnchorAll x p := ⟨H, h⟩

/-- An anchor is a token boundary wherever the input stands inside a completely tokenizable input.
-/
theorem AnchorAll.boundary_of_context {x : List α} {p : ℕ} (h : A.AnchorAll x p) {y z : List α}
    (hc : A.Complete (y ++ x ++ z)) : A.Boundary (y ++ x ++ z) (y.length + p) := by
  obtain ⟨H, -, -, u, W, v, g, rfl, -, -, hf, rfl⟩ := h
  have e : y ++ (u ++ W ++ v) ++ z = (y ++ u) ++ W ++ (v ++ z) := by simp
  rw [e] at hc ⊢
  have := hf (y ++ u) (v ++ z) hc
  rwa [List.length_append, Nat.add_assoc] at this

/-- Every anchor is a boundary of the tokenization. -/
theorem AnchorAll.boundary {x : List α} {p : ℕ} (h : A.AnchorAll x p) (hx : A.Complete x) :
    A.Boundary x p := by
  obtain ⟨H, -, -, u, W, v, g, rfl, -, -, hf, rfl⟩ := h
  exact hf u v hx

/-- Every anchor at width `H` lies below the length of the input. -/
theorem anchorAt_lt {H : ℕ} {x : List α} : ∀ p ∈ {p | A.AnchorAt H x p}, p < x.length :=
  fun _ h ↦ h.2.1

/-- Every all-width anchor lies below the length of the input. -/
theorem anchorAll_lt {x : List α} : ∀ p ∈ {p | A.AnchorAll x p}, p < x.length :=
  fun _ ⟨_, h⟩ ↦ h.2.1

/-! ### The inequalities `R_H(x) ≥ R_∞(x) ≥ F(x)` -/

/-- A wider budget adds anchors and removes none, so the reach does not grow with the width. -/
theorem reach_anti {H H' : ℕ} (hH : H ≤ H') (x : List α) : A.reach H' x ≤ A.reach H x :=
  longestSpacing_anti anchorAt_lt anchorAt_lt fun _ h ↦ AnchorAt.mono h hH

/-- `R_H(x) ≥ R_∞(x)`. -/
theorem reachAll_le_reach (H : ℕ) (x : List α) : A.reachAll x ≤ A.reach H x :=
  longestSpacing_anti anchorAll_lt anchorAt_lt fun _ h ↦ AnchorAt.anchorAll h

/-- The maximum of a list of numbers, `0` for the empty list, is at most every upper bound of its
elements. -/
theorem foldr_max_le {l : List ℕ} {R : ℕ} (h : ∀ a ∈ l, a ≤ R) : l.foldr max 0 ≤ R := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    exact Nat.max_le.2 ⟨h a (List.mem_cons_self ..), ih fun b hb ↦ h b (List.mem_cons_of_mem _ hb)⟩

/-- Every element of a list of numbers is at most its maximum. -/
theorem le_foldr_max {l : List ℕ} {a : ℕ} (h : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => exact absurd h List.not_mem_nil
  | cons b l ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

/-- No token is longer than the floor. -/
theorem offs_succ_le_tokenFloor (x : List α) (k : ℕ) :
    A.offs x (k + 1) ≤ A.offs x k + A.tokenFloor x := by
  rw [offs_succ_eq]
  cases h : (A.tok x)[k]? with
  | none => simp [lens]
  | some p =>
    have : p.2 ≤ A.tokenFloor x := le_foldr_max (List.mem_map_of_mem (List.mem_of_getElem? h))
    simpa [lens] using this

/-- `R_∞(x) ≥ F(x)`: every anchor is a boundary, so none lies strictly inside the longest token. -/
theorem tokenFloor_le_reachAll {x : List α} (hx : A.Complete x) :
    A.tokenFloor x ≤ A.reachAll x := by
  refine foldr_max_le fun ℓ hℓ ↦ ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hℓ
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hp
  have hsucc : A.offs x (k + 1) = A.offs x k + p.2 := by
    rw [offs_succ_eq, hk]
    simp [lens]
  refine le_longestSpacing anchorAll_lt ⟨A.offs x k, ?_, fun i hi1 hi2 hi ↦ ?_⟩
  · rw [← hsucc, ← hx]
    exact offs_le_con x _
  · have hcov : A.Covers x (A.offs x k) i := ⟨k, rfl, Nat.le_of_lt hi1, by omega⟩
    exact hcov.not_boundary hi1 (Nat.le_refl _) (AnchorAll.boundary hi hx)

/-! ### The bound through Corollary 8 -/

/-- The first anchor is an all-width anchor or the length of the input. -/
theorem firstAnchor_mem (x : List α) : A.firstAnchor x ∈ {p | A.AnchorAll x p} ∪ {x.length} :=
  Nat.sInf_mem ⟨x.length, Or.inr rfl⟩

/-- The first anchor is at most the length of the input. -/
theorem firstAnchor_le_length (x : List α) : A.firstAnchor x ≤ x.length := Nat.sInf_le (Or.inr rfl)

/-- The first anchor is at or before every anchor. -/
theorem firstAnchor_le {x : List α} {p : ℕ} (h : A.AnchorAll x p) : A.firstAnchor x ≤ p :=
  Nat.sInf_le (Or.inl h)

/-- With no anchor the first anchor is taken as the length of the input. -/
theorem firstAnchor_eq_length {x : List α} (h : ∀ p, ¬ A.AnchorAll x p) :
    A.firstAnchor x = x.length := by
  rcases firstAnchor_mem (A := A) x with h' | h'
  · exact absurd h' (h _)
  · exact h'

/-- When the input has an anchor, the first anchor is one. -/
theorem firstAnchor_anchorAll {x : List α} {p : ℕ} (h : A.AnchorAll x p) :
    A.AnchorAll x (A.firstAnchor x) := by
  rcases firstAnchor_mem (A := A) x with h' | h'
  · exact h'
  · have h1 := firstAnchor_le h
    have h2 := anchorAll_lt p h
    have h3 : A.firstAnchor x = x.length := h'
    omega

/-- Corollary 8 in the terms of anchors: with a maximum token length `L`, a boundary `b` of a
completely tokenizable `x` past an anchor, with `b + L ≤ |x|`, is an anchor at some finite width. -/
theorem AnchorAll.of_boundary {L : ℕ} (hL : A.MaxTokenLength L) {x : List α} (hx : A.Complete x)
    {p b : ℕ} (hp : A.AnchorAll x p) (hb : A.Boundary x b) (hpb : p < b) (hbL : b + L ≤ x.length)
    (hbx : b < x.length) :
    A.AnchorAll x b := by
  obtain ⟨H, -, -, u, Wa, v, ga, rfl, -, hga, hf, rfl⟩ := hp
  obtain ⟨hforced, -⟩ := resolving_width hL hx hga hf hb hpb hbL rfl
  have he : b ≤ max (b + L) (u.length + Wa.length) :=
    Nat.le_trans (Nat.le_add_right _ _) (Nat.le_max_left _ _)
  have hdrop : (u ++ Wa ++ v).drop u.length = Wa ++ v := by rw [List.append_assoc, List.drop_left]
  rw [hdrop] at hforced
  refine ⟨_, by omega, hbx, u, _,
    (Wa ++ v).drop (max (b + L) (u.length + Wa.length) - u.length), b - u.length, ?_,
    Nat.le_refl _, ?_, hforced, by omega⟩
  · rw [List.append_assoc, List.append_assoc, List.take_append_drop]
  · rw [List.length_take]
    simp only [List.length_append] at hbx ⊢
    omega

/-- The bound on the all-width reach: with a maximum token length `L`,
`R_∞(x) ≤ max(a₁, F(x) + L - 1)`, where `a₁` is the first anchor of `x`, taken as `|x|` when there
is none. -/
theorem reachAll_le_max {L : ℕ} (hL : A.MaxTokenLength L) {x : List α} (hx : A.Complete x) :
    A.reachAll x ≤ max (A.firstAnchor x) (A.tokenFloor x + L - 1) := by
  refine longestSpacing_le anchorAll_lt ?_
  rintro d ⟨a, han, hfree⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact Nat.zero_le _
  by_cases hhead : a + d ≤ A.firstAnchor x
  · exact Nat.le_trans (by omega) (Nat.le_max_left _ _)
  · refine Nat.le_trans ?_ (Nat.le_max_right _ _)
    have hlt : A.firstAnchor x < x.length := by omega
    have hanch : A.AnchorAll x (A.firstAnchor x) := by
      rcases firstAnchor_mem (A := A) x with h | h
      · exact h
      · exact absurd h (Nat.ne_of_lt hlt)
    have ha1 : A.firstAnchor x ≤ a := by
      by_contra hgt
      exact hfree _ (by omega) (by omega) hanch
    have hcon : A.con x = x.length := hx
    obtain ⟨s, k, rfl, hsa, hae⟩ := exists_covers (A := A) (x := x) (p := a) (by omega)
    have hfloor := offs_succ_le_tokenFloor (A := A) x k
    obtain ⟨m, t, hl, hm⟩ := exists_longestMatch_of_offs_lt (A := A) (x := x) (k := k) (by omega)
    have hmL := Match.le_of_maxTokenLength hL hl.1
    have hmpos := hl.1.pos
    by_cases hde : a + d ≤ A.offs x (k + 1)
    · omega
    · have hnot : ¬ A.AnchorAll x (A.offs x (k + 1)) := hfree _ hae (by omega)
      by_cases hbL : A.offs x (k + 1) + L ≤ x.length
      · exact absurd (hanch.of_boundary hL hx ⟨k + 1, rfl⟩ (by omega) hbL (by omega)) hnot
      · omega

end Automaton

end SplitPoints

namespace SplitPoints

namespace Automaton

universe u v w

variable {α : Type u} {σ : Type v} {τ : Type w} {A : Automaton α σ τ}

/-! ### No uniform radius: one-byte commas and digits, and string literals -/

/-- The prefix of length `H` of the periodic byte string `,1,1,1…` is `commaOne comma one true H`;
with `false` the string begins with the digit. -/
def commaOne (comma one : α) : Bool → ℕ → List α
  | _, 0 => []
  | true, H + 1 => comma :: commaOne comma one false H
  | false, H + 1 => one :: commaOne comma one true H

/-- The word `commaOne comma one s H` has `H` bytes. -/
@[simp] theorem length_commaOne (comma one : α) (s : Bool) (H : ℕ) :
    (commaOne comma one s H).length = H := by
  induction H generalizing s with
  | zero => cases s <;> rfl
  | succ H ih => cases s <;> simp [commaOne, ih]

/-- The bytes of the family alternate, and the prefix of `,1,1,1…` has its commas at the even
offsets. -/
theorem getElem?_commaOne (comma one : α) (s : Bool) {H i : ℕ} (hi : i < H) :
    (commaOne comma one s H)[i]? = some (if (i % 2 = 0 ↔ s = true) then comma else one) := by
  induction H generalizing s i with
  | zero => omega
  | succ H ih =>
    cases i with
    | zero => cases s <;> simp [commaOne]
    | succ i =>
      have h2 : (i + 1) % 2 = 0 ↔ ¬ i % 2 = 0 := by omega
      cases s <;> simp [commaOne, ih _ (Nat.lt_of_succ_lt_succ hi), h2]

/-- The first five bytes of the family. -/
theorem commaOne_five (comma one : α) :
    commaOne comma one true 5 = [comma, one, comma, one, comma] := rfl

/-- The first `k` singletons of the bytes of `l`, joined, have `min k |l|` bytes. -/
theorem length_take_flatten_singletons (l : List α) (k : ℕ) :
    (((l.map fun c ↦ [c]).take k).flatten).length = min k l.length := by
  induction l generalizing k with
  | nil => simp
  | cons c l ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [List.map_cons, List.take_succ_cons, List.flatten_cons,
        List.length_append, ih, List.length_cons,
        List.length_cons, List.length_nil]
      omega

/-- Joining the singletons of the bytes of `l` gives `l`. -/
theorem flatten_singletons (l : List α) : (l.map fun c ↦ [c]).flatten = l := by
  induction l with
  | nil => rfl
  | cons c l ih => rw [List.map_cons, List.flatten_cons, ih, List.singleton_append]

/-- When the comma and the digit are one-byte tokens, no longer token begins with a comma and none
begins with the digit and a comma, the scan of the family emits its bytes one by one. -/
theorem greedy_commaOne {comma one : α} (hc : A.Word [comma]) (ho : A.Word [one])
    (hcx : ∀ f : List α, f ≠ [] → ¬ A.Word (comma :: f))
    (hox : ∀ f : List α, ¬ A.Word (one :: comma :: f)) (s : Bool) (H : ℕ) :
    A.Greedy ((commaOne comma one s H).map fun c ↦ [c]) := by
  induction H generalizing s with
  | zero => cases s <;> exact trivial
  | succ H ih =>
    cases s with
    | true =>
      refine ⟨hc, fun m t hm ↦ ?_, ih false⟩
      by_contra hgt
      have hw := hm.word
      rw [List.singleton_append,
        show m = (m - 1) + 1 by simp at hgt; omega, List.take_succ_cons] at hw
      refine hcx _ (fun hnil ↦ ?_) hw
      have hle := hm.le_length
      have := congrArg List.length hnil
      simp only [List.length_take, List.length_nil, List.length_append,
        List.length_cons] at this hle hgt
      omega
    | false =>
      refine ⟨ho, fun m t hm ↦ ?_, ih true⟩
      by_contra hgt
      have hw := hm.word
      have hle := hm.le_length
      cases H with
      | zero =>
        simp only [commaOne, List.map_nil, List.flatten_nil, List.append_nil,
          List.length_singleton] at hle hgt
        omega
      | succ H =>
        rw [flatten_singletons, List.singleton_append,
          show m = (m - 2) + 1 + 1 by simp at hgt; omega, commaOne,
          List.take_succ_cons, List.take_succ_cons] at hw
        exact hox _ hw

/-- The two occurrences of a prefix `v_H` of `,1,1,1…`: the input `v_H` is completely tokenizable
with every gap a boundary, and the quoted input is completely tokenizable, as one token, with no gap
of `v_H` a boundary. -/
theorem open_commaOne_witnesses {comma one quote : α} (hc : A.Word [comma]) (ho : A.Word [one])
    (hcx : ∀ f : List α, f ≠ [] → ¬ A.Word (comma :: f))
    (hox : ∀ f : List α, ¬ A.Word (one :: comma :: f))
    (hs : ∀ H, A.Word (quote :: (commaOne comma one true H ++ [quote]))) {H g : ℕ} (hg : g ≤ H) :
    (A.Complete ([] ++ commaOne comma one true H ++ []) ∧
        A.Boundary ([] ++ commaOne comma one true H ++ []) (0 + g)) ∧
      A.Complete ([quote] ++ commaOne comma one true H ++ [quote]) ∧
        ¬ A.Boundary ([quote] ++ commaOne comma one true H ++ [quote]) (1 + g) := by
  have hgreedy := greedy_commaOne hc ho hcx hox true H
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [List.nil_append, List.append_nil, ← flatten_singletons (commaOne comma one true H)]
    exact (greedy_iff_isScan.1 hgreedy).complete
  · rw [List.nil_append, List.append_nil, Nat.zero_add,
      ← flatten_singletons (commaOne comma one true H),
      hgreedy.boundary_iff]
    exact ⟨g, by rw [length_take_flatten_singletons, length_commaOne]; omega⟩
  · exact (hs H).complete
  · exact (hs H).not_boundary (by simp) (by simp; omega)

/-- No uniform radius. Let the comma and the digit `1` be one-byte tokens, let no longer token begin
with a comma and none with the digit and a comma, and let a quote, a prefix of `,1,1,1…` and a quote
form one token. Then every gap of every prefix `v_H` of `,1,1,1…` is open: a boundary in the input
`v_H`, and inside a token in the quoted input. -/
theorem open_commaOne {comma one quote : α} (hc : A.Word [comma]) (ho : A.Word [one])
    (hcx : ∀ f : List α, f ≠ [] → ¬ A.Word (comma :: f))
    (hox : ∀ f : List α, ¬ A.Word (one :: comma :: f))
    (hs : ∀ H, A.Word (quote :: (commaOne comma one true H ++ [quote]))) {H g : ℕ} (hg : g ≤ H) :
    A.Open (commaOne comma one true H) g :=
  ⟨⟨[], [], (open_commaOne_witnesses hc ho hcx hox hs hg).1⟩,
    [quote], [quote], (open_commaOne_witnesses hc ho hcx hox hs hg).2⟩

end Automaton

end SplitPoints

namespace SplitWindows

namespace Examples

open SplitPoints SplitPoints.Automaton _root_.SplitWindows.Examples.Sym

/-! ### `{a}`: the input `aa` has reach 1 -/

/-- The token set `{a}`. -/
abbrev unary : Automaton Sym (List Sym) (List Sym) := trie [[a]]

/-- Gap 0 of the window `a` is forced: every `a` begins a token. -/
theorem unary_forced : unary.Forced [a] 0 :=
  (certifiedWindow_iff_profile.1 (ModelCertifies.certifiedWindow (by decide))).2.1

/-- Position 1 of `aa` is an anchor at every width from 1 on. -/
theorem unary_anchor {H : ℕ} (hH : 1 ≤ H) : unary.AnchorAt H [a, a] 1 :=
  ⟨Nat.one_pos, by decide, [a], [a], [], 0, rfl, hH, Nat.zero_le _, unary_forced, rfl⟩

/-- In an input of length `2`, positions below `2` that include `1` have longest spacing `1`. -/
theorem longestSpacing_two {S : Set ℕ} (hS : ∀ p ∈ S, p < 2) (h1 : 1 ∈ S) :
    longestSpacing S 2 = 1 := by
  refine Nat.le_antisymm (longestSpacing_le hS ?_)
    (le_longestSpacing hS ⟨0, by omega, fun i _ _ ↦ by omega⟩)
  rintro d ⟨c, hc, hfree⟩
  by_contra hgt
  exact hfree 1 (by omega) (by omega) h1

/-- Over `{a}` the input `aa` has reach 1 at every width from 1 on, and all-width reach 1. -/
theorem unary_reach : (∀ H, 1 ≤ H → unary.reach H [a, a] = 1) ∧ unary.reachAll [a, a] = 1 :=
  ⟨fun _ hH ↦ longestSpacing_two anchorAt_lt (unary_anchor hH),
    longestSpacing_two anchorAll_lt (unary_anchor (Nat.le_refl 1)).anchorAll⟩

/-- The input `aa` has no unanchored position: each of its two bytes begins an occurrence of the
window `a`, whose gap 0 is forced. -/
theorem unary_no_unanchored :
    ∀ p < 2, ∃ u v : List Sym, [a, a] = u ++ [a] ++ v ∧ u.length = p ∧ unary.Forced [a] 0 := by
  intro p hp
  interval_cases p
  · exact ⟨[], [a], rfl, rfl, unary_forced⟩
  · exact ⟨[a], [], rfl, rfl, unary_forced⟩

/-! ### `{a, aa, bbb}`: the input `aaaaabbba` has all-width reach 5 against a floor of 3 -/

/-- The token set `{a, aa, bbb}`. -/
abbrev runs : Automaton Sym (List Sym) (List Sym) := trie [[a], [a, a], [b, b, b]]

/-- The input `aaaaabbba`. -/
abbrev runsInput : List Sym := [a, a, a, a, a, b, b, b, a]

/-- The input scans as `aa`, `aa`, `a`, `bbb`, `a`, and its floor is 3. -/
theorem runs_scan :
    runs.tok runsInput = [([a, a], 2), ([a, a], 2), ([a], 1), ([b, b, b], 3), ([a], 1)] ∧
      runs.Complete runsInput ∧ runs.tokenFloor runsInput = 3 := by
  decide

/-- The boundaries of the input are 0, 2, 4, 5, 8 and 9. -/
theorem runs_boundary {i : ℕ} : runs.Boundary runsInput i ↔ i ∈ [0, 2, 4, 5, 8, 9] := by
  constructor
  · intro h
    have hle : i ≤ 9 := h.le_con
    interval_cases i <;> first | decide | exact absurd h (by decide)
  · intro h
    have hle : i ≤ 9 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      omega
    interval_cases i <;> first | decide | exact absurd h (by decide)

/-- A boundary follows every `a` that a `b` follows, and precedes every `a` that follows a `b`: gap
1 of the windows `ab` and `ba` is forced. -/
theorem runs_forced : runs.Forced [a, b] 1 ∧ runs.Forced [b, a] 1 :=
  ⟨(certifiedWindow_iff_profile.1 (ModelCertifies.certifiedWindow (by decide))).2.1,
    (certifiedWindow_iff_profile.1 (ModelCertifies.certifiedWindow (by decide))).2.1⟩

/-- The all-width anchors of the input are 5 and 8 alone, and both are anchors at width 2. The
boundaries 2 and 4 are anchors at no width, since a longer run of `a` may precede any occurrence: in
`a` followed by the input the positions 2 and 4 of the input are not boundaries. -/
theorem runs_anchorAll {p : ℕ} : runs.AnchorAll runsInput p ↔ p = 5 ∨ p = 8 := by
  constructor
  · intro h
    have hb := h.boundary runs_scan.2.1
    have hb' := h.boundary_of_context (y := [a]) (z := []) (by decide)
    obtain ⟨H, -, hlt, -⟩ := h
    have hlt' : p < 9 := hlt
    interval_cases p <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hb (by decide) |
      exact absurd hb' (by decide)
  · rintro (rfl | rfl)
    · exact ⟨2, by decide, by decide, [a, a, a, a], [a, b], [b, b, a], 1,
        rfl, Nat.le_refl _, by decide,
        runs_forced.1, rfl⟩
    · exact ⟨2, by decide, by decide, [a, a, a, a, a, b, b], [b, a], [], 1,
        rfl, Nat.le_refl _, by decide,
        runs_forced.2, rfl⟩

/-- The anchors at width 2, and at every larger width, are already the all-width anchors. -/
theorem runs_anchorAt {H p : ℕ} (hH : 2 ≤ H) : runs.AnchorAt H runsInput p ↔ p = 5 ∨ p = 8 := by
  constructor
  · exact fun h ↦ runs_anchorAll.1 h.anchorAll
  · rintro (rfl | rfl)
    · exact AnchorAt.mono
        ⟨by decide, by decide, [a, a, a, a], [a, b], [b, b, a], 1, rfl, Nat.le_refl _, by decide,
        runs_forced.1, rfl⟩ hH
    · exact AnchorAt.mono
        ⟨by decide, by decide, [a, a, a, a, a, b, b], [b, a], [], 1, rfl, Nat.le_refl _,
        by decide, runs_forced.2, rfl⟩ hH

/-- In an input of length `9`, the positions `5` and `8` have longest spacing `5`. -/
theorem longestSpacing_runs {S : Set ℕ} (hS : ∀ p, p ∈ S ↔ p = 5 ∨ p = 8) :
    longestSpacing S 9 = 5 := by
  have hlt : ∀ p ∈ S, p < 9 := fun p hp ↦ by
    rcases (hS p).1 hp with rfl | rfl <;> omega
  refine Nat.le_antisymm (longestSpacing_le hlt ?_)
    (le_longestSpacing hlt ⟨0, by omega, fun i _ _ hi ↦ ?_⟩)
  · rintro d ⟨c, hc, hfree⟩
    by_contra hgt
    exact hfree 5 (by omega) (by omega) ((hS 5).2 (Or.inl rfl))
  · rcases (hS i).1 hi with rfl | rfl <;> omega

/-- The all-width reach of the input is 5, against a floor of 3, and the reach at every width from 2
on is 5 as well. -/
theorem runs_reach :
    runs.reachAll runsInput = 5 ∧ runs.tokenFloor runsInput = 3 ∧
      ∀ H, 2 ≤ H → runs.reach H runsInput = 5 :=
  ⟨longestSpacing_runs fun _ ↦ runs_anchorAll, runs_scan.2.2, fun _ hH ↦ longestSpacing_runs fun _ ↦
    runs_anchorAt hH⟩

/-- The first anchor of the input is 5, so the bound `max(a₁, F + L - 1)` with `L = 3` is `5`, and
is attained. -/
theorem runs_firstAnchor : runs.firstAnchor runsInput = 5 ∧ runs.MaxTokenLength 3 := by
  refine ⟨Nat.le_antisymm (firstAnchor_le (runs_anchorAll.2 (Or.inl rfl))) ?_, fun f hf ↦ ?_⟩
  · rcases firstAnchor_mem (A := runs) runsInput with h | h
    · rcases runs_anchorAll.1 h with h | h <;> omega
    · have : runs.firstAnchor runsInput = 9 := h
      omega
  · have hmem := (trie_word.1 hf).2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl <;> decide

end Examples

/-! ### A token set with commas, the digit `1` and string literals -/

namespace Reach

open SplitPoints SplitPoints.Automaton

/-- The bytes of the small token set: a comma, the digit `1` and a quote. -/
inductive Byte
  | comma | one | quote
  deriving DecidableEq

/-- The states: the start, after a comma, after the digit, inside a string, after the closing quote.
-/
inductive St
  | root | sep | num | str | fin
  deriving DecidableEq

/-- The token automaton: a comma, the digit `1`, and a string literal, a quote, any bytes other than
a quote, and a quote. -/
def aut : Automaton Byte St Unit where
  init := .root
  step
    | .root, .comma => some .sep
    | .root, .one => some .num
    | .root, .quote => some .str
    | .str, .comma => some .str
    | .str, .one => some .str
    | .str, .quote => some .fin
    | _, _ => none
  accept
    | .sep => some ()
    | .num => some ()
    | .fin => some ()
    | _ => none

/-- Inside a string every byte other than a quote is read. -/
theorem run_str_of_not_mem {w : List Byte} (hw : .quote ∉ w) : aut.run .str w = some .str := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    have hc : c ≠ .quote := fun h ↦ hw (h ▸ List.mem_cons_self ..)
    have hstep : aut.step .str c = some .str := by
      cases c
      · rfl
      · rfl
      · exact absurd rfl hc
    exact aut.run_cons_eq_some.2 ⟨.str, hstep, ih fun h ↦ hw (List.mem_cons_of_mem _ h)⟩

/-- A string literal is a token: a quote, any bytes other than a quote, and a quote. -/
theorem word_string_of_not_mem (w : List Byte) (hw : .quote ∉ w) :
    aut.Word (.quote :: (w ++ [.quote])) :=
  ⟨List.cons_ne_nil _ _, .fin,
    aut.run_cons_eq_some.2
      ⟨.str, rfl, aut.run_append_eq_some.2 ⟨.str, run_str_of_not_mem hw, rfl⟩⟩, (), rfl⟩

/-- The prefixes of `,1,1,1…` contain no quote. -/
theorem not_mem_commaOne (s : Bool) (H : ℕ) : Byte.quote ∉ commaOne Byte.comma Byte.one s H := by
  induction H generalizing s with
  | zero => cases s <;> simp [commaOne]
  | succ H ih => cases s <;> simp [commaOne, ih]

/-- A quote, a prefix of `,1,1,1…` and a quote form one token. -/
theorem word_string (H : ℕ) : aut.Word (.quote :: (commaOne .comma .one true H ++ [.quote])) :=
  word_string_of_not_mem _ (not_mem_commaOne true H)

/-- The comma is a token. -/
theorem word_comma : aut.Word [.comma] := ⟨List.cons_ne_nil _ _, .sep, rfl, (), rfl⟩

/-- The digit `1` is a token. -/
theorem word_one : aut.Word [.one] := ⟨List.cons_ne_nil _ _, .num, rfl, (), rfl⟩

/-- No token longer than one byte begins with a comma. -/
theorem not_word_comma (f : List Byte) (hf : f ≠ []) : ¬ aut.Word (.comma :: f) := by
  rintro ⟨-, q, hq, -⟩
  cases f with
  | nil => exact hf rfl
  | cons c f =>
    obtain ⟨r, hr, hrest⟩ := aut.run_cons_eq_some.1 hq
    cases hr
    obtain ⟨r', hr', -⟩ := aut.run_cons_eq_some.1 hrest
    cases c <;> cases hr'

/-- No token begins with the digit and a comma. -/
theorem not_word_one_comma (f : List Byte) : ¬ aut.Word (.one :: .comma :: f) := by
  rintro ⟨-, q, hq, -⟩
  obtain ⟨r, hr, hrest⟩ := aut.run_cons_eq_some.1 hq
  cases hr
  obtain ⟨r', hr', -⟩ := aut.run_cons_eq_some.1 hrest
  cases hr'

/-- Over this token set every gap of every prefix of `,1,1,1…` is open. -/
theorem open_family {H g : ℕ} (hg : g ≤ H) : aut.Open (commaOne .comma .one true H) g :=
  open_commaOne word_comma word_one not_word_comma not_word_one_comma word_string hg

end Reach

end SplitWindows
