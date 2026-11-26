module

public import Mathlib.Order.Bounds.Defs
public import Mathlib.SetTheory.Cardinal.Finite
public import SplitWindows.Contexts
public import SplitWindows.Examples
public import SplitWindows.GapReduction
public import SplitWindows.Profile
public import SplitWindows.Scan

/-!
# Windows of one and of two bytes

Windows of one and of two bytes, from the proof of Theorem 13 (A given window): the pairs that are
certified exactly when one gap is forced, the exact criterion for the origin `0` of a window of two
bytes over two symbols, the bound `2n + 1` on a shortest input that refutes an origin of such a
window, and the cycle family that attains the bound.

An input `u ++ W ++ v` refutes the origin `o` of `W` at the occurrence at offset `|u|` when it is
completely tokenizable and the token that contains the last byte of the occurrence does not begin at
gap `o`. The number `n` of states is `Nat.card σ`. No hypothesis that every state is live is used
anywhere in this file.
-/

@[expose] public section

namespace SplitWindows

namespace TwoBytes

open SplitPoints SplitPoints.Automaton

universe u v w

variable {α : Type u} {σ : Type v} {τ : Type w} {A : Automaton α σ τ}

/-! ### Refuting an origin -/

/-- The input `u W v` refutes the origin `o` of `W` at the occurrence at offset `|u|`: it is
completely tokenizable and the token that contains the last byte of the occurrence does not begin at
gap `o`. -/
def Refutes (A : Automaton α σ τ) (W : List α) (o : ℕ) (u v : List α) : Prop :=
  A.Complete (u ++ W ++ v) ∧ ¬ A.Covers (u ++ W ++ v) (u.length + o) (u.length + W.length - 1)

/-- The origin `o` of `W` is refuted: some completely tokenizable input has an occurrence of `W` at
which the token that contains the last byte of `W` does not begin at gap `o`. -/
def Refuted (A : Automaton α σ τ) (W : List α) (o : ℕ) : Prop := ∃ u v : List α, Refutes A W o u v

/-- A pair is a certified split window exactly when the origin is an offset of the window and is not
refuted. -/
theorem certifiedWindow_iff_not_refuted {W : List α} {o : ℕ} :
    A.CertifiedWindow W o ↔ o < W.length ∧ ¬ Refuted A W o := by
  constructor
  · rintro ⟨ho, h⟩
    exact ⟨ho, fun ⟨u, v, hz, hno⟩ ↦ hno (h u v hz)⟩
  · rintro ⟨ho, h⟩
    refine ⟨ho, fun u v hz ↦ ?_⟩
    by_contra hno
    exact h ⟨u, v, hz, hno⟩

/-- At a window of two bytes, an occurrence refutes the origin `0` exactly when its gap `0` is not a
boundary or its gap `1` is one. -/
theorem refutes_zero_iff {x y : α} {u v : List α} :
    Refutes A [x, y] 0 u v ↔ A.Complete (u ++ [x, y] ++ v) ∧
      (¬ A.Boundary (u ++ [x, y] ++ v) u.length ∨
        A.Boundary (u ++ [x, y] ++ v) (u.length + 1)) := by
  refine and_congr_right fun hz ↦ ?_
  rw [covers_occurrence_iff hz (by simp)]
  simp only [List.length_cons, List.length_nil, Nat.add_zero]
  constructor
  · intro h
    by_contra hc
    rw [not_or, not_not] at hc
    refine h ⟨by omega, hc.1, fun g h0 h2 ↦ ?_⟩
    obtain rfl : g = 1 := by omega
    exact hc.2
  · rintro (h | h) ⟨-, h0, h1⟩
    · exact h h0
    · exact h1 1 (by omega) (by omega) h

/-- At a window of two bytes, an occurrence refutes the origin `1` exactly when a token crosses its
gap `1`. -/
theorem refutes_one_iff {x y : α} {u v : List α} :
    Refutes A [x, y] 1 u v ↔
      A.Complete (u ++ [x, y] ++ v) ∧ ¬ A.Boundary (u ++ [x, y] ++ v) (u.length + 1) := by
  refine and_congr_right fun hz ↦ ?_
  rw [covers_occurrence_iff hz (by simp)]
  simp only [List.length_cons, List.length_nil]
  constructor
  · exact fun h hb ↦ h ⟨by omega, hb, fun g h1 h2 ↦ by omega⟩
  · exact fun h hc ↦ h hc.2.1

/-! ### One token -/

/-- A word of the token language, as an input, is one token: its boundaries are its two ends. -/
theorem word_boundary_iff {f : List α} (hf : A.Word f) {c : ℕ} :
    A.Boundary f c ↔ c = 0 ∨ c = f.length := by
  obtain ⟨t, hl⟩ := Word.longestMatch hf
  rw [boundary_iff_zero_or_drop hl, List.drop_length, boundary_nil_iff]
  omega

/-- A word of the token language at the head of an input is a match of it. -/
theorem exists_match_of_word_prefix {f x : List α} (hf : A.Word f) (hp : f <+: x) :
    ∃ t, A.Match x f.length t := by
  obtain ⟨r, rfl⟩ := hp
  exact exists_match_iff.2 ⟨by simp, by rwa [List.take_left]⟩

/-- The accepted word of one byte, in terms of the state `δ(q₀, x)`. -/
theorem word_singleton_iff {x : α} :
    A.Word [x] ↔ ∃ p, A.step A.init x = some p ∧ A.Accepting p := by
  constructor
  · rintro ⟨-, q, hq, hacc⟩
    obtain ⟨p, hp, hnil⟩ := A.run_cons_eq_some.1 hq
    obtain rfl : p = q := by simpa using hnil
    exact ⟨p, hp, hacc⟩
  · rintro ⟨p, hp, hacc⟩
    exact ⟨by simp, p, A.run_cons_eq_some.2 ⟨p, hp, rfl⟩, hacc⟩

/-- The accepted word of two bytes, in terms of the states `δ(q₀, x)` and `δ(δ(q₀, x), y)`. -/
theorem word_pair_iff {x y : α} :
    A.Word [x, y] ↔ ∃ p r, A.step A.init x = some p ∧ A.step p y = some r ∧ A.Accepting r := by
  constructor
  · rintro ⟨-, q, hq, hacc⟩
    obtain ⟨p, hp, hq⟩ := A.run_cons_eq_some.1 hq
    obtain ⟨r, hr, hnil⟩ := A.run_cons_eq_some.1 hq
    obtain rfl : r = q := by simpa using hnil
    exact ⟨p, r, hp, hr, hacc⟩
  · rintro ⟨p, r, hp, hr, hacc⟩
    exact ⟨by simp, r, A.run_cons_eq_some.2 ⟨p, hp, A.run_cons_eq_some.2 ⟨r, hr, rfl⟩⟩, hacc⟩

/-- The token that contains a byte of a completely tokenizable input: a word of the token language
made of a suffix of the bytes before the byte, the byte, and a prefix of the bytes after it, between
two token boundaries with none strictly between them. -/
theorem exists_token_at {l r : List α} {c : α} (hz : A.Complete (l ++ c :: r)) :
    ∃ a b : List α, a <:+ l ∧ b <+: r ∧ A.Word (a ++ c :: b) ∧
      A.Boundary (l ++ c :: r) (l.length - a.length) ∧
        A.Boundary (l ++ c :: r) (l.length + 1 + b.length) ∧
      ∀ e, A.Boundary (l ++ c :: r) e → e ≤ l.length - a.length ∨ l.length + 1 + b.length ≤ e := by
  have hlen : (l ++ c :: r).length = l.length + (r.length + 1) := by simp
  have hp : l.length < A.con (l ++ c :: r) := by
    rw [show A.con (l ++ c :: r) = (l ++ c :: r).length from hz, hlen]
    omega
  obtain ⟨s, hcov⟩ := exists_covers hp
  have hs := hcov.boundary
  have hsl := hcov.le
  obtain ⟨n, t, hl, hbn, hnone⟩ := hz.exists_longestMatch_of_boundary hs (by rw [hlen]; omega)
  have hpn : l.length < s + n := by
    by_contra hge
    exact hcov.not_boundary (i := s + n) (by have := hl.1.pos; omega) (by omega) hbn
  have hdrop : (l ++ c :: r).drop s = l.drop s ++ c :: r := List.drop_append_of_le_length hsl
  rw [hdrop] at hl
  have hnle := hl.1.le_length
  rw [List.length_append, List.length_drop, List.length_cons] at hnle
  obtain ⟨k, hk⟩ : ∃ k, n = (l.drop s).length + (k + 1) :=
    ⟨n - (l.length - s) - 1, by rw [List.length_drop]; omega⟩
  have hkr : k ≤ r.length := by
    rw [List.length_drop] at hk
    omega
  have hw := Match.word hl.1
  rw [hk, List.take_length_add_append, List.take_succ_cons] at hw
  have hbl : (r.take k).length = k := by rw [List.length_take]; omega
  have hal : l.length - (l.drop s).length = s := by rw [List.length_drop]; omega
  have hend : l.length + 1 + (r.take k).length = s + n := by rw [hbl, hk, List.length_drop]; omega
  refine ⟨l.drop s, r.take k, List.drop_suffix s l, List.take_prefix k r, hw, ?_, ?_, fun e he ↦ ?_⟩
  · rwa [hal]
  · rwa [hend]
  · rw [hal, hend]
    exact hnone e he

/-! ### Windows of one byte and the origin `1` of a window of two bytes -/

/-- For a window `x y` of two bytes, the pair `(x y, 1)` is a certified split window exactly when
gap `1` is forced. -/
theorem certifiedWindow_two_bytes_one_iff {x y : α} :
    A.CertifiedWindow [x, y] 1 ↔ A.Forced [x, y] 1 := by
  rw [certifiedWindow_iff_profile]
  constructor
  · exact fun h ↦ h.2.1
  · exact fun h ↦ ⟨by simp, h, fun g h0 h1 ↦ by simp at h1; omega⟩

/-- The pair `(x y, 0)` is a certified split window exactly when gap `0` is forced and gap `1` is
crossed. -/
theorem certifiedWindow_two_bytes_zero_iff {x y : α} :
    A.CertifiedWindow [x, y] 0 ↔ A.Forced [x, y] 0 ∧ A.Crossed [x, y] 1 := by
  rw [certifiedWindow_iff_profile]
  constructor
  · exact fun h ↦ ⟨h.2.1, h.2.2 1 (by omega) (by simp)⟩
  · rintro ⟨hf, hc⟩
    refine ⟨by simp, hf, fun g h0 h1 ↦ ?_⟩
    obtain rfl : g = 1 := by simp at h1; omega
    exact hc

/-- The pair `(x y, 0)` is not a certified split window unless gap `0` is forced. -/
theorem forced_zero_of_certifiedWindow {x y : α} (h : A.CertifiedWindow [x, y] 0) :
    A.Forced [x, y] 0 :=
  (certifiedWindow_two_bytes_zero_iff.1 h).1

/-! ### The origin `0` when gap `0` is forced -/

/-- When gap `0` of `x y` is forced, no accepted word contains `x y` after its first byte. -/
theorem not_word_of_forced {x y : α} (hf : A.Forced [x, y] 0) {a b : List α} (ha : a ≠ []) :
    ¬ A.Word (a ++ [x, y] ++ b) := by
  intro hw
  have hb := (word_boundary_iff hw).1 (hf a b (Word.complete hw))
  have := List.length_pos_iff.2 ha
  simp only [List.length_append, List.length_cons, List.length_nil] at hb
  omega

/-- When gap `0` of `x y` is forced, an occurrence refutes the origin `0` exactly when a token
begins at its gap `1`. -/
theorem refutes_zero_iff_of_forced {x y : α} (hf : A.Forced [x, y] 0) {u v : List α} :
    Refutes A [x, y] 0 u v ↔
      A.Complete (u ++ [x, y] ++ v) ∧ A.Boundary (u ++ [x, y] ++ v) (u.length + 1) := by
  rw [refutes_zero_iff]
  refine and_congr_right fun hz ↦ ?_
  constructor
  · rintro (h | h)
    · exact absurd (hf u v hz) h
    · exact h
  · exact Or.inr

/-- In a completely tokenizable input, a token begins at gap `1` of an occurrence of `x y` exactly
when the token that contains `y` begins there. -/
theorem boundary_one_iff_covers {x y : α} {u v : List α} (hz : A.Complete (u ++ [x, y] ++ v)) :
    A.Boundary (u ++ [x, y] ++ v) (u.length + 1) ↔
      A.Covers (u ++ [x, y] ++ v) (u.length + 1) (u.length + 1) := by
  rw [boundary_iff_begins hz]
  constructor
  · rintro (h | h)
    · exact h
    · simp only [List.length_append, List.length_cons, List.length_nil] at h
      omega
  · exact Or.inl

/-- The two tokens at an occurrence of `x y` at whose gaps `0` and `1` tokens begin: the scan emits
the single byte `x` at gap `0` and a token of `n` bytes at gap `1`. -/
theorem exists_tokens_at_occurrence {x y : α} {u v : List α} (hz : A.Complete (u ++ [x, y] ++ v))
    (h0 : A.Boundary (u ++ [x, y] ++ v) u.length)
    (h1 : A.Boundary (u ++ [x, y] ++ v) (u.length + 1)) :
    ∃ (t₀ t : τ) (n : ℕ), A.LongestMatch (x :: y :: v) 1 t₀ ∧ A.LongestMatch (y :: v) n t ∧
      A.Boundary (u ++ [x, y] ++ v) (u.length + 1 + n) ∧
      ∀ e, A.Boundary (u ++ [x, y] ++ v) e → e ≤ u.length + 1 ∨ u.length + 1 + n ≤ e := by
  have hlen : (u ++ [x, y] ++ v).length = u.length + 2 + v.length := by
    simp only [List.length_append, List.length_cons, List.length_nil]
  obtain ⟨n₀, t₀, hl₀, -, hnone₀⟩ := hz.exists_longestMatch_of_boundary h0 (by omega)
  obtain ⟨n, t, hl, hbn, hnone⟩ := hz.exists_longestMatch_of_boundary h1 (by omega)
  have hn₀ : n₀ = 1 := by
    have := hl₀.1.pos
    have := hnone₀ _ h1
    omega
  subst hn₀
  have e0 := drop_occurrence u [x, y] v (c := 0) (by simp)
  have e1 := drop_occurrence u [x, y] v (c := 1) (by simp)
  rw [Nat.add_zero] at e0
  rw [e0] at hl₀
  rw [e1] at hl
  exact ⟨t₀, t, n, hl₀, hl, hbn, hnone⟩

/-- An occurrence at whose gaps `0` and `1` tokens begin, cut down to the byte `x` and the token at
gap `1`. That token is `y` followed by the first `k` bytes after the occurrence: the next boundary
of the input after gap `1` lies `k + 1` bytes later. Both are words of the token language, and the
input of the two is still scanned as the two: its boundaries are `0`, `1` and its end. -/
theorem exists_cut_down {x y : α} {u v : List α} (hz : A.Complete (u ++ [x, y] ++ v))
    (h0 : A.Boundary (u ++ [x, y] ++ v) u.length)
    (h1 : A.Boundary (u ++ [x, y] ++ v) (u.length + 1)) :
    ∃ k, k ≤ v.length ∧ A.Word [x] ∧ A.Word (y :: v.take k) ∧
      A.Boundary (u ++ [x, y] ++ v) (u.length + 1 + (k + 1)) ∧
      (∀ e, A.Boundary (u ++ [x, y] ++ v) e → e ≤ u.length + 1 ∨ u.length + 1 + (k + 1) ≤ e) ∧
      A.Complete ([x, y] ++ v.take k) ∧ ∀ c,
        A.Boundary ([x, y] ++ v.take k) c ↔ c = 0 ∨ c = 1 ∨ c = k + 2 := by
  obtain ⟨t₀, t, n, hl₀, hl, hbn, hnone⟩ := exists_tokens_at_occurrence hz h0 h1
  have hw₀ := Match.word hl₀.1
  have hw := Match.word hl.1
  have hnpos := hl.1.pos
  have hnle := hl.1.le_length
  rw [List.length_cons] at hnle
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [List.take_succ_cons] at hw
  have hslice :
    ((u ++ [x, y] ++ v).take (u.length + 1 + (k + 1))).drop u.length = [x, y] ++ v.take k := by
    rw [List.append_assoc,
      show u.length + 1 + (k + 1) = u.length + (k + 2) by omega, List.take_length_add_append,
      List.drop_left]
    rfl
  have hc := complete_slice h0 hbn (by omega)
  rw [hslice] at hc
  refine ⟨k, by omega, hw₀, hw, hbn, hnone, hc, fun c ↦ ?_⟩
  rw [← hslice, boundary_slice_iff h0 hbn (by omega)]
  constructor
  · rintro ⟨hle, hb⟩
    have := hnone _ hb
    omega
  · rintro (rfl | rfl | rfl)
    · exact ⟨by omega, h0⟩
    · exact ⟨by omega, h1⟩
    · exact ⟨by omega, by rwa [show u.length + (k + 2) = u.length + 1 + (k + 1) by omega]⟩

/-! ### The input `x y^j` -/

/-- If `x` and `y^j` with `j ≥ 1` are accepted and no word `x y^l` with `1 ≤ l ≤ j` is, the input
`x y^j` is scanned as `x` and `y^j`: it is completely tokenizable and a token begins after its first
byte. -/
theorem complete_cons_replicate {x y : α} {j : ℕ} (hx : A.Word [x])
    (hy : A.Word (List.replicate j y))
    (hno : ∀ l, 1 ≤ l → l ≤ j → ¬ A.Word (x :: List.replicate l y)) :
    A.Complete ([x] ++ List.replicate j y) ∧ A.Boundary ([x] ++ List.replicate j y) 1 := by
  have hg : A.Greedy [[x], List.replicate j y] := by
    refine ⟨hx, fun m t hm ↦ ?_, hy, fun m t hm ↦ ?_, trivial⟩
    · by_contra hlt
      have hw := Match.word hm
      have hle := hm.le_length
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil,
        List.length_append, List.length_cons,
        List.length_nil, List.length_replicate] at hle hlt
      obtain ⟨l, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil,
        List.singleton_append, List.take_succ_cons,
        List.take_replicate] at hw
      rw [Nat.min_eq_left (by omega)] at hw
      exact hno l (by omega) (by omega) hw
    · have := hm.le_length
      simpa using this
  have hflat : [[x], List.replicate j y].flatten = [x] ++ List.replicate j y := by simp
  refine ⟨complete_iff_exists_greedy.2 ⟨_, hg, hflat⟩, ?_⟩
  rw [← hflat, hg.boundary_iff]
  exact ⟨1, by simp⟩

/-- Under the same hypotheses the input `x y^j` refutes the origin `0` of `x y` at its occurrence at
offset `0`. -/
theorem refutes_cons_replicate {x y : α} {j : ℕ} (hx : A.Word [x])
    (hy : A.Word (List.replicate (j + 1) y))
    (hno : ∀ l, 1 ≤ l → l ≤ j + 1 → ¬ A.Word (x :: List.replicate l y)) :
    Refutes A [x, y] 0 [] (List.replicate j y) := by
  obtain ⟨hc, hb⟩ := complete_cons_replicate hx hy hno
  exact refutes_zero_iff.2 ⟨hc, Or.inr hb⟩

/-- The least `j ≥ 1` with `y^j` accepted is at most the number of states. -/
theorem least_replicate_le [Finite σ] {y : α} {j : ℕ} (hy : A.Word (List.replicate j y))
    (hmin : ∀ i, 1 ≤ i → i < j → ¬ A.Word (List.replicate i y)) : j ≤ Nat.card σ := by
  classical
  have := Fintype.ofFinite σ
  by_contra hlt
  obtain ⟨-, qa, hqa, hacc⟩ := hy
  have hdef : ∀ i, i ≤ j → ∃ r, A.run A.init (List.replicate i y) = some r ∧
      A.run r (List.replicate (j - i) y) = some qa := by
    intro i hi
    have h := hqa
    rw [show j = i + (j - i) by omega, List.replicate_add] at h
    obtain ⟨r, hr, hr'⟩ := A.run_append_eq_some.1 h
    exact ⟨r, hr, hr'⟩
  obtain ⟨i₁, i₂, h1, h12, h2, he⟩ := exists_repeat_of_card_lt
    (fun i ↦ (A.run A.init (List.replicate i y)).getD A.init) Finset.univ (L := j)
    (by rw [Finset.card_univ, ← Nat.card_eq_fintype_card]; omega) (fun _ _ _ ↦ Finset.mem_univ _)
  obtain ⟨r₁, hr₁, -⟩ := hdef i₁ (by omega)
  obtain ⟨r₂, hr₂, hr₂'⟩ := hdef i₂ h2
  simp only [hr₁, hr₂, Option.getD_some] at he
  subst he
  refine hmin (i₁ + (j - i₂)) (by omega) (by omega) ⟨?_, qa, ?_, hacc⟩
  · intro h
    have := congrArg List.length h
    simp only [List.length_replicate, List.length_nil] at this
    omega
  · rw [List.replicate_add]
    exact A.run_append_eq_some.2 ⟨r₁, hr₁, hr₂'⟩

/-! ### The origin `0` of `x y` with `x ≠ y` over two symbols -/

/-- A word over the two symbols `x` and `y` that does not contain `x y` is `y^h x^i`. -/
theorem eq_replicate_append_replicate {x y : α} (h2 : ∀ c : α, c = x ∨ c = y) (T : List α)
    (hno : ∀ a b : List α, T ≠ a ++ [x, y] ++ b) :
    ∃ h i, T = List.replicate h y ++ List.replicate i x := by
  induction T with
  | nil => exact ⟨0, 0, rfl⟩
  | cons c T ih =>
    obtain ⟨h, i, rfl⟩ := ih fun a b he ↦ hno (c :: a) b (by rw [he]; rfl)
    rcases h2 c with rfl | rfl
    · cases h with
      | zero => exact ⟨0, i + 1, rfl⟩
      | succ h => exact absurd rfl (hno [] (List.replicate h y ++ List.replicate i c))
    · exact ⟨h + 1, i, rfl⟩

/-- When gap `0` of `x y` is forced, no accepted word of two or more bytes begins with `y` and ends
with `x`: the input of two copies of it would be scanned as the two, with gap `0` of the occurrence
across them inside the first. -/
theorem not_word_of_forced_of_wrap {x y : α} (hf : A.Forced [x, y] 0) {a f : List α} (ha : a ≠ [])
    (h : a ++ [x] = y :: f) : ¬ A.Word (a ++ [x]) := by
  intro hw
  have hapos := List.length_pos_iff.2 ha
  have hg : A.Greedy [a ++ [x], a ++ [x]] := by
    refine ⟨hw, fun m t hm ↦ ?_, hw, fun m t hm ↦ ?_, trivial⟩
    · by_contra hlt
      have hw' := Match.word hm
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hw'
      obtain ⟨d, hd⟩ : ∃ d, m = (a ++ [x]).length + (d + 1) := ⟨m - (a ++ [x]).length - 1, by omega⟩
      rw [hd, List.take_length_add_append] at hw'
      conv at hw' => rw [h]; rw [List.take_succ_cons, ← h]
      exact not_word_of_forced hf ha (b := f.take d) (by simpa using hw')
    · have := hm.le_length
      simpa using this
  have hflat : [a ++ [x], a ++ [x]].flatten = a ++ [x, y] ++ f := by
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
    conv => lhs; rhs; rw [h]
    simp
  have hc : A.Complete (a ++ [x, y] ++ f) := complete_iff_exists_greedy.2 ⟨_, hg, hflat⟩
  have hb := hf a f hc
  rw [← hflat, hg.boundary_iff, Nat.add_zero] at hb
  obtain ⟨k, hk⟩ := hb
  rcases k with _ | _ | k <;> simp at hk
  omega

/-- When gap `0` of `x y` is forced, with `x ≠ y` over the two symbols `x` and `y`, an accepted word
that begins with `y` is `y^h`. -/
theorem eq_replicate_of_forced {x y : α} (hxy : x ≠ y) (h2 : ∀ c : α, c = x ∨ c = y)
    (hf : A.Forced [x, y] 0) {T : List α} (hw : A.Word (y :: T)) :
    y :: T = List.replicate (T.length + 1) y := by
  obtain ⟨h, i, he⟩ := eq_replicate_append_replicate h2 (y :: T) (by
    intro a b hab
    rcases eq_or_ne a [] with rfl | ha
    · exact hxy (List.head_eq_of_cons_eq hab).symm
    · exact not_word_of_forced hf ha (hab ▸ hw))
  have hlen := congrArg List.length he
  simp only [List.length_cons, List.length_append, List.length_replicate] at hlen
  cases i with
  | zero =>
    rw [he, List.replicate_zero, List.append_nil]
    congr 1
    omega
  | succ i =>
    exfalso
    cases h with
    | zero => exact hxy (List.head_eq_of_cons_eq he).symm
    | succ h =>
      have he' : (List.replicate (h + 1) y ++ List.replicate i x) ++ [x] = y :: T := by
        rw [he, List.append_assoc, ← List.replicate_succ']
      refine not_word_of_forced_of_wrap hf
        (a := List.replicate (h + 1) y ++ List.replicate i x) (by simp) he' ?_
      rw [he']
      exact hw

/-- The criterion for the origin `0` of a window `x y` with `x ≠ y`: `δ(q₀, x)` accepts, some word
`y^j` with `j ≥ 1` is accepted, and for the least such `j` no word `x y^l` with `1 ≤ l ≤ j` is
accepted. -/
def Criterion (A : Automaton α σ τ) (x y : α) : Prop :=
  A.Word [x] ∧ ∃ j, 1 ≤ j ∧ A.Word (List.replicate j y) ∧
    (∀ i, 1 ≤ i → i < j → ¬ A.Word (List.replicate i y)) ∧
    ∀ l, 1 ≤ l → l ≤ j → ¬ A.Word (x :: List.replicate l y)

/-- When the criterion holds the origin `0` of `x y` is refuted, for every automaton, by the input
`x y^j` of at most `n + 1` bytes. -/
theorem Criterion.refutes [Finite σ] {x y : α} (h : Criterion A x y) :
    ∃ j, Refutes A [x, y] 0 [] (List.replicate j y) ∧ j + 1 ≤ Nat.card σ := by
  obtain ⟨hx, j, hj, hy, hmin, hno⟩ := h
  obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  exact ⟨j, refutes_cons_replicate hx hy hno, least_replicate_le hy hmin⟩

/-- When gap `0` of `x y` is forced, with `x ≠ y` over the two symbols `x` and `y`, a refuting
occurrence gives the criterion. -/
theorem criterion_of_refutes {x y : α} (hxy : x ≠ y) (h2 : ∀ c : α, c = x ∨ c = y)
    (hf : A.Forced [x, y] 0) {u v : List α} (h : Refutes A [x, y] 0 u v) :
    Criterion A x y := by
  classical
  obtain ⟨hz, h1⟩ := (refutes_zero_iff_of_forced hf).1 h
  obtain ⟨t₀, t, n, hl₀, hl, -, -⟩ := exists_tokens_at_occurrence hz (hf u v hz) h1
  have hw₀ := Match.word hl₀.1
  have hw := Match.word hl.1
  have hnpos := hl.1.pos
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [List.take_succ_cons] at hw
  have hrep := eq_replicate_of_forced hxy h2 hf hw
  have hpre : List.replicate ((v.take k).length + 1) y <+: y :: v := by
    rw [← hrep]
    exact (List.prefix_cons_inj y).2 (List.take_prefix k v)
  have hex : ∃ j, 1 ≤ j ∧ A.Word (List.replicate j y) := ⟨_, by omega, hrep ▸ hw⟩
  refine ⟨hw₀, Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2,
    fun i h1 hlt hwi ↦ Nat.find_min hex hlt ⟨h1, hwi⟩, fun l hl1 hlj hwl ↦ ?_⟩
  have hjle : Nat.find hex ≤ (v.take k).length + 1 := Nat.find_min' hex ⟨by omega, hrep ▸ hw⟩
  have hpl : x :: List.replicate l y <+: x :: y :: v := by
    refine (List.prefix_cons_inj x).2 (List.IsPrefix.trans ?_ hpre)
    exact ⟨List.replicate ((v.take k).length + 1 - l) y,
      by rw [← List.replicate_add]; congr 1; omega⟩
  obtain ⟨t', hm⟩ := exists_match_of_word_prefix hwl hpl
  have := hl₀.2 _ _ hm
  simp only [List.length_cons, List.length_replicate] at this
  omega

/-- The case `x ≠ y` over two symbols: when gap `0` of `x y` is forced, the origin `0` is refuted
exactly when the criterion holds. -/
theorem refuted_zero_iff_criterion {x y : α} (hxy : x ≠ y) (h2 : ∀ c : α, c = x ∨ c = y)
    (hf : A.Forced [x, y] 0) :
    Refuted A [x, y] 0 ↔ Criterion A x y := by
  constructor
  · rintro ⟨u, v, h⟩
    exact criterion_of_refutes hxy h2 hf h
  · rintro ⟨hx, j, hj, hy, -, hno⟩
    obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    exact ⟨[], _, refutes_cons_replicate hx hy hno⟩

/-- The case `x ≠ y` over two symbols: the pair `(x y, 0)` is a certified split window exactly when
gap `0` is forced and the criterion fails. -/
theorem certifiedWindow_zero_iff_of_ne {x y : α} (hxy : x ≠ y) (h2 : ∀ c : α, c = x ∨ c = y) :
    A.CertifiedWindow [x, y] 0 ↔ A.Forced [x, y] 0 ∧ ¬ Criterion A x y := by
  constructor
  · intro h
    have hf := forced_zero_of_certifiedWindow h
    exact ⟨hf, fun hc ↦
      (certifiedWindow_iff_not_refuted.1 h).2 ((refuted_zero_iff_criterion hxy h2 hf).2 hc)⟩
  · rintro ⟨hf, hc⟩
    exact certifiedWindow_iff_not_refuted.2
      ⟨by simp, fun hr ↦ hc ((refuted_zero_iff_criterion hxy h2 hf).1 hr)⟩

/-! ### The origin `0` of `x x` -/

/-- The case `x = y`, over every alphabet: when gap `0` of `x x` is forced, a refuting occurrence
for the origin `0` exists exactly when `x` is accepted and `x x` is not. -/
theorem refuted_same_iff {x : α} (hf : A.Forced [x, x] 0) :
    Refuted A [x, x] 0 ↔ A.Word [x] ∧ ¬ A.Word [x, x] := by
  constructor
  · rintro ⟨u, v, h⟩
    obtain ⟨hz, h1⟩ := (refutes_zero_iff_of_forced hf).1 h
    obtain ⟨t₀, t, n, hl₀, -, -, -⟩ := exists_tokens_at_occurrence hz (hf u v hz) h1
    refine ⟨Match.word hl₀.1, fun hw ↦ ?_⟩
    obtain ⟨t', hm⟩ := exists_match_of_word_prefix hw (x := x :: x :: v) ⟨v, rfl⟩
    have := hl₀.2 _ _ hm
    simp at this
  · rintro ⟨hx, hno⟩
    refine ⟨[], [], refutes_cons_replicate (j := 0) hx hx fun l h1 h2 hw ↦ hno ?_⟩
    obtain rfl : l = 1 := by omega
    exact hw

/-- When `x` is accepted and `x x` is not, the input `x x` is scanned as `x` and `x`. -/
theorem complete_same {x : α} (hx : A.Word [x]) (hno : ¬ A.Word [x, x]) :
    A.Complete [x, x] ∧ A.Boundary [x, x] 1 :=
  complete_cons_replicate (j := 1) hx hx fun l h1 h2 hw ↦ hno (by
    obtain rfl : l = 1 := by omega
    exact hw)

/-- The case `x = y`, over every alphabet: the pair `(x x, 0)` is a certified split window exactly
when gap `0` is forced and either `x` is not accepted or `x x` is. -/
theorem certifiedWindow_same_iff {x : α} :
    A.CertifiedWindow [x, x] 0 ↔ A.Forced [x, x] 0 ∧ (¬ A.Word [x] ∨ A.Word [x, x]) := by
  constructor
  · intro h
    have hf := forced_zero_of_certifiedWindow h
    refine ⟨hf, ?_⟩
    by_contra hc
    rw [not_or, not_not] at hc
    exact (certifiedWindow_iff_not_refuted.1 h).2 ((refuted_same_iff hf).2 hc)
  · rintro ⟨hf, hc⟩
    refine certifiedWindow_iff_not_refuted.2 ⟨by simp, fun hr ↦ ?_⟩
    obtain ⟨hx, hno⟩ := (refuted_same_iff hf).1 hr
    exact hc.elim (fun h ↦ h hx) hno

/-! ### The bound `2n + 1` -/

/-- A state that a word leads to from a state `p` is reached from `p` by a word of at most `n - 1`
bytes. -/
theorem exists_short_run [Finite σ] {p r : σ} {w : List α} (h : A.run p w = some r) :
    ∃ w', A.run p w' = some r ∧ w'.length + 1 ≤ Nat.card σ := by
  classical
  have := Fintype.ofFinite σ
  obtain ⟨w', hw', hmin⟩ := exists_shortest_word (P := fun w ↦ A.run p w = some r) ⟨w, h⟩
  refine ⟨w', hw', ?_⟩
  by_contra hlt
  have hdef : ∀ i, ∃ q, A.run p (w'.take i) = some q := by
    intro i
    have h' := hw'
    rw [← List.take_append_drop i w'] at h'
    obtain ⟨q, hq, -⟩ := A.run_append_eq_some.1 h'
    exact ⟨q, hq⟩
  obtain ⟨i, j, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (w'.length + 1) ↦ (A.run p (w'.take i)).getD p)
    (by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]; omega)
  wlog hij : i < j generalizing i j
  · exact this j i hne.symm he.symm (lt_of_le_of_ne (not_lt.1 hij) hne.symm)
  obtain ⟨q₁, hq₁⟩ := hdef i
  obtain ⟨q₂, hq₂⟩ := hdef j
  simp only [hq₁, hq₂, Option.getD_some] at he
  subst he
  have hcut : A.run p (w'.take i ++ w'.drop j) = some r := by
    have h' := hw'
    rw [← List.take_append_drop j w'] at h'
    obtain ⟨q, hq, hrest⟩ := A.run_append_eq_some.1 h'
    rw [hq₂] at hq
    cases hq
    exact A.run_append_eq_some.2 ⟨_, hq₁, hrest⟩
  have := hmin _ hcut
  have hi := i.isLt
  have hj := j.isLt
  have hij' : i.val < j.val := hij
  rw [List.length_append, List.length_take, List.length_drop] at this
  omega

/-- The bytes after a non-empty part of an accepted word replaced by a shortest word to an accepting
state: at most `n - 1` bytes. -/
theorem exists_short_tail [Finite σ] {g b : List α} (hg : g ≠ []) (hw : A.Word (g ++ b)) :
    ∃ b', A.Word (g ++ b') ∧ b'.length + 1 ≤ Nat.card σ := by
  obtain ⟨-, qa, hqa, hacc⟩ := hw
  obtain ⟨r, hr, hb⟩ := A.run_append_eq_some.1 hqa
  obtain ⟨b', hb', hlen⟩ := exists_short_run hb
  exact ⟨b', ⟨by simp [hg], qa, A.run_append_eq_some.2 ⟨r, hr, hb'⟩, hacc⟩, hlen⟩

/-- The bytes before a non-empty part of an accepted word replaced by a shortest word to the same
state: at most `n - 1` bytes. -/
theorem exists_short_head [Finite σ] {a g : List α} (hg : g ≠ []) (hw : A.Word (a ++ g)) :
    ∃ a', A.Word (a' ++ g) ∧ a'.length + 1 ≤ Nat.card σ := by
  obtain ⟨-, qa, hqa, hacc⟩ := hw
  obtain ⟨r, hr, hb⟩ := A.run_append_eq_some.1 hqa
  obtain ⟨a', ha', hlen⟩ := exists_short_run hr
  exact ⟨a', ⟨by simp [hg], qa, A.run_append_eq_some.2 ⟨r, ha', hb⟩, hacc⟩, hlen⟩

/-- The non-empty bytes before a part of an accepted word replaced by a shortest non-empty word to
the same state, a word `u_q` of Lemma 7: at most `n` bytes. -/
theorem exists_short_nonempty_head [Finite σ] {a g : List α} (ha : a ≠ []) (hw : A.Word (a ++ g)) :
    ∃ a', a' ≠ [] ∧ A.Word (a' ++ g) ∧ a'.length ≤ Nat.card σ := by
  obtain ⟨-, qa, hqa, hacc⟩ := hw
  obtain ⟨r, hr, hb⟩ := A.run_append_eq_some.1 hqa
  obtain ⟨c, a, rfl⟩ := List.exists_cons_of_ne_nil ha
  obtain ⟨r₁, hr₁, hr⟩ := A.run_cons_eq_some.1 hr
  obtain ⟨a', ha', hlen⟩ := exists_short_run hr
  exact ⟨c :: a', by simp, ⟨by simp, qa,
    A.run_append_eq_some.2 ⟨r, A.run_cons_eq_some.2 ⟨r₁, hr₁, ha'⟩, hb⟩, hacc⟩, by simpa using hlen⟩

/-- The origin `1`, over every alphabet: an occurrence refutes it exactly when a token contains
`x y`, and that token with its bytes before `x` and after `y` replaced by shortest words is an input
of at most `2n` bytes that refutes it. -/
theorem exists_short_refutation_one [Finite σ] {x y : α} (h : Refuted A [x, y] 1) :
    ∃ u v : List α, Refutes A [x, y] 1 u v ∧ (u ++ [x, y] ++ v).length ≤ 2 * Nat.card σ := by
  obtain ⟨u, v, h⟩ := h
  obtain ⟨hz, hnb⟩ := refutes_one_iff.1 h
  have e : u ++ [x, y] ++ v = (u ++ [x]) ++ y :: v := by simp
  rw [e] at hz hnb
  obtain ⟨a, b, ha, -, hw, hs, -, -⟩ := exists_token_at hz
  rcases List.eq_nil_or_concat a with rfl | ⟨a', c, rfl⟩
  · rw [List.length_nil, Nat.sub_zero, List.length_append] at hs
    exact absurd hs hnb
  rw [List.concat_eq_append] at ha hw
  obtain ⟨d, hd⟩ := ha
  rw [← List.append_assoc] at hd
  have hc : c = x := by simpa using (List.append_inj' hd rfl).2
  subst c
  have hw' : A.Word (a' ++ ([x, y] ++ b)) := by simpa using hw
  obtain ⟨a'', hw'', hla⟩ := exists_short_head (by simp) hw'
  rw [← List.append_assoc] at hw''
  obtain ⟨b', hw₃, hlb⟩ := exists_short_tail (by simp) hw''
  refine ⟨a'', b', refutes_one_iff.2 ⟨Word.complete hw₃, ?_⟩, ?_⟩
  · rw [word_boundary_iff hw₃]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  · simp only [List.length_append, List.length_cons, List.length_nil]
    omega

/-- The origin `0` when gap `0` is forced: over two symbols when `x ≠ y`, and over every alphabet
when `x = y`, an input of at most `n + 1` bytes refutes the origin when one does: `x y^j`, or `x x`.
-/
theorem exists_short_refutation_of_forced [Finite σ] {x y : α} (h2 : x ≠ y → ∀ c : α, c = x ∨ c = y)
    (hf : A.Forced [x, y] 0) (h : Refuted A [x, y] 0) :
    ∃ u v : List α, Refutes A [x, y] 0 u v ∧ (u ++ [x, y] ++ v).length ≤ Nat.card σ + 1 := by
  rcases eq_or_ne x y with rfl | hxy
  · obtain ⟨hx, hno⟩ := (refuted_same_iff hf).1 h
    have : Nonempty σ := ⟨A.init⟩
    have := Nat.card_pos (α := σ)
    exact ⟨[], [],
      refutes_zero_iff.2
      ⟨(complete_same hx hno).1, Or.inr (complete_same hx hno).2⟩, by simp; omega⟩
  · obtain ⟨j, hj, hle⟩ := ((refuted_zero_iff_criterion hxy (h2 hxy) hf).1 h).refutes
    exact ⟨[], _, hj, by simp; omega⟩

/-- The origin `0` when gap `0` is not forced, over every alphabet: a token crosses gap `0` at some
occurrence, and an input of at most `2n + 1` bytes refutes the origin. If the token contains `y`,
the input is that token with its bytes before `x` and after `y` replaced by shortest words. If it
ends with `x`, the input is a prefix of `u_q x y v`, for `y v` a shortest accepted word that begins
with `y`. -/
theorem exists_short_refutation_of_not_forced [Finite σ] {x y : α} (hf : ¬ A.Forced [x, y] 0) :
    ∃ u v : List α, Refutes A [x, y] 0 u v ∧ (u ++ [x, y] ++ v).length ≤ 2 * Nat.card σ + 1 := by
  obtain ⟨u, v, hz, hnb⟩ : ∃ u v, A.Complete (u ++ [x, y] ++ v) ∧
    ¬ A.Boundary (u ++ [x, y] ++ v) u.length := by
    by_contra hno
    refine hf fun u v hz ↦ ?_
    by_contra hnb
    exact hno ⟨u, v, hz, hnb⟩
  have e : u ++ [x, y] ++ v = u ++ x :: y :: v := by simp
  have hz' := hz
  rw [e] at hz' hnb
  obtain ⟨a, b, -, hb, hw, hs, he, -⟩ := exists_token_at hz'
  have ha : a ≠ [] := by
    rintro rfl
    exact hnb (by simpa using hs)
  cases b with
  | cons c b =>
    -- the token contains `y`
    have hc : c = y := (List.cons_prefix_cons.1 hb).1
    subst c
    obtain ⟨a', ha', hw', hla⟩ := exists_short_nonempty_head ha hw
    have hw'' : A.Word (a' ++ [x, y] ++ b) := by simpa using hw'
    obtain ⟨b', hw₃, hlb⟩ := exists_short_tail (by simp) hw''
    have hapos := List.length_pos_iff.2 ha'
    refine ⟨a', b', refutes_zero_iff.2 ⟨Word.complete hw₃, Or.inl ?_⟩, ?_⟩
    · rw [word_boundary_iff hw₃]
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    · simp only [List.length_append, List.length_cons, List.length_nil]
      omega
  | nil =>
    -- the token ends with `x`, and a token that begins with `y` follows it
    rw [List.length_nil, Nat.add_zero, ← e] at he
    obtain ⟨n, t, hl, -, -⟩ := hz.exists_longestMatch_of_boundary he (by simp)
    rw [drop_occurrence u [x, y] v (c := 1) (by simp)] at hl
    have hwy := Match.word hl.1
    have hnpos := hl.1.pos
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hwy' : A.Word ([y] ++ v.take k) := by simpa [List.take_succ_cons] using hwy
    obtain ⟨w, hww, hlw⟩ := exists_short_tail (by simp) hwy'
    obtain ⟨a', ha', hw', hla⟩ := exists_short_nonempty_head ha hw
    have hapos := List.length_pos_iff.2 ha'
    have hpre : a' ++ [x] <+: a' ++ [x, y] ++ w := ⟨y :: w, by simp⟩
    obtain ⟨t₁, hm₁⟩ := exists_match_of_word_prefix hw' hpre
    rcases A.tok_cases (a' ++ [x, y] ++ w) with ⟨-, hno⟩ | ⟨m, t₂, hlm, -⟩
    · exact absurd hm₁ (hno _ _)
    have hm := hlm.2 _ _ hm₁
    rw [List.length_append, List.length_singleton] at hm
    rcases Nat.eq_or_lt_of_le hm with hm | hm
    · -- the scan commits `u_q x` and then `y v`
      have hdrop : (a' ++ [x, y] ++ w).drop m = [y] ++ w := by
        rw [← hm, show a' ++ [x, y] ++ w = (a' ++ [x]) ++ ([y] ++ w) by simp,
          ← List.length_singleton (a := x),
          ← List.length_append, List.drop_left]
      refine ⟨a', w, refutes_zero_iff.2 ⟨?_, Or.inl ?_⟩, ?_⟩
      · have hc := con_of_longestMatch hlm
        rw [hdrop, show A.con ([y] ++ w) = ([y] ++ w).length from Word.complete hww] at hc
        rw [Complete, hc]
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      · exact not_boundary_of_lt_longestMatch hlm hapos (by omega)
      · simp only [List.length_append, List.length_cons, List.length_nil]
        omega
    · -- a longer prefix is accepted: one token that contains `y` and begins before `x`
      have hwm := Match.word hlm.1
      obtain ⟨d, hd⟩ : ∃ d, m = (a' ++ [x, y]).length + d := ⟨m - (a'.length + 2), by simp; omega⟩
      rw [hd, List.take_length_add_append] at hwm
      refine ⟨a', w.take d, refutes_zero_iff.2 ⟨Word.complete hwm, Or.inl ?_⟩, ?_⟩
      · rw [word_boundary_iff hwm]
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      · simp only [List.length_append, List.length_cons, List.length_nil, List.length_take]
        omega

/-- The bound for a window `x y` of two bytes and either origin: over two symbols when `x ≠ y`, and
over every alphabet when `x = y`, if some completely tokenizable input has an occurrence at which
the token containing `y` does not begin at the origin, then some such input has at most `2n + 1`
bytes. -/
theorem exists_short_refutation [Finite σ] {x y : α} (h2 : x ≠ y → ∀ c : α, c = x ∨ c = y) {o : ℕ}
    (ho : o < 2) (h : Refuted A [x, y] o) :
    ∃ u v : List α, Refutes A [x, y] o u v ∧ (u ++ [x, y] ++ v).length ≤ 2 * Nat.card σ + 1 := by
  obtain rfl | rfl : o = 0 ∨ o = 1 := by omega
  · by_cases hf : A.Forced [x, y] 0
    · obtain ⟨u, v, hr, hlen⟩ := exists_short_refutation_of_forced h2 hf h
      exact ⟨u, v, hr, by omega⟩
    · exact exists_short_refutation_of_not_forced hf
  · obtain ⟨u, v, hr, hlen⟩ := exists_short_refutation_one h
    exact ⟨u, v, hr, by omega⟩

/-! ### The cycle family -/

/-- One block `x y^(n-1)` of the cycle, for `n = m + 2`. -/
def block (x y : α) (m : ℕ) : List α := x :: List.replicate (m + 1) y

/-- The word `(x y^(n-1))^i x`. -/
def token (x y : α) (m i : ℕ) : List α := (List.replicate i (block x y m)).flatten ++ [x]

/-- A block has `n` bytes. -/
@[simp] theorem length_block {x y : α} {m : ℕ} : (block x y m).length = m + 2 := by simp [block]

/-- The word `(x y^(n-1))^i x` has `i n + 1` bytes. -/
@[simp] theorem length_token {x y : α} {m : ℕ} (i : ℕ) :
    (token x y m i).length = i * (m + 2) + 1 := by
  simp [token, List.length_flatten]

section Cycle

variable [DecidableEq α]

/-- The token automaton of the family, for two bytes `x ≠ y` and `n = m + 2`: the states
`0, …, n - 1` lie on a cycle that reads `x y^(n-1)` from the root `0`, and the state `1` alone
accepts. -/
def cycle (x y : α) (m : ℕ) : Automaton α (Fin (m + 2)) Unit where
  step q c :=
    if c = x then (if q = 0 then some 1 else none) else if c = y then
      (if q = 0 then none else some (q + 1)) else none
  init := 0
  accept q := if q = 1 then some () else none

variable {x y : α} {m : ℕ}

/-- The automaton has exactly `n = m + 2` states. -/
theorem card_cycle : Nat.card (Fin (m + 2)) = m + 2 := Nat.card_fin _

/-- Only the root reads `x`, into the state `1`. -/
theorem cycle_step_x {q q' : Fin (m + 2)} (h : (cycle x y m).step q x = some q') :
    q = 0 ∧ q' = 1 := by
  by_cases hq : q = 0
  · simp only [cycle, ite_true, hq, Option.some.injEq] at h
    exact ⟨hq, h.symm⟩
  · simp [cycle, hq] at h

/-- A transition leads to the next state of the cycle, on `x` from the root and on `y` from every
other state. -/
theorem cycle_step {q q' : Fin (m + 2)} {c : α} (hxy : x ≠ y)
    (h : (cycle x y m).step q c = some q') :
    q' = q + 1 ∧ ((c = x ∧ q = 0) ∨ (c = y ∧ q ≠ 0)) := by
  by_cases hc : c = x
  · subst hc
    obtain ⟨rfl, rfl⟩ := cycle_step_x h
    exact ⟨by simp, Or.inl ⟨rfl, rfl⟩⟩
  · by_cases hc' : c = y
    · subst hc'
      by_cases hq : q = 0
      · simp [cycle, hc, hq] at h
      · simp only [cycle, hc, hq, ite_false, ite_true, Option.some.injEq] at h
        exact ⟨h.symm, Or.inr ⟨rfl, hq⟩⟩
    · simp [cycle, hc, hc'] at h

/-- Every state other than the root reads `y`. -/
theorem cycle_step_y (hxy : x ≠ y) {q : Fin (m + 2)} (hq : q ≠ 0) :
    (cycle x y m).step q y = some (q + 1) := by
  simp [cycle, hxy.symm, hq]

/-- The state `1` alone accepts. -/
theorem cycle_accepting {q : Fin (m + 2)} : (cycle x y m).Accepting q ↔ q = 1 := by
  by_cases hq : q = 1 <;> simp [Accepting, cycle, hq]

/-- The next state of the cycle, as a number. -/
theorem val_add_one (q : Fin (m + 2)) : (q + 1).val = (q.val + 1) % (m + 2) := by
  rw [Fin.val_add, Fin.val_one]

/-- Every transition moves one step along the cycle: a run of `l` bytes from the state `p` ends in
the state `p + l` modulo `n`. -/
theorem cycle_run_val (hxy : x ≠ y) {p q : Fin (m + 2)} {w : List α}
    (h : (cycle x y m).run p w = some q) :
    q.val = (p.val + w.length) % (m + 2) := by
  induction w generalizing p with
  | nil =>
    obtain rfl : p = q := by simpa using h
    simp [Nat.mod_eq_of_lt p.isLt]
  | cons c w ih =>
    obtain ⟨r, hr, hw⟩ := (cycle x y m).run_cons_eq_some.1 h
    rw [ih hw, (cycle_step hxy hr).1, val_add_one, Nat.mod_add_mod, List.length_cons]
    congr 1
    omega

/-- From a state other than the root, the cycle reads `y` until it returns to the root. -/
theorem cycle_run_replicate (hxy : x ≠ y) (k : ℕ) (q : Fin (m + 2)) (hq : 1 ≤ q.val)
    (hk : q.val + k ≤ m + 2) :
    ∃ q', (cycle x y m).run q (List.replicate k y) = some q' := by
  induction k generalizing q with
  | zero => exact ⟨q, rfl⟩
  | succ k ih =>
    have hq0 : q ≠ 0 := fun h ↦ by simp [h] at hq
    cases k with
    | zero => exact ⟨q + 1, (cycle x y m).run_cons_eq_some.2 ⟨_, cycle_step_y hxy hq0, rfl⟩⟩
    | succ k =>
      have hv : (q + 1).val = q.val + 1 := by rw [val_add_one, Nat.mod_eq_of_lt (by omega)]
      obtain ⟨q', hq'⟩ := ih (q + 1) (by omega) (by omega)
      exact ⟨q', (cycle x y m).run_cons_eq_some.2 ⟨_, cycle_step_y hxy hq0, hq'⟩⟩

/-- A word read from a state other than the root without passing the root is a power of `y`. -/
theorem eq_replicate_of_cycle_run (hxy : x ≠ y) {q q' : Fin (m + 2)} {w : List α}
    (h : (cycle x y m).run q w = some q') (hq : 1 ≤ q.val) (hw : q.val + w.length ≤ m + 2) :
    w = List.replicate w.length y := by
  induction w generalizing q with
  | nil => rfl
  | cons c w ih =>
    obtain ⟨r, hr, hrw⟩ := (cycle x y m).run_cons_eq_some.1 h
    have hq0 : q ≠ 0 := fun h ↦ by simp [h] at hq
    obtain ⟨rfl, ⟨-, h0⟩ | ⟨rfl, -⟩⟩ := cycle_step hxy hr
    · exact absurd h0 hq0
    · rw [List.length_cons, List.replicate_succ]
      congr 1
      cases w with
      | nil => rfl
      | cons d w =>
        rw [List.length_cons, List.length_cons] at hw
        have hv : (q + 1).val = q.val + 1 := by rw [val_add_one, Nat.mod_eq_of_lt (by omega)]
        exact ih hrw (by omega) (by rw [hv, List.length_cons]; omega)

/-- One block leads from the root around the cycle to the root. -/
theorem cycle_run_block (hxy : x ≠ y) : (cycle x y m).run 0 (block x y m) = some 0 := by
  have h1 : (cycle x y m).step 0 x = some 1 := by simp [cycle]
  obtain ⟨q', hq'⟩ :=
    cycle_run_replicate hxy (m + 1) (1 : Fin (m + 2)) (by simp) (by rw [Fin.val_one]; omega)
  have hv := cycle_run_val hxy hq'
  rw [Fin.val_one, List.length_replicate, show 1 + (m + 1) = m + 2 by omega, Nat.mod_self] at hv
  obtain rfl : q' = 0 := Fin.ext hv
  exact (cycle x y m).run_cons_eq_some.2 ⟨1, h1, hq'⟩

/-- Every power of the block leads from the root to the root. -/
theorem cycle_run_blocks (hxy : x ≠ y) (i : ℕ) :
    (cycle x y m).run 0 (List.replicate i (block x y m)).flatten = some 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [List.replicate_succ, List.flatten_cons]
    exact (cycle x y m).run_append_eq_some.2 ⟨0, cycle_run_block hxy, ih⟩

/-- The words `(x y^(n-1))^i x` are words of the token language. -/
theorem word_token (hxy : x ≠ y) (i : ℕ) : (cycle x y m).Word (token x y m i) := by
  refine ⟨by simp [token], 1, ?_, cycle_accepting.2 rfl⟩
  refine (cycle x y m).run_append_eq_some.2 ⟨0, cycle_run_blocks hxy i, ?_⟩
  exact (cycle x y m).run_cons_eq_some.2 ⟨1, by simp [cycle], rfl⟩

/-- A run of positive length from the state `1` back to the state `1` reads at least `n` bytes. -/
theorem le_length_of_cycle_run_one (hxy : x ≠ y) {w : List α} (hw : w ≠ [])
    (h : (cycle x y m).run 1 w = some 1) : m + 2 ≤ w.length := by
  have hv := cycle_run_val hxy h
  rw [Fin.val_one] at hv
  have hpos := List.length_pos_iff.2 hw
  by_contra hlt
  rcases Nat.lt_or_ge (1 + w.length) (m + 2) with h1 | h1
  · rw [Nat.mod_eq_of_lt h1] at hv
    omega
  · rw [show 1 + w.length = m + 2 by omega, Nat.mod_self] at hv
    omega

/-- The tokens are exactly the words `(x y^(n-1))^i x` with `i ≥ 0`. -/
theorem cycle_word_iff (hxy : x ≠ y) {f : List α} :
    (cycle x y m).Word f ↔ ∃ i, f = token x y m i := by
  constructor
  · rintro ⟨-, q, hq, hacc⟩
    obtain rfl := cycle_accepting.1 hacc
    replace hq : (cycle x y m).run 0 f = some 1 := hq
    clear hacc
    induction hn : f.length using Nat.strongRecOn generalizing f with
    | ind N ih =>
      cases f with
      | nil =>
        simp at hq
      | cons c f =>
        obtain ⟨r, hr, hf⟩ := (cycle x y m).run_cons_eq_some.1 hq
        obtain ⟨hr1, ⟨hc, -⟩ | ⟨-, h0⟩⟩ := cycle_step hxy hr
        swap
        · exact absurd rfl h0
        subst c
        rw [zero_add] at hr1
        subst hr1
        rcases eq_or_ne f [] with rfl | hne
        · exact ⟨0, rfl⟩
        · have hlen := le_length_of_cycle_run_one hxy hne hf
          have hsplit := hf
          rw [← List.take_append_drop (m + 1) f] at hsplit
          obtain ⟨r, hr, hrest⟩ := (cycle x y m).run_append_eq_some.1 hsplit
          have htl : (f.take (m + 1)).length = m + 1 := by rw [List.length_take]; omega
          have hv := cycle_run_val hxy hr
          rw [Fin.val_one, htl, show 1 + (m + 1) = m + 2 by omega, Nat.mod_self] at hv
          obtain rfl : r = 0 := Fin.ext hv
          have hy := eq_replicate_of_cycle_run hxy hr (by simp) (by rw [htl, Fin.val_one]; omega)
          rw [htl] at hy
          obtain ⟨i, hi⟩ := ih (f.drop (m + 1)).length
            (by rw [← hn, List.length_drop, List.length_cons]; omega)
            hrest rfl
          refine ⟨i + 1, ?_⟩
          rw [← List.take_append_drop (m + 1) f, hy, hi]
          simp [token, block, List.replicate_succ]
  · rintro ⟨i, rfl⟩
    exact word_token hxy i

/-- An accepted word that contains `x y` after its first byte has at least `2n + 1` bytes. -/
theorem le_length_of_cycle_word (hxy : x ≠ y) {a b : List α} (ha : a ≠ [])
    (hw : (cycle x y m).Word (a ++ [x, y] ++ b)) : 2 * (m + 2) + 1 ≤ (a ++ [x, y] ++ b).length := by
  obtain ⟨-, q, hq, hacc⟩ := hw
  obtain rfl := cycle_accepting.1 hacc
  replace hq : (cycle x y m).run 0 (a ++ ([x, y] ++ b)) = some 1 := by rwa [List.append_assoc] at hq
  obtain ⟨p, hp, hq⟩ := (cycle x y m).run_append_eq_some.1 hq
  obtain ⟨r, hr, hq⟩ := (cycle x y m).run_cons_eq_some.1 hq
  obtain ⟨rfl, rfl⟩ := cycle_step_x hr
  have hv := cycle_run_val hxy hp
  have hapos := List.length_pos_iff.2 ha
  have hal : m + 2 ≤ a.length := by
    by_contra hlt
    rw [Fin.val_zero, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at hv
    omega
  have hbl := le_length_of_cycle_run_one hxy (w := y :: b) (by simp) hq
  simp only [List.length_append, List.length_cons, List.length_nil] at hbl ⊢
  omega

/-- No accepted word begins with `y`. -/
theorem not_cycle_word_y (hxy : x ≠ y) (b : List α) : ¬ (cycle x y m).Word (y :: b) := by
  rintro ⟨-, q, hq, -⟩
  obtain ⟨r, hr, -⟩ := (cycle x y m).run_cons_eq_some.1 hq
  have hr' : (cycle x y m).step 0 y = some r := hr
  simp [cycle, hxy.symm] at hr'

/-- In a completely tokenizable input a `y` lies in the token of the `x` before it, so an input that
refutes the origin `0` of `x y` has at least `2n + 1` bytes. -/
theorem le_length_of_refutes (hxy : x ≠ y) {u v : List α} (h : Refutes (cycle x y m) [x, y] 0 u v) :
    2 * (m + 2) + 1 ≤ (u ++ [x, y] ++ v).length := by
  obtain ⟨hz, hno⟩ := h
  have e : u ++ [x, y] ++ v = (u ++ [x]) ++ y :: v := by simp
  have hz' := hz
  rw [e] at hz'
  obtain ⟨a, b, ha, hb, hw, hs, -, hnone⟩ := exists_token_at hz'
  rcases List.eq_nil_or_concat a with rfl | ⟨a', c, rfl⟩
  · exact absurd hw (not_cycle_word_y hxy b)
  rw [List.concat_eq_append] at ha hw hs hnone
  obtain ⟨d, hd⟩ := ha
  rw [← List.append_assoc] at hd
  obtain ⟨hda, hc⟩ := List.append_inj' hd rfl
  obtain rfl : c = x := by simpa using hc
  have hale := congrArg List.length hda
  have hble := hb.length_le
  rw [List.length_append] at hale
  rcases eq_or_ne a' [] with rfl | hne
  · exfalso
    apply hno
    rw [covers_occurrence_iff hz (by simp)]
    simp only [List.length_append, List.length_cons, List.length_nil,
      List.nil_append, ← e] at hs hnone ⊢
    refine ⟨by omega, by simpa using hs, fun g h0 h2 hbd ↦ ?_⟩
    have := hnone _ hbd
    omega
  · have hlen := le_length_of_cycle_word hxy hne (b := b) (by simpa using hw)
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢
    omega

/-- The token `(x y^(n-1))^2 x` refutes the origin `0` of `x y` at its occurrence at offset `n`. -/
theorem refutes_token_two (hxy : x ≠ y) :
    Refutes (cycle x y m) [x, y] 0 (block x y m) (List.replicate m y ++ [x]) := by
  have e : block x y m ++ [x, y] ++ (List.replicate m y ++ [x]) = token x y m 2 := by
    simp [token, block, List.replicate_succ]
  have hw := word_token (m := m) hxy 2
  refine refutes_zero_iff.2 ⟨e ▸ Word.complete hw, Or.inl ?_⟩
  rw [e, word_boundary_iff hw, length_block, length_token]
  omega

/-- The family attains the bound: a shortest completely tokenizable input with an occurrence of
`x y` at which the token containing `y` does not begin at gap `0` has `2n + 1` bytes, for
`n = m + 2` the number of states. -/
theorem isLeast_refuting (hxy : x ≠ y) (m : ℕ) :
    IsLeast {l | ∃ u v : List α, Refutes (cycle x y m) [x, y] 0 u v ∧ (u ++ [x, y] ++ v).length = l}
      (2 * (m + 2) + 1) := by
  constructor
  · refine ⟨block x y m, List.replicate m y ++ [x], refutes_token_two hxy, ?_⟩
    simp only [List.length_append, List.length_cons, List.length_nil,
      length_block, List.length_replicate]
    omega
  · rintro l ⟨u, v, h, rfl⟩
    exact le_length_of_refutes hxy h

end Cycle

/-! ### Instances -/

/-- A literal token set forces gap `0` of a window when no word of the set, read from one of its
inner offsets, agrees with the window as far as both reach. -/
theorem forced_zero_of_trie [DecidableEq α] {L : List (List α)} {W : List α} (hW : W ≠ [])
    (h : ∀ w ∈ L, ∀ d ∈ List.range w.length,
      (w.drop d).take W.length = W.take (w.drop d).length → d = 0) :
    (trie L).Forced W 0 :=
  fun u v hz ↦ trie_boundary_of_drop hz (drop_occurrence u W v (c := 0) (Nat.zero_le _)) hW h

/-- The token set `{0, 11}` over two symbols. -/
abbrev skipping : Automaton Bool (List Bool) (List Bool) := trie [[false], [true, true]]

/-- Over `{0, 11}` gap `0` of the window `01` is forced and the criterion holds with `j = 2`, so the
origin `0` is refuted and the pair `(01, 0)` is not a certified split window. The input `011` is
scanned as `0` and `11`. -/
theorem skipping_refuted :
    skipping.Forced [false, true] 0 ∧ Criterion skipping false true ∧
      Refuted skipping [false, true] 0 ∧
      ¬ skipping.CertifiedWindow [false, true] 0 ∧
      skipping.Complete [false, true, true] ∧ skipping.Covers [false, true, true] 1 1 := by
  have hf : skipping.Forced [false, true] 0 := forced_zero_of_trie (by decide) (by decide)
  have hc : Criterion skipping false true := by
    refine ⟨by decide, 2, by decide, by decide, fun i h1 h2 ↦ ?_, fun l h1 h2 ↦ ?_⟩
    · obtain rfl : i = 1 := by omega
      decide
    · obtain rfl | rfl : l = 1 ∨ l = 2 := by omega
      · decide
      · decide
  exact ⟨hf, hc, (refuted_zero_iff_criterion (by decide) (by decide) hf).2 hc,
    fun h ↦ ((certifiedWindow_zero_iff_of_ne (by decide)
      (by decide)).1 h).2 hc, by decide, by decide⟩

/-- The token set `{0, 01, 1}` over two symbols. -/
abbrev joining : Automaton Bool (List Bool) (List Bool) := trie [[false], [false, true], [true]]

/-- Over `{0, 01, 1}` gap `0` of the window `01` is forced and the criterion fails, the least `j`
being `1` with `01` accepted, so the origin `0` is not refuted and the pair `(01, 0)` is a certified
split window. -/
theorem joining_certified :
    joining.Forced [false, true] 0 ∧ ¬ Criterion joining false true ∧
      ¬ Refuted joining [false, true] 0 ∧
      joining.CertifiedWindow [false, true] 0 := by
  have hf : joining.Forced [false, true] 0 := forced_zero_of_trie (by decide) (by decide)
  have hc : ¬ Criterion joining false true := by
    rintro ⟨-, j, hj, -, hmin, hno⟩
    have h1 : j = 1 := by
      by_contra hne
      exact hmin 1 (Nat.le_refl 1) (by omega) (by decide)
    subst h1
    exact hno 1 (Nat.le_refl 1) (Nat.le_refl 1) (by decide)
  exact ⟨hf, hc, fun hr ↦ hc ((refuted_zero_iff_criterion (by decide) (by decide) hf).1 hr),
    (certifiedWindow_zero_iff_of_ne (by decide) (by decide)).2 ⟨hf, hc⟩⟩

/-- Over the token set `{0}` gap `0` of the window `00` is forced, `0` is accepted and `00` is not:
the origin `0` is refuted, by the input `00` scanned as `0` and `0`, and the pair `(00, 0)` is not a
certified split window. -/
theorem single_refuted :
    (trie [[false]]).Forced [false, false] 0 ∧ Refuted (trie [[false]]) [false, false] 0 ∧
      ¬ (trie [[false]]).CertifiedWindow [false, false] 0 ∧
        (trie [[false]]).Covers [false, false] 1 1 := by
  have hf : (trie [[false]]).Forced [false, false] 0 := forced_zero_of_trie (by decide) (by decide)
  refine ⟨hf, (refuted_same_iff hf).2 ⟨by decide, by decide⟩, fun h ↦ ?_, by decide⟩
  rcases (certifiedWindow_same_iff.1 h).2 with h | h
  · exact h (by decide)
  · exact absurd h (by decide)

/-- Over the token set `{001, 1}` gap `0` of the window `00` is forced and `0` is not accepted: the
pair `(00, 0)` is a certified split window, and a witnessed one. -/
theorem triple_certified :
    (trie [[false, false, true], [true]]).CertifiedWindow [false, false] 0 ∧
      (trie [[false, false, true], [true]]).Occurs [false, false] :=
  ⟨certifiedWindow_same_iff.2 ⟨forced_zero_of_trie (by decide) (by decide), Or.inl (by decide)⟩,
    [], [true], by decide⟩

/-- The cycle family at `n = 2` and at `n = 3` over two symbols: a shortest refuting input has `5`
and `7` bytes. -/
theorem cycle_small :
    IsLeast {l | ∃ u v : List Bool, Refutes (cycle false true 0) [false, true] 0 u v ∧
      (u ++ [false, true] ++ v).length = l} 5 ∧
    IsLeast {l | ∃ u v : List Bool, Refutes (cycle false true 1) [false, true] 0 u v ∧
      (u ++ [false, true] ++ v).length = l} 7 :=
  ⟨isLeast_refuting (by decide) 0, isLeast_refuting (by decide) 1⟩

/-- The same two inputs by evaluation: the tokens `01010` and `0110110` are completely tokenizable,
and the token that contains the `1` of the occurrence of `01` at offset `n` begins at offset `0`. -/
theorem cycle_small_scans :
    (cycle false true 0).Complete [false, true, false, true, false] ∧
      (cycle false true 0).Covers [false, true, false, true, false] 0 3 ∧
      (cycle false true 1).Complete [false, true, true, false, true, true, false] ∧
      (cycle false true 1).Covers [false, true, true, false, true, true, false] 0 4 := by
  decide

open SplitWindows.Examples in
/-- The criterion needs the two symbols. Over the token set `{a, bc}` with a third symbol, gap `0`
of the window `ab` is forced and the input `abc`, scanned as `a` and `bc`, refutes the origin `0`,
while no word `b^j` is accepted. -/
theorem three_symbols :
    (trie [[Sym.a], [Sym.b, Sym.c]]).Forced [Sym.a, Sym.b] 0 ∧
      Refutes (trie [[Sym.a], [Sym.b, Sym.c]]) [Sym.a, Sym.b] 0 [] [Sym.c] ∧
      (∀ j, ¬ (trie [[Sym.a], [Sym.b, Sym.c]]).Word (List.replicate j Sym.b)) ∧
      ¬ Criterion (trie [[Sym.a], [Sym.b, Sym.c]]) Sym.a Sym.b := by
  have hno : ∀ j, ¬ (trie [[Sym.a], [Sym.b, Sym.c]]).Word (List.replicate j Sym.b) := by
    intro j hw
    have hmem := (trie_word.1 hw).2
    rcases j with _ | _ | _ | j <;> simp [List.replicate_succ] at hmem
  exact ⟨forced_zero_of_trie (by decide) (by decide),
    refutes_zero_iff.2 ⟨by decide, Or.inr (by decide)⟩, hno,
    fun ⟨_, j, _, hw, _, _⟩ ↦ hno j hw⟩

end TwoBytes

end SplitWindows
