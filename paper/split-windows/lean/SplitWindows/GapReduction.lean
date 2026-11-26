module

public import Mathlib.Algebra.BigOperators.Fin
public import SplitWindows.Profile
public import SplitWindows.Reduction
public import SplitWindows.Scan

/-!
# The second reduction

The second reduction, behind Theorem 12 (Gap verdicts) and Corollary 7 (Long refutations): from the
intersection non-emptiness of complete DFAs over two letters to the verdicts of one gap of one
window. The file holds the general facts it and the constructions of Theorem 13 rest on (the scan
depends on the token language alone; a functional simulation preserves the token language; a word of
the token language is a completely tokenizable input of one token; the token that contains a byte of
a completely tokenizable input), the token automaton of the construction with its structural facts
and its token language, the function `λ`, the three observations, the verdicts of every gap of the
window `x^(m+1) #`, and the length of a shortest input at which gap `m` is a boundary. No complexity
class is formalized.
-/

@[expose] public section

namespace SplitPoints

namespace Automaton

universe u v w

variable {α : Type u} {σ : Type v} {τ : Type w} {A : Automaton α σ τ}

/-! ### The scan depends on the token language alone -/

/-- A prefix is a match exactly when it is a word of the token language. -/
theorem exists_match_iff {x : List α} {n : ℕ} :
    (∃ t, A.Match x n t) ↔ n ≤ x.length ∧ A.Word (x.take n) := by
  constructor
  · rintro ⟨t, h0, hn, qa, hrun, hacc⟩
    refine ⟨hn, fun h ↦ ?_, qa, hrun, t, hacc⟩
    have h2 : (x.take n).length = n := by rw [List.length_take]; omega
    rw [h, List.length_nil] at h2
    omega
  · rintro ⟨hn, hne, qa, hrun, t, hacc⟩
    refine ⟨t, ?_, hn, qa, hrun, hacc⟩
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp at hne
    · exact h

/-- The longest prefix that is a word is the token the scan emits. -/
theorem exists_longestMatch_of_word {x : List α} {n : ℕ} (hn : n ≤ x.length)
    (hw : A.Word (x.take n)) (hmax : ∀ k, k ≤ x.length → A.Word (x.take k) → k ≤ n) :
    ∃ t, A.LongestMatch x n t := by
  obtain ⟨t, ht⟩ := exists_match_iff.2 ⟨hn, hw⟩
  refine ⟨t, ht, fun k t' hk ↦ ?_⟩
  obtain ⟨hk1, hk2⟩ := exists_match_iff.1 ⟨t', hk⟩
  exact hmax k hk1 hk2

/-- Two automata with the same token language emit tokens of the same lengths on every input: a
token is the longest word of the token language that begins where it does. -/
theorem tok_lengths_congr {σ' : Type*} {τ' : Type*} {B : Automaton α σ' τ'}
    (h : ∀ f, A.Word f ↔ B.Word f) (x : List α) :
    (A.tok x).map Prod.snd = (B.tok x).map Prod.snd := by
  induction hlen : x.length using Nat.strongRecOn generalizing x with
  | _ len ih =>
    rcases A.tok_cases x with ⟨htok, hno⟩ | ⟨n, t, hl, htok⟩
    · have hB : B.tok x = [] := tok_of_no_match fun n t hm ↦ by
        obtain ⟨hn, hw⟩ := exists_match_iff.1 ⟨t, hm⟩
        obtain ⟨t', hm'⟩ := exists_match_iff.2 ⟨hn, (h _).2 hw⟩
        exact hno n t' hm'
      rw [htok, hB, List.map_nil, List.map_nil]
    · obtain ⟨hn, hw⟩ := exists_match_iff.1 ⟨t, hl.1⟩
      obtain ⟨t', hl'⟩ := exists_longestMatch_of_word (A := B) hn ((h _).1 hw) fun k hk hk2 ↦ by
        obtain ⟨s, hs⟩ := exists_match_iff.2 ⟨hk, (h _).2 hk2⟩
        exact hl.2 k s hs
      have hpos := hl.1.pos
      rw [htok, tok_of_longestMatch hl', List.map_cons, List.map_cons,
        ih (x.drop n).length (by rw [← hlen, List.length_drop]; omega) _ rfl]

section Congr

variable {σ' : Type*} {τ' : Type*} {B : Automaton α σ' τ'} (h : ∀ f, A.Word f ↔ B.Word f)
include h

/-- Automata with the same token language have the same cumulative sums of the emitted lengths. -/
theorem offs_congr (x : List α) (k : ℕ) : A.offs x k = B.offs x k := by
  simp only [offs, lens, List.map_take, tok_lengths_congr h x]

/-- Automata with the same token language have the same final committed offset on every input. -/
theorem con_congr (x : List α) : A.con x = B.con x := by
  simp only [con, lens, tok_lengths_congr h x]

/-- Automata with the same token language have the same completely tokenizable inputs. -/
theorem complete_congr (x : List α) : A.Complete x ↔ B.Complete x := by
  rw [Complete, Complete, con_congr h]

/-- Automata with the same token language have the same token boundaries. -/
theorem boundary_congr (x : List α) (i : ℕ) : A.Boundary x i ↔ B.Boundary x i := by
  simp only [Boundary, offs_congr h]

/-- Automata with the same token language have the same covering tokens. -/
theorem covers_congr (x : List α) (s p : ℕ) : A.Covers x s p ↔ B.Covers x s p := by
  simp only [Covers, offs_congr h]

/-- Automata with the same token language have the same windows that occur in a completely
tokenizable input. -/
theorem occurs_congr (W : List α) : A.Occurs W ↔ B.Occurs W := by
  simp only [Occurs, complete_congr h]

/-- Automata with the same token language have the same forced gaps. -/
theorem forced_congr (W : List α) (g : ℕ) : A.Forced W g ↔ B.Forced W g := by
  simp only [Forced, complete_congr h, boundary_congr h]

/-- Automata with the same token language have the same crossed gaps. -/
theorem crossed_congr (W : List α) (g : ℕ) : A.Crossed W g ↔ B.Crossed W g := by
  simp only [Crossed, complete_congr h, boundary_congr h]

/-- Automata with the same token language have the same open gaps. -/
theorem open_congr (W : List α) (g : ℕ) : A.Open W g ↔ B.Open W g := by
  simp only [Open, complete_congr h, boundary_congr h]

/-- Automata with the same token language have the same certified split windows. -/
theorem certifiedWindow_congr (W : List α) (o : ℕ) :
    A.CertifiedWindow W o ↔ B.CertifiedWindow W o := by
  simp only [CertifiedWindow, complete_congr h, covers_congr h]

/-- Automata with the same token language have the same witnessed certified split windows. -/
theorem witnessed_congr (W : List α) (o : ℕ) : A.Witnessed W o ↔ B.Witnessed W o := by
  rw [Witnessed, Witnessed, certifiedWindow_congr h, occurs_congr h]

end Congr

/-! ### A functional simulation preserves the token language -/

section Hom

variable {σ' : Type*} {B : Automaton α σ' τ} (φ : σ → σ')
  (hstep : ∀ p c, B.step (φ p) c = (A.step p c).map φ)
include hstep

/-- A map of states that commutes with the transitions commutes with the runs. -/
theorem run_hom (p : σ) (x : List α) : B.run (φ p) x = (A.run p x).map φ := by
  induction x generalizing p with
  | nil => rfl
  | cons a x ih =>
    rw [run_cons, run_cons, hstep]
    cases A.step p a with
    | none => rfl
    | some r => exact ih r

variable (hinit : B.init = φ A.init) (hacc : ∀ p, B.accept (φ p) = A.accept p)
include hinit hacc

/-- A map of states that commutes with the transitions and keeps the start and the accepting map
preserves the token language. -/
theorem word_hom (f : List α) : A.Word f ↔ B.Word f := by
  have hrun := run_hom φ hstep A.init f
  rw [← hinit] at hrun
  constructor
  · rintro ⟨hf, q, hq, t, ht⟩
    exact ⟨hf, φ q, by rw [hrun, hq]; rfl, t, by rw [hacc, ht]⟩
  · rintro ⟨hf, q', hq', t, ht⟩
    rw [hrun] at hq'
    cases hA : A.run A.init f with
    | none => rw [hA] at hq'; cases hq'
    | some q =>
      rw [hA] at hq'
      cases hq'
      exact ⟨hf, q, hA, t, by rw [← hacc, ht]⟩

/-- The image of a live state is live. -/
theorem Live.hom {p : σ} (hp : A.Live p) : B.Live (φ p) := by
  obtain ⟨⟨x, hx⟩, y, q, hy, t, ht⟩ := hp
  refine ⟨⟨x, ?_⟩, y, φ q, ?_, t, ?_⟩
  · rw [hinit, run_hom φ hstep, hx]
    rfl
  · rw [run_hom φ hstep, hy]
    rfl
  · rw [hacc, ht]

end Hom

/-! ### Boundaries after a boundary -/

/-- The boundaries of an input are `0` and, after its first token, the boundaries of the rest. -/
theorem boundary_iff_of_longestMatch {x : List α} {n : ℕ} {t : τ} (hl : A.LongestMatch x n t)
    (i : ℕ) :
    A.Boundary x i ↔ i = 0 ∨ ∃ j, i = n + j ∧ A.Boundary (x.drop n) j := by
  have hn : A.Boundary x n := ⟨1, by rw [offs_succ hl, offs_zero, Nat.add_zero]⟩
  constructor
  · rintro ⟨k, rfl⟩
    cases k with
    | zero => exact Or.inl (offs_zero x)
    | succ k => exact Or.inr ⟨_, offs_succ hl k, k, rfl⟩
  · rintro (rfl | ⟨j, rfl, hj⟩)
    · exact boundary_zero x
    · exact (boundary_drop_iff_add hn).1 hj

/-- A boundary other than `0` is the end of a token. -/
theorem Boundary.exists_token_ending {x : List α} {e : ℕ} (h : A.Boundary x e) (he : 0 < e) :
    ∃ s n t, A.Boundary x s ∧ A.LongestMatch (x.drop s) n t ∧ s + n = e := by
  obtain ⟨k, hk⟩ := h
  induction k with
  | zero =>
    rw [offs_zero] at hk
    omega
  | succ k ih =>
    rcases Nat.lt_or_ge (A.offs x k) (A.offs x (k + 1)) with hlt | hge
    · obtain ⟨n, t, hl, hn⟩ := exists_longestMatch_of_offs_lt hlt
      exact ⟨_, n, t, ⟨k, rfl⟩, hl, by omega⟩
    · have := offs_le_succ (A := A) x k
      exact ih (by omega)

/-- Two lists that each split at their first element outside a class split alike. -/
theorem append_cons_inj {P : α → Prop} {l₁ l₂ r₁ r₂ : List α} {a₁ a₂ : α} (h₁ : ∀ e ∈ l₁, P e)
    (h₂ : ∀ e ∈ l₂, P e) (ha₁ : ¬ P a₁) (ha₂ : ¬ P a₂) (h : l₁ ++ a₁ :: r₁ = l₂ ++ a₂ :: r₂) :
    l₁ = l₂ ∧ a₁ = a₂ ∧ r₁ = r₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil =>
      cases h
      exact ⟨rfl, rfl, rfl⟩
    | cons b l₂ =>
      cases h
      exact absurd (h₂ _ (by simp)) ha₁
  | cons b l₁ ih =>
    cases l₂ with
    | nil =>
      cases h
      exact absurd (h₁ _ (by simp)) ha₂
    | cons c l₂ =>
      rw [List.cons_append, List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      obtain ⟨rfl, rfl, rfl⟩ :=
        ih (fun e he ↦ h₁ e (by simp [he])) (fun e he ↦ h₂ e (by simp [he])) h
      exact ⟨rfl, rfl, rfl⟩

/-! ### One token, and the token that contains a byte -/

/-- A word of the token language is the token the scan emits on it. -/
theorem Word.longestMatch {f : List α} (hf : A.Word f) : ∃ t, A.LongestMatch f f.length t := by
  obtain ⟨hne, q, hq, t, ht⟩ := hf
  exact ⟨t, ⟨List.length_pos_iff.2 hne, Nat.le_refl _, q, by rwa [List.take_length], ht⟩,
    fun m t' hm ↦ hm.le_length⟩

/-- A word of the token language is a completely tokenizable input. -/
theorem Word.complete {f : List α} (hf : A.Word f) : A.Complete f := by
  obtain ⟨t, hl⟩ := hf.longestMatch
  rw [Complete, con_of_longestMatch hl, List.drop_length, con, tok_nil, lens_nil, Nat.add_zero]

/-- A word of the token language, as an input, has no token boundary strictly inside it. -/
theorem Word.not_boundary {f : List α} (hf : A.Word f) {c : ℕ} (hc : 0 < c) (hcf : c < f.length) :
    ¬ A.Boundary f c := by
  obtain ⟨t, hl⟩ := hf.longestMatch
  exact not_boundary_of_lt_longestMatch hl hc hcf

/-- A match is a word of the token language. -/
theorem Match.word {x : List α} {n : ℕ} {t : τ} (h : A.Match x n t) : A.Word (x.take n) :=
  (exists_match_iff.1 ⟨t, h⟩).2

/-- The token that contains a byte of a completely tokenizable input: it begins at a token boundary,
it is the longest match there, and it is a word of the token language. -/
theorem Complete.exists_token_at {u v : List α} {b : α} (hx : A.Complete (u ++ b :: v)) :
    ∃ (u₁ u₂ v₁ v₂ : List α) (t : τ), u = u₁ ++ u₂ ∧ v = v₁ ++ v₂ ∧
      A.Boundary (u ++ b :: v) u₁.length ∧
      A.Boundary (u ++ b :: v) (u.length + (v₁.length + 1)) ∧
      A.LongestMatch (u₂ ++ b :: v) (u₂.length + (v₁.length + 1)) t ∧ A.Word (u₂ ++ b :: v₁) := by
  have hlen : (u ++ b :: v).length = u.length + (v.length + 1) := by simp
  have hp : u.length < A.con (u ++ b :: v) := by
    rw [show A.con (u ++ b :: v) = (u ++ b :: v).length from hx, hlen]
    omega
  obtain ⟨s, hcov⟩ := exists_covers hp
  have hs := hcov.boundary
  have hsu := hcov.le
  obtain ⟨n, t, hl, hbn, -⟩ := hx.exists_longestMatch_of_boundary hs (by rw [hlen]; omega)
  have hpn : u.length < s + n := by
    by_contra hge
    exact hcov.not_boundary (i := s + n) (by have := hl.1.pos; omega) (by omega) hbn
  have hdrop : (u ++ b :: v).drop s = u.drop s ++ b :: v := List.drop_append_of_le_length hsu
  rw [hdrop] at hl
  have hnle := hl.1.le_length
  rw [List.length_append, List.length_drop, List.length_cons] at hnle
  have hk : (v.take (n - (u.length - s) - 1)).length = n - (u.length - s) - 1 := by
    rw [List.length_take]
    omega
  have hn : n = (u.drop s).length + ((v.take (n - (u.length - s) - 1)).length + 1) := by
    rw [hk, List.length_drop]
    omega
  refine ⟨u.take s, u.drop s, v.take (n - (u.length - s) - 1), v.drop (n - (u.length - s) - 1), t,
    (List.take_append_drop s u).symm, (List.take_append_drop _ v).symm, ?_, ?_, hn ▸ hl, ?_⟩
  · rwa [List.length_take, Nat.min_eq_left hsu]
  · rwa [show u.length + ((v.take (n - (u.length - s) - 1)).length + 1) = s + n by rw [hk]; omega]
  · have hw := hl.1.word
    rwa [hn, List.take_length_add_append, List.take_succ_cons, hk] at hw

/-- For a window of one byte, the pair `(W, 0)` is a certified split window exactly when gap `0` is
forced. -/
theorem certifiedWindow_singleton_iff {b : α} : A.CertifiedWindow [b] 0 ↔ A.Forced [b] 0 := by
  rw [certifiedWindow_iff_profile]
  constructor
  · exact fun h ↦ h.2.1
  · exact fun h ↦ ⟨Nat.one_pos, h, fun g h0 h1 ↦ by simp at h1; omega⟩

end Automaton

end SplitPoints

namespace SplitWindows

namespace Reduction

/-- The sources that share one table: source `i` is the complete deterministic automaton `(Q, δ)`
over the two letters with the start state `s i` and the single accepting state `r`. -/
def shared {Q : Type} {m : ℕ} (δ : Q → Bool → Q) (s : Fin m → Q) (r : Q) : Sources m where
  Q _ := Q
  δ _ := δ
  s := s
  F _ := {r}

/-- Over the sources that share a table, source `i` accepts the words that send `s i` to `r`. -/
theorem shared_acc {Q : Type} {m : ℕ} (δ : Q → Bool → Q) (s : Fin m → Q) (r : Q) (i : Fin m)
    (w : List Bool) :
    (shared δ s r).Acc i w ↔ w.foldl δ (s i) = r :=
  Iff.rfl

/-- Over the sources that share a table, the words every source accepts are those that send every
`s i` to `r`. -/
theorem shared_common {Q : Type} {m : ℕ} (δ : Q → Bool → Q) (s : Fin m → Q) (r : Q)
    (w : List Bool) :
    (shared δ s r).Common w ↔ ∀ i, w.foldl δ (s i) = r :=
  Iff.rfl

end Reduction

namespace GapReduction

open SplitPoints SplitPoints.Automaton Reduction

/-- The five symbols of the token automaton: the two source letters `0` and `1`, written `b false`
and `b true`, and `x`, `#` and `$`. -/
inductive Sym where
  /-- A source letter, `0` for `false` and `1` for `true`. -/
  | b (c : Bool)
  /-- The level letter `x`. -/
  | x
  /-- The letter `#` that ends the leading run. -/
  | hash
  /-- The closing letter `$`. -/
  | dollar
  deriving DecidableEq

/-- The states of the token automaton: the root, the level states `V 0` to `V m`, the state `U`, the
end state `D`, and a copy `C i q` of every state of every source. The paper numbers the level states
from one, so that its `V_d` is `V (d - 1)` here, reached from the root on `x^d`, and its source
`A_i` is source `i - 1` here. -/
inductive St {m : ℕ} (S : Sources m) where
  /-- The root `q₀`. -/
  | root
  /-- The level state reached on `x^(j+1)`. -/
  | V (j : Fin (m + 1))
  /-- The state `U` of the bottom tokens. -/
  | U
  /-- The end state `D`. -/
  | D
  /-- The copy `(i, q)` of the state `q` of source `i`. -/
  | C (i : Fin m) (q : S.Q i)

variable {m : ℕ} (S : Sources m)

/-- The target of `#` from a level state: `U` from the first, and from the level state `V (i + 1)`
the copy of the start state of source `i`. -/
def afterHash : Fin (m + 1) → St S
  | ⟨0, _⟩ => .U
  | ⟨i + 1, h⟩ => .C ⟨i, Nat.lt_of_succ_lt_succ h⟩ (S.s ⟨i, Nat.lt_of_succ_lt_succ h⟩)

open Classical in
/-- The transitions of the token automaton. An absent transition is `none`. -/
noncomputable def step : St S → Sym → Option (St S)
  | .root, .x => some (.V ⟨0, Nat.succ_pos m⟩)
  | .root, .b _ => none
  | .root, .hash => none
  | .root, .dollar => none
  | .V j, .x => if h : (j : ℕ) < m then some (.V ⟨j + 1, Nat.succ_lt_succ h⟩) else none
  | .V j, .hash => some (afterHash S j)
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
  | .C i q, .b c => some (.C i (S.δ i q c))
  | .C i q, .dollar => if q ∈ S.F i then none else some .D
  | .C _ _, .x => none
  | .C _ _, .hash => none

/-- The token automaton of the second reduction, with one token kind. The accepting states are the
first level state and `D`. -/
noncomputable def aut : Automaton Sym (St S) Unit where
  step := step S
  init := .root
  accept
    | .V j => if (j : ℕ) = 0 then some () else none
    | .D => some ()
    | .root => none
    | .U => none
    | .C _ _ => none

/-- The word `x^d # y $`. -/
def tester (d : ℕ) (y : List Bool) : List Sym :=
  List.replicate d Sym.x ++ Sym.hash :: (y.map Sym.b ++ [Sym.dollar])

/-- The window `x^(m+1) #`. -/
def window (m : ℕ) : List Sym := List.replicate (m + 1) Sym.x ++ [Sym.hash]

/-- The word `x^d # y $` is a token: `d = 1`, a bottom token, or `d = i + 2` with `y` rejected by
source `i`, a tester of that source. -/
def Tests (d : ℕ) (y : List Bool) : Prop := d = 1 ∨ ∃ i : Fin m, d = i + 2 ∧ ¬ S.Acc i y

open Classical in
/-- The function `λ`: the largest level `d ≤ m + 1` at which `x^d # y $` is a token. It is `1` when
every source accepts `y`, and otherwise `i + 2` for the last source `i` that rejects `y`. -/
noncomputable def lam (y : List Bool) : ℕ := Nat.findGreatest (fun d ↦ Tests S d y) (m + 1)

/-- The word `x^d # y $` has `d + |y| + 2` bytes. -/
@[simp] theorem length_tester (d : ℕ) (y : List Bool) : (tester d y).length = d + y.length + 2 := by
  simp [tester]
  omega

/-- The window `x^(m+1) #` has `m + 2` bytes. -/
@[simp] theorem length_window (m : ℕ) : (window m).length = m + 2 := by
  simp [window]

/-- The window followed by `y $ v` is the word `x^(m+1) # y $` followed by `v`. -/
theorem window_append (m : ℕ) (y : List Bool) (v : List Sym) :
    window m ++ (y.map Sym.b ++ Sym.dollar :: v) = tester (m + 1) y ++ v := by
  simp [window, tester]

/-! ### The structural facts -/

/-- Nothing enters the root. -/
theorem step_ne_root {p p' : St S} {c : Sym} (h : (aut S).step p c = some p') : p' ≠ .root := by
  rintro rfl
  cases p <;> cases c <;>
    simp only [aut, Fin.val_eq_zero_iff, step, reduceCtorEq, Fin.zero_eta, Option.some.injEq,
      Option.dite_none_right_eq_some, exists_false, Option.ite_none_left_eq_some, and_false] at h
  case V.hash j =>
    obtain ⟨j, hj⟩ := j
    cases j <;> simp [afterHash] at h

/-- The root does not accept. -/
theorem not_accepting_root : ¬ (aut S).Accepting .root := by
  rintro ⟨t, ht⟩
  cases ht

/-- The accepting states are the first level state and `D`. -/
theorem accepting_iff {q : St S} : (aut S).Accepting q ↔ q = .V ⟨0, Nat.succ_pos m⟩ ∨ q = .D := by
  constructor
  · rintro ⟨t, ht⟩
    cases q with
    | V j =>
      by_cases hj : (j : ℕ) = 0
      · exact Or.inl (congrArg St.V (Fin.ext hj))
      · have ht' : (if (j : ℕ) = 0 then some () else none) = some t := ht
        simp [hj] at ht'
    | D => exact Or.inr rfl
    | root => cases ht
    | U => cases ht
    | C i q => cases ht
  · rintro (rfl | rfl) <;> exact ⟨(), rfl⟩

/-- The root is not re-entrant, since no transition targets it. -/
theorem not_reEntrant : ¬ (aut S).ReEntrant := by
  intro h
  obtain ⟨q, a, -, hstep, -⟩ := reEntrant_iff_incoming.1 h
  exact step_ne_root S hstep rfl

/-- The states of the token automaton, sorted by kind: the root, `U` and `D`, the level states, and
the source copies. -/
def stEquiv : St S ≃ (Fin 3 ⊕ Fin (m + 1)) ⊕ (Σ i, S.Q i) where
  toFun
    | .root => .inl (.inl 0)
    | .U => .inl (.inl 1)
    | .D => .inl (.inl 2)
    | .V j => .inl (.inr j)
    | .C i q => .inr ⟨i, q⟩
  invFun
    | .inl (.inl 0) => .root
    | .inl (.inl 1) => .U
    | .inl (.inl 2) => .D
    | .inl (.inr j) => .V j
    | .inr ⟨i, q⟩ => .C i q
  left_inv := by rintro (_ | j | _ | _ | ⟨i, q⟩) <;> rfl
  right_inv := by
    rintro ((j | j) | ⟨i, q⟩)
    · fin_cases j <;> rfl
    · rfl
    · rfl

/-- The states of the token automaton form a finite type when every source has finitely many states.
-/
instance [∀ i, Finite (S.Q i)] : Finite (St S) := Finite.of_equiv _ (stEquiv S).symm

/-- The construction has `Σ |Q_i| + m + 4` states. -/
theorem card_st [∀ i, Finite (S.Q i)] : Nat.card (St S) = ∑ i, Nat.card (S.Q i) + m + 4 := by
  rw [Nat.card_congr (stEquiv S), Nat.card_sum, Nat.card_sum, Nat.card_sigma]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
  omega

/-! ### Runs -/

/-- A transition is a run over one byte. -/
theorem run_single {p p' : St S} {c : Sym} (h : (aut S).step p c = some p') :
    (aut S).run p [c] = some p' :=
  (aut S).run_cons_eq_some.2 ⟨p', h, rfl⟩

/-- From the level state `V j`, the run over `x^n` with `j + n ≤ m` ends in `V (j + n)`. -/
theorem run_V_x (j : Fin (m + 1)) (n : ℕ) (h : j + n ≤ m) :
    (aut S).run (.V j) (List.replicate n Sym.x) = some (.V ⟨j + n, Nat.lt_succ_of_le h⟩) := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    have hj : (j : ℕ) < m := by omega
    rw [List.replicate_succ, run_cons_eq_some]
    refine ⟨.V ⟨j + 1, Nat.succ_lt_succ hj⟩, by simp [aut, step, hj], ?_⟩
    rw [ih ⟨j + 1, Nat.succ_lt_succ hj⟩ (by simp only; omega)]
    simp only [Option.some.injEq, St.V.injEq, Fin.mk.injEq]
    omega

/-- From the root, the run over `x^(n+1)` with `n ≤ m` ends in `V n`. -/
theorem run_root_x (n : ℕ) (h : n ≤ m) :
    (aut S).run .root (List.replicate (n + 1) Sym.x) = some (.V ⟨n, Nat.lt_succ_of_le h⟩) := by
  rw [List.replicate_succ, run_cons_eq_some]
  refine ⟨_, rfl, ?_⟩
  rw [run_V_x S _ n (by simpa using h)]
  simp

/-- The state `U` loops on every word of source letters. -/
theorem run_U_b (y : List Bool) : (aut S).run .U (y.map Sym.b) = some .U := by
  induction y with
  | nil => rfl
  | cons c y ih => exact (aut S).run_cons_eq_some.2 ⟨_, rfl, ih⟩

/-- From the copy `C i q`, the run over a word `y` of source letters ends in the copy of the state
source `i` reaches from `q` on `y`. -/
theorem run_C_b (i : Fin m) (q : S.Q i) (y : List Bool) :
    (aut S).run (.C i q) (y.map Sym.b) = some (.C i (S.srun i q y)) := by
  induction y generalizing q with
  | nil => rfl
  | cons c y ih => exact (aut S).run_cons_eq_some.2 ⟨_, rfl, ih _⟩

/-- A level state at or below `V (i + 1)` reaches the copy of source `i` at the state the source
reaches on `y`, reading the rest of the leading run, then `# y`. -/
theorem run_V_C (j : Fin (m + 1)) (n : ℕ) (i : Fin m) (h : j + n = i + 1) (y : List Bool) :
    (aut S).run (.V j) (List.replicate n Sym.x ++ Sym.hash :: y.map Sym.b) =
      some (.C i (S.srun i (S.s i) y)) := by
  have hi := i.isLt
  rw [run_append_eq_some]
  refine ⟨_, run_V_x S j n (by omega),
    (aut S).run_cons_eq_some.2 ⟨.C i (S.s i), ?_, run_C_b S i _ y⟩⟩
  have e : (⟨j + n, Nat.lt_succ_of_le (by omega)⟩ : Fin (m + 1)) =
    ⟨i + 1, Nat.succ_lt_succ hi⟩ := by
    simp only [Fin.mk.injEq]
    omega
  rw [e]
  rfl

/-- From the root, the run over `x^(i+2) # y` ends in the copy of the state source `i` reaches from
its start state on `y`. -/
theorem run_root_C (i : Fin m) (y : List Bool) :
    (aut S).run .root (List.replicate (i + 2) Sym.x ++ Sym.hash :: y.map Sym.b) =
      some (.C i (S.srun i (S.s i) y)) := by
  rw [List.replicate_succ, List.cons_append, run_cons_eq_some]
  exact ⟨_, rfl, run_V_C S _ (i + 1) i (by simp) y⟩

/-- What the word read says about the state the root reaches. -/
def Shape (w : List Sym) : St S → Prop
  | .root => w = []
  | .V j => w = List.replicate (j + 1) Sym.x
  | .U => ∃ y : List Bool, w = List.replicate 1 Sym.x ++ Sym.hash :: y.map Sym.b
  | .C i q =>
    ∃ y : List Bool, w =
      List.replicate (i + 2) Sym.x ++ Sym.hash :: y.map Sym.b ∧ S.srun i (S.s i) y = q
  | .D => ∃ d y, w = tester d y ∧ Tests S d y

/-- Every state the root reaches has the shape that the word read gives it. -/
theorem shape_of_run {w : List Sym} {q : St S} (h : (aut S).run .root w = some q) :
    Shape S w q := by
  induction w using List.reverseRecOn generalizing q with
  | nil =>
    cases h
    rfl
  | append_singleton w c ih =>
    obtain ⟨p, hp, hlast⟩ := (aut S).run_append_eq_some.1 h
    obtain ⟨q', hstep, hq'⟩ := (aut S).run_cons_eq_some.1 hlast
    cases hq'
    have hsh := ih hp
    cases p with
    | root =>
      cases c <;>
        simp only [aut, Fin.val_eq_zero_iff, step, reduceCtorEq,
          Fin.zero_eta, Option.some.injEq] at hstep
      subst hstep
      cases hsh
      rfl
    | V j =>
      have hV : w = List.replicate (j + 1) Sym.x := hsh
      subst hV
      cases c with
      | b c => simp [aut, step] at hstep
      | dollar => simp [aut, step] at hstep
      | x =>
        by_cases hj : (j : ℕ) < m
        · simp only [aut, Fin.val_eq_zero_iff, step, hj, ↓reduceDIte, Option.some.injEq] at hstep
          subst hstep
          exact (List.replicate_succ' ..).symm
        · simp [aut, step, hj] at hstep
      | hash =>
        have hq : afterHash S j = q := by simpa [aut, step] using hstep
        subst hq
        obtain ⟨j, hj⟩ := j
        cases j with
        | zero => exact ⟨[], rfl⟩
        | succ j => exact ⟨[], rfl, rfl⟩
    | U =>
      obtain ⟨y, rfl⟩ := hsh
      cases c with
      | x => simp [aut, step] at hstep
      | hash => simp [aut, step] at hstep
      | b c =>
        have hq : St.U = q := by simpa [aut, step] using hstep
        subst hq
        exact ⟨y ++ [c], by simp⟩
      | dollar =>
        have hq : St.D = q := by simpa [aut, step] using hstep
        subst hq
        exact ⟨1, y, by simp [tester], Or.inl rfl⟩
    | D => cases c <;> simp [aut, step] at hstep
    | C i p =>
      obtain ⟨y, rfl, rfl⟩ := hsh
      cases c with
      | x => simp [aut, step] at hstep
      | hash => simp [aut, step] at hstep
      | b c =>
        have hq : St.C i (S.δ i (S.srun i (S.s i) y) c) = q := by simpa [aut, step] using hstep
        subst hq
        exact ⟨y ++ [c], by simp, by simp [Sources.srun]⟩
      | dollar =>
        by_cases hF : S.srun i (S.s i) y ∈ S.F i
        · simp [aut, step, hF] at hstep
        · have hq : St.D = q := by simpa [aut, step, hF] using hstep
          subst hq
          exact ⟨i + 2, y, by simp [tester], Or.inr ⟨i, rfl, hF⟩⟩

/-! ### The token language -/

/-- The word `x # y $` is a token for every `y`. -/
theorem tests_one (y : List Bool) : Tests S 1 y := Or.inl rfl

/-- A level `d` at which `x^d # y $` is a token satisfies `1 ≤ d ≤ m + 1`. -/
theorem Tests.bounds {d : ℕ} {y : List Bool} (h : Tests S d y) : 1 ≤ d ∧ d ≤ m + 1 := by
  rcases h with rfl | ⟨i, rfl, -⟩
  · omega
  · have := i.isLt
    omega

/-- When `x^d # y $` is a token, the run from the root over it ends in `D`. -/
theorem run_tester {d : ℕ} {y : List Bool} (h : Tests S d y) :
    (aut S).run .root (tester d y) = some .D := by
  rcases h with rfl | ⟨i, rfl, hacc⟩
  · refine (aut S).run_cons_eq_some.2 ⟨_, rfl, (aut S).run_cons_eq_some.2 ⟨.U, rfl, ?_⟩⟩
    exact (aut S).run_append_eq_some.2 ⟨_, run_U_b S y, rfl⟩
  · have e : tester (i + 2) y =
      (List.replicate (i + 2) Sym.x ++ Sym.hash :: y.map Sym.b) ++ [Sym.dollar] := by
      simp [tester]
    rw [e]
    refine (aut S).run_append_eq_some.2 ⟨_, run_root_C S i y, run_single S ?_⟩
    have hacc' : S.srun i (S.s i) y ∉ S.F i := hacc
    simp [aut, step, hacc']

/-- The token language: the single byte `x`, the words `x # y $`, and the words `x^(i+2) # y $` with
`y` rejected by source `i`. -/
theorem word_iff {f : List Sym} :
    (aut S).Word f ↔ f = [Sym.x] ∨ ∃ d y, f = tester d y ∧ Tests S d y := by
  constructor
  · rintro ⟨-, q, hrun, hacc⟩
    have hsh := shape_of_run S hrun
    rcases (accepting_iff S).1 hacc with rfl | rfl
    · exact Or.inl hsh
    · exact Or.inr hsh
  · rintro (rfl | ⟨d, y, rfl, ht⟩)
    · exact ⟨by simp, _, rfl, (accepting_iff S).2 (Or.inl rfl)⟩
    · exact ⟨by simp [tester], _, run_tester S ht, (accepting_iff S).2 (Or.inr rfl)⟩

/-- The token language with the three kinds of token written out. -/
theorem word_iff_explicit {f : List Sym} :
    (aut S).Word f ↔
      f = [Sym.x] ∨ (∃ y : List Bool, f = [Sym.x, Sym.hash] ++ y.map Sym.b ++ [Sym.dollar]) ∨
      ∃ (i : Fin m) (y : List Bool),
        f = List.replicate (i + 2) Sym.x ++ [Sym.hash] ++ y.map Sym.b ++
          [Sym.dollar] ∧ ¬ S.Acc i y := by
  rw [word_iff]
  constructor
  · rintro (h | ⟨d, y, rfl, rfl | ⟨i, rfl, hacc⟩⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨y, by simp [tester]⟩)
    · exact Or.inr (Or.inr ⟨i, y, by simp [tester], hacc⟩)
  · rintro (h | ⟨y, rfl⟩ | ⟨i, y, rfl, hacc⟩)
    · exact Or.inl h
    · exact Or.inr ⟨1, y, by simp [tester], Or.inl rfl⟩
    · exact Or.inr ⟨i + 2, y, by simp [tester], Or.inr ⟨i, rfl, hacc⟩⟩

/-- A word `x^d # y $ t` determines `d`, `y` and `t`. -/
theorem tester_append_inj {d d' : ℕ} {y y' : List Bool} {t t' : List Sym}
    (h : tester d y ++ t = tester d' y' ++ t') : d = d' ∧ y = y' ∧ t = t' := by
  simp only [tester, List.append_assoc, List.cons_append, List.nil_append] at h
  obtain ⟨h1, -, h2⟩ := append_cons_inj (P := fun e ↦ e = Sym.x)
    (fun e he ↦ List.eq_of_mem_replicate he)
    (fun e he ↦ List.eq_of_mem_replicate he) (by simp) (by simp) h
  have hb : ∀ z : List Bool, ∀ e ∈ z.map Sym.b, e ≠ Sym.dollar := fun z e he ↦ by
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 he
    simp
  obtain ⟨h3, -, h4⟩ :=
    append_cons_inj (P := fun e ↦ e ≠ Sym.dollar) (hb y) (hb y') (by simp) (by simp) h2
  have hd : d = d' := by simpa using congrArg List.length h1
  exact ⟨hd, List.map_injective_iff.2 (fun _ _ hc ↦ Sym.b.inj hc) h3, h4⟩

/-- A token that is a prefix of `x^d # y $ …` is the single `x` or the whole `x^d # y $`. -/
theorem word_prefix_tester {f rest : List Sym} {d : ℕ} {y : List Bool} (hf : (aut S).Word f)
    (hp : f <+: tester d y ++ rest) : f = [Sym.x] ∨ (f = tester d y ∧ Tests S d y) := by
  rcases (word_iff S).1 hf with rfl | ⟨d', y', rfl, ht⟩
  · exact Or.inl rfl
  · obtain ⟨t, ht'⟩ := hp
    obtain ⟨rfl, rfl, -⟩ := tester_append_inj ht'
    exact Or.inr ⟨rfl, ht⟩

/-! ### The second observation: the scan descends the levels -/

/-- At `x^d # y $ …` the scan commits the whole `x^d # y $` when it is a token. -/
theorem longest_tester {d : ℕ} {y : List Bool} (rest : List Sym) (ht : Tests S d y) :
    (aut S).LongestMatch (tester d y ++ rest) (d + y.length + 2) () := by
  obtain ⟨⟨⟩, h⟩ := exists_longestMatch_of_word (A := aut S) (x := tester d y ++ rest)
    (n := d + y.length + 2) (by simp)
    (by rw [← length_tester, List.take_left]; exact (word_iff S).2 (Or.inr ⟨d, y, rfl, ht⟩))
    (fun k hk hw ↦ by
      have hlen : ((tester d y ++ rest).take k).length = k := by
        rw [List.length_take, Nat.min_eq_left hk]
      rcases word_prefix_tester S hw (List.take_prefix _ _) with h | ⟨h, -⟩
      · rw [h] at hlen
        simp at hlen
        omega
      · rw [h, length_tester] at hlen
        omega)
  exact h

/-- At `x^d # y $ …` the scan commits the single `x` when `x^d # y $` is not a token. -/
theorem longest_x {d : ℕ} {y : List Bool} (rest : List Sym) (hd : 1 ≤ d) (ht : ¬ Tests S d y) :
    (aut S).LongestMatch (tester d y ++ rest) 1 () := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  obtain ⟨⟨⟩, h⟩ := exists_longestMatch_of_word (A := aut S)
    (x := tester (e + 1) y ++ rest) (n := 1)
    (by simp; omega) (by simpa [tester, List.replicate_succ] using (word_iff S).2 (Or.inl rfl))
    (fun k hk hw ↦ by
      have hlen : ((tester (e + 1) y ++ rest).take k).length = k := by
        rw [List.length_take, Nat.min_eq_left hk]
      rcases word_prefix_tester S hw (List.take_prefix _ _) with h | ⟨-, h⟩
      · rw [h] at hlen
        simp at hlen
        omega
      · exact absurd h ht)
  exact h

/-- When `x^d # y $` is a token, the boundaries of `x^d # y $ rest` up to the end of that token are
`0` and the end `d + |y| + 2`. -/
theorem boundary_of_tests {d : ℕ} {y : List Bool} (rest : List Sym) (ht : Tests S d y) {i : ℕ}
    (hi : i ≤ d + y.length + 2) :
    (aut S).Boundary (tester d y ++ rest) i ↔ i = 0 ∨ i = d + y.length + 2 := by
  rw [boundary_iff_of_longestMatch (longest_tester S rest ht)]
  constructor
  · rintro (h | ⟨j, h, -⟩)
    · exact Or.inl h
    · exact Or.inr (by omega)
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr ⟨0, h, boundary_zero _⟩

open Classical in
/-- The second observation, by induction on the level: in `x^d # y $ …` with `1 ≤ d`, the boundaries
up to the closing `$` are the offsets before the token of the largest level at most `d`, and the
offset after the `$`. -/
theorem boundary_tester (y : List Bool) (rest : List Sym) (e : ℕ) (i : ℕ)
    (hi : i ≤ e + 1 + y.length + 2) :
    (aut S).Boundary (tester (e + 1) y ++ rest) i ↔
      i + Nat.findGreatest (fun d ↦ Tests S d y) (e + 1) ≤ e + 1 ∨ i = e + 1 + y.length + 2 := by
  induction e generalizing i with
  | zero =>
    rw [boundary_of_tests S rest (tests_one S y) hi,
      Nat.findGreatest_succ, ite_eq_left (tests_one S y)]
    omega
  | succ e ih =>
    by_cases ht : Tests S (e + 1 + 1) y
    · rw [boundary_of_tests S rest ht hi, Nat.findGreatest_succ, ite_eq_left ht]
      omega
    · have hle := Nat.findGreatest_le (P := fun d ↦ Tests S d y) (e + 1)
      have hdrop : (tester (e + 1 + 1) y ++ rest).drop 1 = tester (e + 1) y ++ rest := by
        simp [tester, List.replicate_succ]
      rw [boundary_iff_of_longestMatch (longest_x S rest (by omega) ht), hdrop,
        Nat.findGreatest_succ, ite_eq_right ht]
      constructor
      · rintro (h | ⟨j, rfl, hj⟩)
        · omega
        · rw [ih j (by omega)] at hj
          omega
      · intro h
        rcases Nat.eq_zero_or_pos i with h0 | h0
        · exact Or.inl h0
        · exact Or.inr ⟨i - 1, by omega, (ih (i - 1) (by omega)).2 (by omega)⟩

/-- When `x^d # y $` is a token, the scan of `x^d # y $ rest` emits it as one token and goes on with
the scan of `rest`. -/
theorem tok_of_tests {d : ℕ} {y : List Bool} (rest : List Sym) (ht : Tests S d y) :
    (aut S).tok (tester d y ++ rest) = ((), d + y.length + 2) :: (aut S).tok rest := by
  rw [tok_of_longestMatch (longest_tester S rest ht), ← length_tester, List.drop_left]

open Classical in
/-- The second observation as a token sequence: at `x^d # y $ …` with `1 ≤ d` the scan commits
single bytes `x` down to the largest level at most `d` at which `x^… # y $` is a token, commits that
token, and goes on after the `$`. -/
theorem tok_tester (y : List Bool) (rest : List Sym) (e : ℕ) :
    (aut S).tok (tester (e + 1) y ++ rest) =
      List.replicate (e + 1 - Nat.findGreatest (fun d ↦ Tests S d y) (e + 1)) ((), 1) ++
        ((), Nat.findGreatest (fun d ↦ Tests S d y) (e + 1) +
          y.length + 2) :: (aut S).tok rest := by
  induction e with
  | zero =>
    rw [tok_of_tests S rest (tests_one S y), Nat.findGreatest_succ, ite_eq_left (tests_one S y)]
    rfl
  | succ e ih =>
    by_cases ht : Tests S (e + 1 + 1) y
    · rw [tok_of_tests S rest ht, Nat.findGreatest_succ, ite_eq_left ht, Nat.sub_self]
      rfl
    · have hle := Nat.findGreatest_le (P := fun d ↦ Tests S d y) (e + 1)
      have hdrop : (tester (e + 1 + 1) y ++ rest).drop 1 = tester (e + 1) y ++ rest := by
        simp [tester, List.replicate_succ]
      have hfg : Nat.findGreatest (fun d ↦ Tests S d y) (e + 1 + 1) =
          Nat.findGreatest (fun d ↦ Tests S d y) (e + 1) := by
        rw [Nat.findGreatest_succ, ite_eq_right ht]
      rw [tok_of_longestMatch (longest_x S rest (by omega) ht), hdrop, ih, hfg,
        show e + 1 + 1 - Nat.findGreatest (fun d ↦ Tests S d y) (e + 1) =
          e + 1 - Nat.findGreatest (fun d ↦ Tests S d y) (e + 1) + 1 by omega, List.replicate_succ]
      rfl

/-- The second observation at the top level, as a token sequence: at `x^(m+1) # y $ …` the scan
commits `m + 1 - λ(y)` single bytes `x` and then the token `x^λ(y) # y $`. -/
theorem tok_top (y : List Bool) (rest : List Sym) :
    (aut S).tok (tester (m + 1) y ++ rest) =
      List.replicate (m + 1 - lam S y) ((), 1) ++
        ((), lam S y + y.length + 2) :: (aut S).tok rest :=
  tok_tester S y rest m

/-- The second observation at the top level: in `x^(m+1) # y $ …` the boundaries up to the closing
`$` are the offsets `0, …, m + 1 - λ(y)` and the offset after the `$`. -/
theorem boundary_top (y : List Bool) (rest : List Sym) (i : ℕ) (hi : i ≤ m + 1 + y.length + 2) :
    (aut S).Boundary (tester (m + 1) y ++ rest) i ↔
      i + lam S y ≤ m + 1 ∨ i = m + 1 + y.length + 2 :=
  boundary_tester S y rest m i hi

/-- The second observation in the middle of an input: when the scan stands at a boundary followed by
`x^(m+1) # y $ …`, the boundaries from there up to the closing `$` are the offsets
`0, …, m + 1 - λ(y)` and the offset after the `$`. -/
theorem boundary_top_at (u : List Sym) (y : List Bool) (rest : List Sym)
    (hu : (aut S).Boundary (u ++ (tester (m + 1) y ++ rest)) u.length) (i : ℕ)
    (hi : i ≤ m + 1 + y.length + 2) :
    (aut S).Boundary (u ++ (tester (m + 1) y ++ rest)) (u.length + i) ↔
      i + lam S y ≤ m + 1 ∨ i = m + 1 + y.length + 2 := by
  rw [← boundary_drop_iff_add hu, List.drop_left]
  exact boundary_top S y rest i hi

/-- The word `x^(m+1) # y $` is completely tokenizable for every `y`, whatever the sources are. -/
theorem complete_top (y : List Bool) : (aut S).Complete (tester (m + 1) y) := by
  rw [← boundary_length_iff]
  have h := (boundary_top S y [] (m + 1 + y.length + 2) (Nat.le_refl _)).2 (Or.inr rfl)
  rwa [List.append_nil, ← length_tester] at h

/-! ### The function `λ` -/

open Classical in
/-- `1 ≤ λ(y)`. -/
theorem one_le_lam (y : List Bool) : 1 ≤ lam S y :=
  Nat.le_findGreatest (Nat.succ_pos m) (tests_one S y)

open Classical in
/-- `λ(y) ≤ m + 1`. -/
theorem lam_le (y : List Bool) : lam S y ≤ m + 1 := Nat.findGreatest_le _

open Classical in
/-- The word `x^λ(y) # y $` is a token. -/
theorem tests_lam (y : List Bool) : Tests S (lam S y) y :=
  Nat.findGreatest_spec (P := fun d ↦ Tests S d y) (Nat.succ_pos m) (tests_one S y)

open Classical in
/-- Every level `d` at which `x^d # y $` is a token is at most `λ(y)`. -/
theorem le_lam {d : ℕ} {y : List Bool} (h : Tests S d y) : d ≤ lam S y :=
  Nat.le_findGreatest h.bounds.2 h

/-- `λ(y)` is at least `n` exactly when `n ≤ 1` or some source `i` with `n ≤ i + 2` rejects `y`. -/
theorem le_lam_iff {n : ℕ} {y : List Bool} :
    n ≤ lam S y ↔ n ≤ 1 ∨ ∃ i : Fin m, n ≤ i + 2 ∧ ¬ S.Acc i y := by
  constructor
  · intro h
    rcases tests_lam S y with h1 | ⟨i, hi, hacc⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨i, by omega, hacc⟩
  · rintro (h | ⟨i, hi, hacc⟩)
    · exact Nat.le_trans h (one_le_lam S y)
    · exact Nat.le_trans hi (le_lam S (Or.inr ⟨i, rfl, hacc⟩))

/-- `λ(y) = 1` exactly when every source accepts `y`. -/
theorem lam_eq_one_iff {y : List Bool} : lam S y = 1 ↔ S.Common y := by
  constructor
  · intro h i
    by_contra hacc
    have := le_lam S (Or.inr ⟨i, rfl, hacc⟩)
    omega
  · intro h
    rcases tests_lam S y with h1 | ⟨i, -, hacc⟩
    · exact h1
    · exact absurd (h i) hacc

/-- `λ(y) = i + 2` exactly when source `i` rejects `y` and every later source accepts it. -/
theorem lam_eq_iff {y : List Bool} (i : Fin m) :
    lam S y = i + 2 ↔ ¬ S.Acc i y ∧ ∀ j : Fin m, i < j → S.Acc j y := by
  constructor
  · intro h
    refine ⟨?_, fun j hij ↦ ?_⟩
    · rcases tests_lam S y with h1 | ⟨i', hi', hacc⟩
      · omega
      · have : i' = i := Fin.ext (by omega)
        exact this ▸ hacc
    · by_contra hacc
      have := le_lam S (Or.inr ⟨j, rfl, hacc⟩)
      have : (i : ℕ) < j := hij
      omega
  · rintro ⟨hacc, hlater⟩
    refine Nat.le_antisymm ?_ (le_lam S (Or.inr ⟨i, rfl, hacc⟩))
    rcases tests_lam S y with h1 | ⟨i', hi', hacc'⟩
    · omega
    · have : ¬ i < i' := fun hlt ↦ hacc' (hlater i' hlt)
      have : ¬ (i : ℕ) < i' := this
      omega

/-- When some source rejects `y`, `λ(y)` is at least `2`: both kinds of value occur. -/
theorem two_le_lam_iff {y : List Bool} : 2 ≤ lam S y ↔ ¬ S.Common y := by
  rw [← lam_eq_one_iff]
  have := one_le_lam S y
  omega

/-! ### The first observation: the shape of an occurrence -/

/-- The only `#` of `x^d # y $` is at offset `d`. -/
theorem getElem?_tester_hash {d i : ℕ} {y : List Bool} (h : (tester d y)[i]? = some Sym.hash) :
    i = d := by
  rcases Nat.lt_trichotomy i d with hlt | heq | hgt
  · rw [tester, List.getElem?_append_left (by simpa using hlt)] at h
    have := List.eq_of_mem_replicate (List.mem_of_getElem? h)
    cases this
  · exact heq
  · obtain ⟨j, rfl⟩ : ∃ j, i = d + (j + 1) := ⟨i - d - 1, by omega⟩
    rw [tester, List.getElem?_append_right (by simp),
      List.length_replicate, Nat.add_sub_cancel_left,
      List.getElem?_cons_succ] at h
    have := List.mem_of_getElem? h
    simp at this

/-- The byte at offset `d + |y| + 1` of `x^d # y $`, its last, is `$`. -/
theorem getElem?_tester_last (d : ℕ) (y : List Bool) :
    (tester d y)[d + y.length + 1]? = some Sym.dollar := by
  rw [tester, List.getElem?_append_right (by simp; omega), List.length_replicate,
    show d + y.length + 1 - d = y.length + 1 by omega, List.getElem?_cons_succ,
    List.getElem?_append_right (by simp)]
  simp

/-- A byte `x` just before a boundary is a token of its own. -/
theorem boundary_pred_x {z : List Sym} {i : ℕ} (hb : (aut S).Boundary z (i + 1))
    (hx : z[i]? = some Sym.x) :
    (aut S).Boundary z i := by
  obtain ⟨s, n, t, hs, hl, hsn⟩ := hb.exists_token_ending (Nat.succ_pos i)
  obtain ⟨hn, hw⟩ := exists_match_iff.1 ⟨t, hl.1⟩
  have hpos := hl.1.pos
  have hlen : ((z.drop s).take n).length = n := by rw [List.length_take, Nat.min_eq_left hn]
  have hlast : ((z.drop s).take n)[n - 1]? = some Sym.x := by
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, show s + (n - 1) = i by omega]
    exact hx
  rcases (word_iff S).1 hw with h | ⟨d, y, h, -⟩
  · rw [h] at hlen
    have hsi : s = i := by
      simp at hlen
      omega
    exact hsi ▸ hs
  · rw [h, length_tester] at hlen
    rw [h, ← hlen, show d + y.length + 2 - 1 = d + y.length + 1 by omega,
      getElem?_tester_last] at hlast
    cases hlast

/-- In `u x^(m+1) # v`, the byte at offset `|u| + i` is `x` for every `i ≤ m`. -/
theorem getElem?_window_x (u v : List Sym) {i : ℕ} (hi : i ≤ m) :
    (u ++ window m ++ v)[u.length + i]? = some Sym.x := by
  rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left (by simp; omega), window, List.getElem?_append_left (by simp; omega),
    List.getElem?_replicate, ite_eq_left (by omega)]

/-- In `u x^(m+1) # v`, the byte at offset `|u| + (m + 1)` is `#`. -/
theorem getElem?_window_hash (u v : List Sym) :
    (u ++ window m ++ v)[u.length + (m + 1)]? = some Sym.hash := by
  rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left (by simp), window, List.getElem?_append_right (by simp)]
  simp

/-- The first observation: at an occurrence of the window in a completely tokenizable input, a word
`y $` follows the window and a token begins at the window's first byte. -/
theorem occurrence_shape {u v : List Sym} (hz : (aut S).Complete (u ++ window m ++ v)) :
    ∃ (y : List Bool) (v' : List Sym), v = y.map Sym.b ++ Sym.dollar :: v' ∧
      (aut S).Boundary (u ++ window m ++ v) u.length := by
  have hx := fun i (hi : i ≤ m) ↦ getElem?_window_x (m := m) u v hi
  have hh := getElem?_window_hash (m := m) u v
  have hz2 : u ++ window m ++ v =
    (u ++ List.replicate (m + 1) Sym.x) ++ Sym.hash :: v := by simp [window]
  have hzlen : (u ++ window m ++ v).length = u.length + (m + 2) + v.length := by
    simp
    omega
  generalize u ++ window m ++ v = z at hz hx hh hz2 hzlen
  have hcon : (aut S).con z = z.length := hz
  obtain ⟨s, hcov⟩ := exists_covers (A := aut S) (x := z) (p := u.length + (m + 1)) (by omega)
  have hs := hcov.boundary
  obtain ⟨k, hk, hsp, hp⟩ := hcov
  obtain ⟨n, t, hl, hn⟩ := exists_longestMatch_of_offs_lt (A := aut S) (x := z) (k := k) (by omega)
  rw [hk] at hl hn
  obtain ⟨hnl, hw⟩ := exists_match_iff.1 ⟨t, hl.1⟩
  have hf : ((z.drop s).take n)[u.length + (m + 1) - s]? = some Sym.hash := by
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop,
      show s + (u.length + (m + 1) - s) = u.length + (m + 1) by omega]
    exact hh
  rcases (word_iff S).1 hw with h | ⟨d, y, h, ht⟩
  · rw [h] at hf
    have := List.mem_of_getElem? hf
    simp at this
  · rw [h] at hf
    have hd := getElem?_tester_hash hf
    obtain ⟨hd1, hdm⟩ := ht.bounds
    have hz1 : z = (z.take s ++ List.replicate d Sym.x) ++
        Sym.hash :: (y.map Sym.b ++ Sym.dollar :: (z.drop s).drop n) := by
      have e : z = z.take s ++ ((z.drop s).take n ++ (z.drop s).drop n) := by
        rw [List.take_append_drop, List.take_append_drop]
      rw [h] at e
      simpa [tester] using e
    have hsz : s ≤ z.length := by omega
    obtain ⟨-, hv⟩ := List.append_inj (hz1.symm.trans hz2) (by simp; omega)
    refine ⟨y, _, (List.cons.inj hv).2.symm, ?_⟩
    have key : ∀ j, j ≤ m + 1 - d → (aut S).Boundary z (u.length + (m + 1 - d) - j) := by
      intro j
      induction j with
      | zero =>
        intro _
        have e : u.length + (m + 1 - d) - 0 = s := by omega
        exact e ▸ hs
      | succ j ih =>
        intro hj
        refine boundary_pred_x S ?_ ?_
        · have e : u.length + (m + 1 - d) - (j + 1) + 1 = u.length + (m + 1 - d) - j := by omega
          exact e ▸ ih (by omega)
        · have e : u.length + (m + 1 - d) - (j + 1) = u.length + (m + 1 - d - (j + 1)) := by omega
          rw [e]
          exact hx _ (by omega)
    have := key (m + 1 - d) (Nat.le_refl _)
    rwa [Nat.add_sub_cancel] at this

/-! ### The third observation and the verdicts -/

/-- The three observations in one statement. At an occurrence of the window in a completely
tokenizable input a word `y $` follows the window; gap `g ≤ m + 2` of the window is a boundary
exactly when `g ≤ m + 1 - λ(y)`; and the token that holds the `#` begins at gap `m + 1 - λ(y)`. -/
theorem occurrence {u v : List Sym} (hz : (aut S).Complete (u ++ window m ++ v)) :
    ∃ (y : List Bool) (v' : List Sym), v = y.map Sym.b ++ Sym.dollar :: v' ∧
      (∀ g, g ≤ m + 2 →
        ((aut S).Boundary (u ++ window m ++ v) (u.length + g) ↔ g + lam S y ≤ m + 1)) ∧
      (aut S).Covers (u ++ window m ++ v) (u.length + (m + 1 - lam S y)) (u.length + (m + 1)) := by
  obtain ⟨y, v', rfl, hb⟩ := occurrence_shape S hz
  have hlam := lam_le S y
  have hbd : ∀ g, g ≤ m + 2 → ((aut S).Boundary (u ++ window m ++ (y.map Sym.b ++ Sym.dollar :: v'))
      (u.length + g) ↔ g + lam S y ≤ m + 1) := by
    intro g hg
    rw [← boundary_drop_iff_add hb, List.append_assoc, List.drop_left, window_append,
      boundary_top S y v' g (by omega)]
    omega
  refine ⟨y, v', rfl, hbd,
    covers_iff.2 ⟨(hbd _ (by omega)).2 (by omega), by omega, ?_, fun i hi1 hi2 ↦ ?_⟩⟩
  · have hcon : (aut S).con _ = _ := hz
    rw [hcon]
    simp
    omega
  · obtain ⟨g, rfl⟩ : ∃ g, i = u.length + g := ⟨i - u.length, by omega⟩
    rw [hbd g (by omega)]
    omega

/-- The second and third observations at an occurrence followed by `y $`: gap `g ≤ m + 2` of the
window is a boundary exactly when `g ≤ m + 1 - λ(y)`, and the token that holds the `#` begins at gap
`m + 1 - λ(y)`. -/
theorem occurrence_at {u v' : List Sym} {y : List Bool}
    (hz : (aut S).Complete (u ++ window m ++ (y.map Sym.b ++ Sym.dollar :: v'))) :
    (∀ g, g ≤ m + 2 →
      ((aut S).Boundary (u ++ window m ++ (y.map Sym.b ++ Sym.dollar :: v')) (u.length + g) ↔
      g + lam S y ≤ m + 1)) ∧
      (aut S).Covers (u ++ window m ++ (y.map Sym.b ++ Sym.dollar :: v'))
        (u.length + (m + 1 - lam S y))
        (u.length + (m + 1)) := by
  obtain ⟨y', v'', hv, hbd, hcov⟩ := occurrence S hz
  have hy : y' = y := by
    have e : tester 0 y ++ v' = tester 0 y' ++ v'' := by simpa [tester] using hv
    exact (tester_append_inj e).2.1.symm
  subst hy
  exact ⟨hbd, hcov⟩

/-- The third observation: gap `m` is a boundary at an occurrence exactly when every source accepts
the word that follows the window there. -/
theorem boundary_m_iff {u v' : List Sym} {y : List Bool}
    (hz : (aut S).Complete (u ++ window m ++ (y.map Sym.b ++ Sym.dollar :: v'))) :
    (aut S).Boundary (u ++ window m ++ (y.map Sym.b ++ Sym.dollar :: v'))
      (u.length + m) ↔ S.Common y := by
  rw [(occurrence_at S hz).1 m (by omega), ← lam_eq_one_iff]
  have := one_le_lam S y
  omega

/-- The second observation on the input `x^(m+1) # y $` itself: it is completely tokenizable, and
gap `g ≤ m + 2` is a boundary exactly when `g ≤ m + 1 - λ(y)`. -/
theorem occurrence_top (y : List Bool) :
    (aut S).Complete ([] ++ window m ++ (y.map Sym.b ++ [Sym.dollar])) ∧
      ∀ g, g ≤ m + 2 → ((aut S).Boundary ([] ++ window m ++ (y.map Sym.b ++ [Sym.dollar]))
        (([] : List Sym).length + g) ↔ g + lam S y ≤ m + 1) := by
  have hc : (aut S).Complete ([] ++ window m ++ (y.map Sym.b ++ [Sym.dollar])) := by
    rw [List.nil_append, window_append, List.append_nil]
    exact complete_top S y
  exact ⟨hc, (occurrence_at S hc).1⟩

/-- The window occurs in a completely tokenizable input whatever the sources are. -/
theorem occurs_window : (aut S).Occurs (window m) := ⟨[], _, (occurrence_top S []).1⟩

/-- The reduction: gap `m` is a boundary at some occurrence of the window in a completely
tokenizable input exactly when some word is accepted by every source. -/
theorem exists_boundary_iff :
    (∃ u v : List Sym, (aut S).Complete (u ++ window m ++ v) ∧
      (aut S).Boundary (u ++ window m ++ v) (u.length + m)) ↔ ∃ w, S.Common w := by
  constructor
  · rintro ⟨u, v, hz, hb⟩
    obtain ⟨y, -, -, hbd, -⟩ := occurrence S hz
    have := (hbd m (by omega)).1 hb
    have := one_le_lam S y
    exact ⟨y, (lam_eq_one_iff S).1 (by omega)⟩
  · rintro ⟨w, hw⟩
    obtain ⟨hc, hbd⟩ := occurrence_top S w
    exact ⟨[], _, hc, (hbd m (by omega)).2 (by rw [(lam_eq_one_iff S).2 hw])⟩

/-- The verdict crossed: gap `m` of the window is crossed exactly when no word is accepted by every
source. -/
theorem crossed_iff : (aut S).Crossed (window m) m ↔ ¬ ∃ w, S.Common w := by
  rw [← exists_boundary_iff S]
  constructor
  · rintro h ⟨u, v, hz, hb⟩
    exact h u v hz hb
  · intro h u v hz hb
    exact h ⟨u, v, hz, hb⟩

/-- Crossing existence at every gap: for `j ≤ m`, a token crosses gap `j` at some occurrence of the
window in a completely tokenizable input exactly when one of the last `j` sources rejects some word.
-/
theorem exists_crossing_iff {j : ℕ} (hjm : j ≤ m) :
    (∃ u v : List Sym, (aut S).Complete (u ++ window m ++ v) ∧
      ¬ (aut S).Boundary (u ++ window m ++ v) (u.length + j)) ↔
      ∃ i : Fin m, m ≤ i + j ∧ ∃ w, ¬ S.Acc i w := by
  constructor
  · rintro ⟨u, v, hz, hb⟩
    obtain ⟨y, -, -, hbd, -⟩ := occurrence S hz
    rw [hbd j (by omega)] at hb
    rcases (le_lam_iff S (n := m + 2 - j) (y := y)).1 (by omega) with h | ⟨i, hi, hacc⟩
    · omega
    · exact ⟨i, by omega, y, hacc⟩
  · rintro ⟨i, hi, w, hacc⟩
    obtain ⟨hc, hbd⟩ := occurrence_top S w
    refine ⟨[], _, hc, ?_⟩
    rw [hbd j (by omega)]
    have := le_lam S (Or.inr ⟨i, rfl, hacc⟩)
    omega

/-- A token crosses gap `m` at some occurrence exactly when some source rejects some word. -/
theorem exists_crossing_m_iff :
    (∃ u v : List Sym, (aut S).Complete (u ++ window m ++ v) ∧
      ¬ (aut S).Boundary (u ++ window m ++ v) (u.length + m)) ↔
        ∃ (i : Fin m) (w : List Bool), ¬ S.Acc i w := by
  constructor
  · rintro ⟨u, v, hz, hb⟩
    obtain ⟨y, -, -, hbd, -⟩ := occurrence S hz
    rw [hbd m (by omega)] at hb
    obtain ⟨i, hacc⟩ := not_forall.1 fun hall ↦ (two_le_lam_iff S (y := y)).1 (by omega) hall
    exact ⟨i, y, hacc⟩
  · rintro ⟨i, w, hacc⟩
    obtain ⟨hc, hbd⟩ := occurrence_top S w
    refine ⟨[], _, hc, ?_⟩
    rw [hbd m (by omega)]
    have := (two_le_lam_iff S (y := w)).2 fun hall ↦ hacc (hall i)
    omega

/-- The verdict open: gap `m` of the window is open exactly when some word is accepted by every
source and some source rejects some word. -/
theorem open_iff :
    (aut S).Open (window m) m ↔ (∃ w, S.Common w) ∧ ∃ (i : Fin m) (w : List Bool), ¬ S.Acc i w := by
  rw [Open, exists_boundary_iff S, exists_crossing_m_iff S]

/-- Gap `m` of the window is forced exactly when every source accepts every word. -/
theorem forced_iff : (aut S).Forced (window m) m ↔ ∀ w, S.Common w := by
  constructor
  · intro h w i
    by_contra hacc
    obtain ⟨u, v, hz, hb⟩ := (exists_crossing_m_iff S).2 ⟨i, w, hacc⟩
    exact hb (h u v hz)
  · intro h u v hz
    by_contra hb
    obtain ⟨i, w, hacc⟩ := (exists_crossing_m_iff S).1 ⟨u, v, hz, hb⟩
    exact hacc (h w i)

/-- Gap `0` of the window is forced whatever the sources are. -/
theorem forced_zero : (aut S).Forced (window m) 0 := by
  intro u v hz
  obtain ⟨y, -, -, hbd, -⟩ := occurrence S hz
  have := lam_le S y
  exact (hbd 0 (by omega)).2 (by omega)

/-- Gap `m + 1` of the window is crossed whatever the sources are. -/
theorem crossed_succ : (aut S).Crossed (window m) (m + 1) := by
  intro u v hz
  obtain ⟨y, -, -, hbd, -⟩ := occurrence S hz
  have := one_le_lam S y
  rw [hbd (m + 1) (by omega)]
  omega

/-- Gap `m + 2` of the window, the gap after it, is crossed whatever the sources are. -/
theorem crossed_succ_succ : (aut S).Crossed (window m) (m + 2) := by
  intro u v hz
  obtain ⟨y, -, -, hbd, -⟩ := occurrence S hz
  rw [hbd (m + 2) (by omega)]
  omega

/-! ### Corollary 7, the first claim -/

/-- Corollary 7 (Long refutations), first claim: if `ℓ` is the length of a shortest word every
source accepts, a shortest completely tokenizable input with an occurrence of the window at which
gap `m` is a boundary has length `ℓ + m + 3`. -/
theorem least_refutation {ℓ : ℕ} (hℓ : IsLeast {n | ∃ w, S.Common w ∧ w.length = n} ℓ) :
    IsLeast {n | ∃ u v : List Sym, (aut S).Complete (u ++ window m ++ v) ∧
      (aut S).Boundary (u ++ window m ++ v) (u.length + m) ∧
        (u ++ window m ++ v).length = n} (ℓ + m + 3) := by
  obtain ⟨⟨w, hw, rfl⟩, hmin⟩ := hℓ
  constructor
  · obtain ⟨hc, hbd⟩ := occurrence_top S w
    refine ⟨[], _, hc, (hbd m (by omega)).2 (by rw [(lam_eq_one_iff S).2 hw]), ?_⟩
    simp
    omega
  · rintro n ⟨u, v, hz, hb, rfl⟩
    obtain ⟨y, v', rfl, hbd, -⟩ := occurrence S hz
    have := (hbd m (by omega)).1 hb
    have := one_le_lam S y
    have := hmin ⟨y, (lam_eq_one_iff S).1 (by omega), rfl⟩
    simp
    omega

/-! ### Live states -/

/-- The end state `D` accepts. -/
theorem accepting_D : (aut S).Accepting .D := (accepting_iff S).2 (Or.inr rfl)

/-- The root is live. -/
theorem live_root : (aut S).Live .root :=
  ⟨(aut S).reachable_init, [Sym.x], _, rfl, (accepting_iff S).2 (Or.inl rfl)⟩

/-- The state `U` is live. -/
theorem live_U : (aut S).Live .U := ⟨⟨[Sym.x, Sym.hash], rfl⟩, [Sym.dollar], .D, rfl, accepting_D S⟩

/-- The end state `D` is live. -/
theorem live_D : (aut S).Live .D := ⟨⟨[Sym.x, Sym.hash, Sym.dollar], rfl⟩, (accepting_D S).coAcc⟩

/-- A source copy from which an accepting state is reached is at a state from which the source
rejects some word. -/
theorem coAcc_C {i : Fin m} {q : S.Q i} (h : (aut S).CoAcc (.C i q)) :
    ∃ w, S.srun i q w ∉ S.F i := by
  obtain ⟨u, q', hrun, hacc⟩ := h
  induction u generalizing q with
  | nil =>
    cases hrun
    rcases (accepting_iff S).1 hacc with h | h <;> cases h
  | cons c u ih =>
    obtain ⟨r, hr, hru⟩ := (aut S).run_cons_eq_some.1 hrun
    cases c with
    | x => simp [aut, step] at hr
    | hash => simp [aut, step] at hr
    | b c =>
      have hr' : St.C i (S.δ i q c) = r := by simpa [aut, step] using hr
      subst hr'
      obtain ⟨w, hw⟩ := ih hru
      exact ⟨c :: w, hw⟩
    | dollar =>
      by_cases hF : q ∈ S.F i
      · simp [aut, step, hF] at hr
      · exact ⟨[], hF⟩

/-- A source copy `C i q` from which source `i` rejects some word is co-accessible. -/
theorem coAcc_C_of {i : Fin m} {q : S.Q i} {w : List Bool} (hw : S.srun i q w ∉ S.F i) :
    (aut S).CoAcc (.C i q) :=
  ⟨w.map Sym.b ++ [Sym.dollar], .D,
    (aut S).run_append_eq_some.2
      ⟨_, run_C_b S i q w, run_single S (by simp [aut, step, hw])⟩, accepting_D S⟩

/-- A source copy is live exactly when its state is reached from the source's start and the source
rejects some word from it. -/
theorem live_C_iff {i : Fin m} {q : S.Q i} :
    (aut S).Live (.C i q) ↔ (∃ w, S.srun i (S.s i) w = q) ∧ ∃ w, S.srun i q w ∉ S.F i := by
  constructor
  · rintro ⟨⟨u, hu⟩, hco⟩
    obtain ⟨y, -, hy⟩ := shape_of_run S hu
    exact ⟨⟨y, hy⟩, coAcc_C S hco⟩
  · rintro ⟨⟨y, rfl⟩, w, hw⟩
    exact ⟨⟨_, run_root_C S i y⟩, coAcc_C_of S hw⟩

/-- A level state is live when it is the first one, or when a source at or above its level rejects
some word. -/
theorem live_V (j : Fin (m + 1))
    (h : (j : ℕ) = 0 ∨ ∃ i : Fin m, (j : ℕ) ≤ i + 1 ∧ ∃ w, ¬ S.Acc i w) :
    (aut S).Live (.V j) := by
  refine ⟨⟨_, run_root_x S j (Nat.le_of_lt_succ j.isLt)⟩, ?_⟩
  rcases h with h | ⟨i, hji, w, hacc⟩
  · exact Accepting.coAcc ((accepting_iff S).2 (Or.inl (congrArg St.V (Fin.ext h))))
  · exact CoAcc.of_run (run_V_C S j (i + 1 - j) i (by omega) []) (coAcc_C_of S (w := w) hacc)

/-! ### Small instances with one source -/

/-- One source that accepts only the empty word. -/
def onlyEmpty : Sources 1 where
  Q _ := Bool
  δ _ _ _ := true
  s _ := false
  F _ := {q | q = false}

/-- One source that accepts no word. -/
def noWord : Sources 1 where
  Q _ := Unit
  δ _ _ _ := ()
  s _ := ()
  F _ := ∅

/-- One source that accepts every word. -/
def everyWord : Sources 1 where
  Q _ := Unit
  δ _ _ _ := ()
  s _ := ()
  F _ := Set.univ

/-- The source that accepts only the empty word accepts the empty word. -/
theorem onlyEmpty_acc_nil : onlyEmpty.Common [] := fun _ ↦ rfl

/-- The source that accepts only the empty word rejects the word `0`. -/
theorem onlyEmpty_not_acc : ¬ onlyEmpty.Acc 0 [false] := by
  intro h
  have h' : true = false := h
  cases h'

/-- Over the source that accepts only the empty word, gap `1` of the window `x x #` is open. -/
theorem open_onlyEmpty : (aut onlyEmpty).Open (window 1) 1 :=
  (open_iff onlyEmpty).2 ⟨⟨[], onlyEmpty_acc_nil⟩, 0, [false], onlyEmpty_not_acc⟩

/-- Over the source that accepts no word, gap `1` of the window `x x #` is crossed, and the window
occurs. -/
theorem crossed_noWord : (aut noWord).Crossed (window 1) 1 ∧ (aut noWord).Occurs (window 1) :=
  ⟨(crossed_iff noWord).2 fun ⟨_, hw⟩ ↦ hw 0, occurs_window noWord⟩

/-- Over the source that accepts every word, gap `1` of the window `x x #` is forced. -/
theorem forced_everyWord : (aut everyWord).Forced (window 1) 1 :=
  (forced_iff everyWord).2 fun _ _ ↦ trivial

/-- Both kinds of value of `λ` occur: over the source that accepts only the empty word, `λ` is `1`
at the empty word and `2` at the word `0`. -/
theorem lam_onlyEmpty : lam onlyEmpty [] = 1 ∧ lam onlyEmpty [false] = 2 :=
  ⟨(lam_eq_one_iff onlyEmpty).2 onlyEmpty_acc_nil,
    (lam_eq_iff onlyEmpty 0).2 ⟨onlyEmpty_not_acc, fun j hj ↦ absurd hj (by omega)⟩⟩

end GapReduction

end SplitWindows
