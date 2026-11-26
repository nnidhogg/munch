module

public import SplitPoints.Match

/-!
# The scanner

The scanner of Section 3: the longest-match loop, executable, with its declarative specification.

`scan` is the literal inner loop: consume symbols while transitions are defined and remember the
last accepting position. `tok` is the outer loop, which restarts in the initial state after each
emitted token and halts when no positive-length accepting prefix exists. The proofs of the paper's
results use only the specification (`tok_cases`); the executable definitions exist so that examples
can be evaluated by the kernel.
-/

@[expose] public section

namespace SplitPoints

namespace Automaton

universe u v w

variable {α : Type u} {σ : Type v} {τ : Type w} (A : Automaton α σ τ)

/-- The inner loop: from state `q` with `n` symbols already consumed and `best` the last accepting
position recorded so far, read on while transitions are defined. -/
def scan : σ → List α → ℕ → Option (τ × ℕ) → Option (τ × ℕ)
  | _, [], _, best => best
  | q, a :: u, n, best =>
    match A.step q a with
    | none => best
    | some q' =>
      scan q' u (n + 1)
        (match A.accept q' with
         | some t => some (t, n + 1)
         | none => best)

/-- The token and length the scanner emits at the start of `w`, or `none` when the scan halts there.
-/
def longest (w : List α) : Option (τ × ℕ) := A.scan A.init w 0 none

/-- The outer loop with a step bound; each emitted token consumes at least one symbol. -/
def tokFuel : ℕ → List α → List (τ × ℕ)
  | 0, _ => []
  | f + 1, w =>
    match A.longest w with
    | none => []
    | some (t, n) => (t, n) :: tokFuel f (w.drop n)

/-- `tok(w)`: the sequence of (token, length) pairs the scanner emits on `w`. -/
def tok (w : List α) : List (τ × ℕ) := A.tokFuel w.length w

variable {A}

/-- The inner loop computes the longest match from `q`, or keeps `best` when there is none. -/
theorem scan_spec (q : σ) (u : List α) (n : ℕ) (best : Option (τ × ℕ)) :
    (A.scan q u n best = best ∧ ∀ m t, ¬ A.MatchFrom q u m t) ∨
      ∃ m t, A.scan q u n best = some (t, n + m) ∧ A.MatchFrom q u m t ∧
        ∀ m' t', A.MatchFrom q u m' t' → m' ≤ m := by
  induction u generalizing q n best with
  | nil => exact Or.inl ⟨rfl, fun m t ↦ matchFrom_nil⟩
  | cons a u ih =>
    cases hstep : A.step q a with
    | none =>
      refine Or.inl ⟨by simp [scan, hstep], fun m t h ↦ ?_⟩
      obtain ⟨q', hq', _⟩ := matchFrom_cons.1 h
      rw [hstep] at hq'
      cases hq'
    | some q' =>
      have hscan : A.scan q (a :: u) n best =
          A.scan q' u (n + 1)
            (match A.accept q' with | some t => some (t, n + 1) | none => best) := by
        simp [scan, hstep]
      rw [hscan]
      have hsplit : ∀ {m' t'}, A.MatchFrom q (a :: u) m' t' →
          (m' = 1 ∧ A.accept q' = some t') ∨ ∃ m, m' = m + 1 ∧ A.MatchFrom q' u m t' := by
        intro m' t' h
        obtain ⟨r, hr, h'⟩ := matchFrom_cons.1 h
        rw [hstep] at hr
        cases hr
        exact h'
      rcases ih q' (n + 1) (match A.accept q' with | some t => some (t, n + 1) | none => best) with
        ⟨heq, hno⟩ | ⟨m, t, heq, hm, hmax⟩
      · rw [heq]
        cases hacc : A.accept q' with
        | none =>
          refine Or.inl ⟨rfl, fun m t h ↦ ?_⟩
          rcases hsplit h with ⟨_, h1⟩ | ⟨m₁, _, h1⟩
          · rw [hacc] at h1
            cases h1
          · exact hno m₁ t h1
        | some t =>
          refine Or.inr
            ⟨1, t, rfl, matchFrom_cons.2 ⟨q', hstep, Or.inl ⟨rfl, hacc⟩⟩, fun m' t' h ↦ ?_⟩
          rcases hsplit h with ⟨h1, _⟩ | ⟨m₁, _, h1⟩
          · exact Nat.le_of_eq h1
          · exact absurd h1 (hno m₁ t')
      · refine Or.inr ⟨m + 1, t, by rw [heq, Nat.add_assoc, Nat.add_comm 1 m],
          matchFrom_cons.2 ⟨q', hstep, Or.inr ⟨m, rfl, hm⟩⟩, fun m' t' h ↦ ?_⟩
        rcases hsplit h with ⟨h1, _⟩ | ⟨m₁, h1, h2⟩
        · omega
        · have := hmax m₁ t' h2
          omega

/-- The scan halts at the start of `w` exactly when no prefix of `w` is a match. -/
theorem longest_eq_none {w : List α} : A.longest w = none ↔ ∀ n t, ¬ A.Match w n t := by
  rcases scan_spec (A := A) A.init w 0 none with ⟨heq, hno⟩ | ⟨m, t, heq, hm, _⟩
  · exact ⟨fun _ ↦ hno, fun _ ↦ heq⟩
  · constructor
    · intro h
      rw [longest, heq] at h
      cases h
    · intro h
      exact absurd hm (h m t)

/-- The scanner emits the token `t` of length `n` at the start of `w` exactly when that is the
longest match there. -/
theorem longest_eq_some {w : List α} {n : ℕ} {t : τ} :
    A.longest w = some (t, n) ↔ A.LongestMatch w n t := by
  rcases scan_spec (A := A) A.init w 0 none with ⟨heq, hno⟩ | ⟨m, t', heq, hm, hmax⟩
  · constructor
    · intro h
      rw [longest, heq] at h
      cases h
    · intro h
      exact absurd h.1 (hno n t)
  · rw [Nat.zero_add] at heq
    have hl : A.LongestMatch w m t' := ⟨hm, hmax⟩
    constructor
    · intro h
      rw [longest, heq] at h
      cases h
      exact hl
    · intro h
      obtain ⟨rfl, rfl⟩ := h.unique hl
      exact heq

/-- With `|w| ≤ f`, the step bounds `f + 1` and `f` give the same tokens on `w`. -/
theorem tokFuel_succ {f : ℕ} {w : List α} (h : w.length ≤ f) :
    A.tokFuel (f + 1) w = A.tokFuel f w := by
  induction f generalizing w with
  | zero =>
    have hw : w = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 h)
    subst hw
    have : A.longest ([] : List α) = none := longest_eq_none.2 fun n t ↦ match_nil
    simp [tokFuel, this]
  | succ f ih =>
    rw [tokFuel, tokFuel]
    cases hl : A.longest w with
    | none => rfl
    | some p =>
      obtain ⟨t, n⟩ := p
      have hm := (longest_eq_some.1 hl).1
      have := hm.pos
      have := hm.le_length
      simp only
      rw [ih (by rw [List.length_drop]; omega)]

/-- With a step bound of at least `|w|`, the bounded outer loop emits the tokens the scanner emits
on `w`. -/
theorem tokFuel_eq_tok {f : ℕ} {w : List α} (h : w.length ≤ f) : A.tokFuel f w = A.tok w := by
  induction f with
  | zero =>
    have hw : w.length = 0 := Nat.le_zero.1 h
    rw [tok, hw]
  | succ f ih =>
    rcases Nat.lt_or_ge w.length (f + 1) with hlt | hge
    · rw [tokFuel_succ (Nat.le_of_lt_succ hlt), ih (Nat.le_of_lt_succ hlt)]
    · rw [tok, Nat.le_antisymm h hge]

/-- The scan halts at once exactly when no positive-length accepting prefix exists. -/
theorem tok_of_no_match {w : List α} (h : ∀ n t, ¬ A.Match w n t) : A.tok w = [] := by
  have hl : A.longest w = none := longest_eq_none.2 h
  cases hw : w.length with
  | zero => rw [tok, hw, tokFuel]
  | succ f => rw [tok, hw, tokFuel, hl]

/-- Otherwise the scan emits the longest match and restarts in the initial state on the rest. -/
theorem tok_of_longestMatch {w : List α} {n : ℕ} {t : τ} (h : A.LongestMatch w n t) :
    A.tok w = (t, n) :: A.tok (w.drop n) := by
  have hl : A.longest w = some (t, n) := longest_eq_some.2 h
  have := h.1.pos
  have := h.1.le_length
  cases hw : w.length with
  | zero => omega
  | succ f =>
    rw [tok, hw, tokFuel, hl]
    simp only
    rw [tokFuel_eq_tok (by rw [List.length_drop]; omega)]

/-- The specification of the scanner, the only fact about `tok` the later modules use. -/
theorem tok_cases (A : Automaton α σ τ) (w : List α) :
    (A.tok w = [] ∧ ∀ n t, ¬ A.Match w n t) ∨
      ∃ n t, A.LongestMatch w n t ∧ A.tok w = (t, n) :: A.tok (w.drop n) := by
  cases hl : A.longest w with
  | none => exact Or.inl ⟨tok_of_no_match (longest_eq_none.1 hl), longest_eq_none.1 hl⟩
  | some p =>
    obtain ⟨t, n⟩ := p
    exact Or.inr ⟨n, t, longest_eq_some.1 hl, tok_of_longestMatch (longest_eq_some.1 hl)⟩

/-- The scanner emits no token on the empty word. -/
@[simp] theorem tok_nil : A.tok ([] : List α) = [] := tok_of_no_match fun _ _ ↦ match_nil

/-- Induction along the scan: a property that holds where the scan halts and is inherited from the
rest of the input across each emitted token holds for every input. -/
theorem tok_induction {P : List α → Prop}
    (halt : ∀ w, (∀ n t, ¬ A.Match w n t) → A.tok w = [] → P w)
    (emit : ∀ w n t, A.LongestMatch w n t →
      A.tok w = (t, n) :: A.tok (w.drop n) → P (w.drop n) → P w) (w : List α) :
    P w := by
  induction hlen : w.length using Nat.strongRecOn generalizing w with
  | _ len ih =>
    rcases A.tok_cases w with ⟨htok, hno⟩ | ⟨n, t, hl, htok⟩
    · exact halt w hno htok
    · have := hl.1.pos
      have := hl.1.le_length
      exact emit w n t hl htok (ih (w.drop n).length (by rw [List.length_drop]; omega) _ rfl)

/-- The relational face of the scanner: `ts` is the token sequence of `w`. -/
inductive Tokenizes (A : Automaton α σ τ) : List α → List (τ × ℕ) → Prop
  | halt {w : List α} : (∀ n t, ¬ A.Match w n t) → Tokenizes A w []
  | emit {w : List α} {n : ℕ} {t : τ} {ts : List (τ × ℕ)} :
      A.LongestMatch w n t → Tokenizes A (w.drop n) ts → Tokenizes A w ((t, n) :: ts)

/-- The tokens the scanner emits on `w` are the token sequence of `w`. -/
theorem tokenizes_tok (A : Automaton α σ τ) (w : List α) : A.Tokenizes w (A.tok w) := by
  induction w using tok_induction (A := A) with
  | halt w hno htok => rw [htok]; exact .halt hno
  | emit w n t hl htok ih => rw [htok]; exact .emit hl ih

/-- The function and the relation are two faces of one object. -/
theorem tokenizes_iff {w : List α} {ts : List (τ × ℕ)} : A.Tokenizes w ts ↔ A.tok w = ts := by
  constructor
  · intro h
    induction h with
    | halt hno => exact tok_of_no_match hno
    | emit hl _ ih => rw [tok_of_longestMatch hl, ih]
  · rintro rfl
    exact A.tokenizes_tok w

end Automaton

end SplitPoints
