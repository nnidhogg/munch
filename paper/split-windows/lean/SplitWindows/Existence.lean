module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Set.Card
public import SplitWindows.Coding

/-!
# Proposition 3, existence

The hardness construction of Proposition 3 (Existence): from a partial automaton to a token set over
two symbols that has a witnessed certified split window exactly when the partial automaton has a
word of rank one.

The file holds the partial automaton and its words of rank one, the token automaton over the symbols
of the construction (the letters and one marker for every state), the description of its scans, the
code that writes symbol number `i` as `1^i 0`, the coded token automaton with a trie under every
state, its chains and its number of states, the two directions of the equivalence, and two small
partial automata. The symbols are numbered by an arbitrary injective map in the general statements
and, for a partial automaton with the states `0, …, n - 1` and the letters `0, …, k - 1`, from `1`
with the letters first as in the paper. No complexity class is formalized.
-/

@[expose] public section

namespace SplitWindows

namespace Existence

open SplitPoints SplitPoints.Automaton

universe u v

/-- A partial automaton `(P, Σ, γ)`: states, letters and a partial transition function, with no
initial and no accepting states. -/
structure PartialAutomaton (P : Type u) (Λ : Type v) where
  /-- The partial transition function `γ`. -/
  step : P → Λ → Option P

namespace PartialAutomaton

variable {P : Type u} {Λ : Type v} (B : PartialAutomaton P Λ)

/-- `γ(p, w)`: the state reached from `p` on the word `w`, or `none` when a transition on the way is
undefined. -/
def run : P → List Λ → Option P
  | p, [] => some p
  | p, a :: w =>
    match B.step p a with
    | none => none
    | some q => run q w

/-- The word `w` has rank one: `γ(p, w)` is defined for some state `p` and is the same state
wherever it is defined. The state `r` is the state the word leads to. -/
def RankOneTo (w : List Λ) (r : P) : Prop :=
  (∃ p, B.run p w = some r) ∧ ∀ p q, B.run p w = some q → q = r

/-- The word `w` has rank one. -/
def RankOne (w : List Λ) : Prop := ∃ r, B.RankOneTo w r

/-- The empty word leads every state to itself. -/
@[simp] theorem run_nil (p : P) : B.run p [] = some p := rfl

/-- `γ(p, a w)` is `γ(γ(p, a), w)`, and undefined when `γ(p, a)` is undefined. -/
theorem run_cons (p : P) (a : Λ) (w : List Λ) :
    B.run p (a :: w) = (B.step p a).bind fun q ↦ B.run q w := by
  simp only [run]
  cases B.step p a <;> rfl

/-- `γ(p, u w)` is `γ(γ(p, u), w)`, and undefined when `γ(p, u)` is undefined. -/
theorem run_append (p : P) (u w : List Λ) :
    B.run p (u ++ w) = (B.run p u).bind fun q ↦ B.run q w := by
  induction u generalizing p with
  | nil => rfl
  | cons a u ih =>
    rw [List.cons_append, run_cons, run_cons]
    cases B.step p a with
    | none => rfl
    | some q => exact ih q

/-- A word that is defined at a state has all its prefixes defined there. -/
theorem run_prefix {p q : P} {u w : List Λ} (h : B.run p (u ++ w) = some q) :
    ∃ q', B.run p u = some q' := by
  rw [run_append] at h
  cases hu : B.run p u with
  | none => rw [hu] at h; cases h
  | some q' => exact ⟨q', rfl⟩

end PartialAutomaton

/-- The symbols of the construction: the letters of the partial automaton and one marker `m_p` for
every state. -/
inductive Sym (P : Type u) (Λ : Type v) where
  /-- A letter of the partial automaton. -/
  | letter (a : Λ)
  /-- The marker `m_p` of the state `p`. -/
  | marker (p : P)

variable {P : Type u} {Λ : Type v}

/-- `π(y)`: the word of the letters of `y`, the markers deleted. -/
def letters : List (Sym P Λ) → List Λ
  | [] => []
  | .letter a :: y => a :: letters y
  | .marker _ :: y => letters y

/-- `π` of the empty word is empty. -/
@[simp] theorem letters_nil : letters ([] : List (Sym P Λ)) = [] := rfl

/-- `π` keeps a letter: `π(a y) = a π(y)`. -/
@[simp] theorem letters_cons_letter (a : Λ) (y : List (Sym P Λ)) :
    letters (.letter a :: y) = a :: letters y := rfl

/-- `π` deletes a marker: `π(m_p y) = π(y)`. -/
@[simp] theorem letters_cons_marker (p : P) (y : List (Sym P Λ)) :
    letters (.marker p :: y) = letters y := rfl

/-- `π` maps a concatenation to the concatenation of the images. -/
@[simp] theorem letters_append (y y' : List (Sym P Λ)) :
    letters (y ++ y') = letters y ++ letters y' := by
  induction y with
  | nil => rfl
  | cons c y ih => cases c <;> simp [ih]

/-- `π` of a word of letters is the word itself. -/
@[simp] theorem letters_map_letter (w : List Λ) : letters (w.map (Sym.letter (P := P))) = w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [ih]

variable (B : PartialAutomaton P Λ)

open Classical in
/-- The token automaton over the symbols: the root and the states of `P`. From the root the marker
`m_p` leads to `p`. From a state `p` a letter `a` leads to `γ(p, a)` when that is defined, and a
marker `m_r` with `r ≠ p` leads back to `p`. Every state of `P` accepts and the root does not. -/
noncomputable def symAut : Automaton (Sym P Λ) (Option P) Unit where
  step
    | none, .marker p => some (some p)
    | none, .letter _ => none
    | some p, .letter a => (B.step p a).map some
    | some p, .marker r => if r = p then none else some (some p)
  init := none
  accept q := q.map fun _ ↦ ()

/-- The initial state of the token automaton over the symbols is the root. -/
@[simp] theorem symAut_init : (symAut B).init = none := rfl

/-- From the root the marker `m_p` leads to `p`. -/
theorem symAut_step_root_marker (p : P) : (symAut B).step none (.marker p) = some (some p) := rfl

/-- No letter leaves the root. -/
theorem symAut_step_root_letter (a : Λ) : (symAut B).step none (.letter a) = none := rfl

/-- From a state `p` a letter `a` leads to `γ(p, a)`, and nowhere when that is undefined. -/
theorem symAut_step_letter (p : P) (a : Λ) :
    (symAut B).step (some p) (.letter a) = (B.step p a).map some := rfl

/-- From a state `p` its own marker `m_p` leads nowhere. -/
theorem symAut_step_marker_self (p : P) : (symAut B).step (some p) (.marker p) = none := by
  simp [symAut]

/-- From a state `p` a marker `m_r` with `r ≠ p` leads back to `p`. -/
theorem symAut_step_marker {p r : P} (h : r ≠ p) :
    (symAut B).step (some p) (.marker r) = some (some p) := by
  simp [symAut, h]

/-- Nothing enters the root. -/
theorem symAut_step_ne_root (s : Option P) (c : Sym P Λ) : (symAut B).step s c ≠ some none := by
  rcases s with _ | p <;> rcases c with a | r
  · simp [symAut_step_root_letter]
  · simp [symAut_step_root_marker]
  · rw [symAut_step_letter]
    cases B.step p a <;> simp
  · by_cases h : r = p
    · rw [h, symAut_step_marker_self]
      simp
    · rw [symAut_step_marker B h]
      simp

/-- The states of `P` accept and the root does not. -/
theorem symAut_accepting {s : Option P} : (symAut B).Accepting s ↔ ∃ p, s = some p := by
  cases s with
  | none =>
    constructor
    · rintro ⟨t, h⟩
      cases h
    · rintro ⟨p, h⟩
      cases h
  | some p => exact ⟨fun _ ↦ ⟨p, rfl⟩, fun _ ↦ ⟨(), rfl⟩⟩

/-- A run from a state of `P`: the letters move the state as `γ` does, the markers leave it where it
is, and no marker on the way is the marker of the state the run is in. -/
theorem symAut_run {p : P} {z : List (Sym P Λ)} {s : Option P}
    (h : (symAut B).run (some p) z = some s) :
    ∃ q, s = some q ∧ B.run p (letters z) = some q ∧
      ∀ z₁ r z₂, z = z₁ ++ .marker r :: z₂ → B.run p (letters z₁) ≠ some r := by
  induction z generalizing p with
  | nil =>
    rw [Automaton.run_nil, Option.some.injEq] at h
    exact ⟨p, h.symm, rfl, fun z₁ r z₂ hz ↦ by simp at hz⟩
  | cons c z ih =>
    obtain ⟨s', hs', hrun⟩ := (symAut B).run_cons_eq_some.1 h
    cases c with
    | letter a =>
      rw [symAut_step_letter] at hs'
      obtain ⟨p', hp', rfl⟩ := Option.map_eq_some_iff.1 hs'
      obtain ⟨q, rfl, hq, hno⟩ := ih hrun
      refine ⟨q, rfl, by rw [letters_cons_letter, B.run_cons, hp']; exact hq, ?_⟩
      intro z₁ r z₂ hz
      cases z₁ with
      | nil => simp at hz
      | cons d z₁ =>
        rw [List.cons_append, List.cons.injEq] at hz
        obtain ⟨rfl, rfl⟩ := hz
        rw [letters_cons_letter, B.run_cons, hp']
        exact hno _ _ _ rfl
    | marker r' =>
      by_cases hr : r' = p
      · rw [hr, symAut_step_marker_self] at hs'
        cases hs'
      · rw [symAut_step_marker B hr, Option.some.injEq] at hs'
        subst hs'
        obtain ⟨q, rfl, hq, hno⟩ := ih hrun
        refine ⟨q, rfl, by rwa [letters_cons_marker], ?_⟩
        intro z₁ r z₂ hz
        cases z₁ with
        | nil =>
          rw [List.nil_append, List.cons.injEq] at hz
          obtain ⟨hz, -⟩ := hz
          cases hz
          rw [letters_nil, B.run_nil, Ne, Option.some.injEq]
          exact fun h ↦ hr h.symm
        | cons d z₁ =>
          rw [List.cons_append, List.cons.injEq] at hz
          obtain ⟨rfl, rfl⟩ := hz
          rw [letters_cons_marker]
          exact hno _ _ _ rfl

/-! ### The scans of the token automaton over the symbols -/

/-- Every state of `P` accepts, with the one token kind. -/
theorem symAut_accept_some (q : P) : (symAut B).accept (some q) = some () := rfl

/-- A token boundary at or after the end of the first token is a token boundary of the rest of the
input. -/
theorem boundary_drop_of_longestMatch {α σ τ : Type*} {A : Automaton α σ τ} {w : List α} {n s : ℕ}
    {t : τ} (hl : A.LongestMatch w n t) (h : A.Boundary w (n + s)) :
    A.Boundary (w.drop n) s := by
  obtain ⟨k, hk⟩ := h
  cases k with
  | zero =>
    have := hl.1.pos
    rw [offs_zero] at hk
    omega
  | succ k =>
    rw [offs_succ hl] at hk
    exact ⟨k, by omega⟩

/-- No token begins at a letter. -/
theorem symAut_tok_letter (a : Λ) (y : List (Sym P Λ)) : (symAut B).tok (.letter a :: y) = [] := by
  refine tok_of_no_match fun n t h ↦ ?_
  obtain ⟨q', hq', -⟩ := matchFrom_cons.1 h
  rw [symAut_init, symAut_step_root_letter] at hq'
  cases hq'

/-- The first token of an input that begins with the marker `m_p`: it enters `p` and ends at the end
of the input or before the first symbol that the state `q` it has reached does not read, which is
the marker `m_q` or a letter at which `γ(q, ·)` is undefined. -/
theorem first_token (p : P) (y : List (Sym P Λ)) :
    ∃ z rest q, y = z ++ rest ∧ (symAut B).LongestMatch (.marker p :: y) (z.length + 1) () ∧
      (symAut B).run (some p) z = some (some q) ∧
      (rest = [] ∨ (∃ r', rest = .marker q :: r') ∨
        ∃ a r', rest = .letter a :: r' ∧ B.step q a = none) := by
  have hm : (symAut B).Match (.marker p :: y) 1 () :=
    matchFrom_cons.2 ⟨some p, rfl, Or.inl ⟨rfl, rfl⟩⟩
  rcases (symAut B).tok_cases (.marker p :: y) with ⟨-, hno⟩ | ⟨n, t, hl, -⟩
  · exact absurd hm (hno 1 ())
  · obtain ⟨hpos, hle, qa, hrun, hacc⟩ := hl.1
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [List.take_succ_cons] at hrun
    obtain ⟨s', hs', hrun'⟩ := (symAut B).run_cons_eq_some.1 hrun
    rw [symAut_init, symAut_step_root_marker, Option.some.injEq] at hs'
    subst hs'
    obtain ⟨q, rfl, -, -⟩ := symAut_run B hrun'
    obtain ⟨z, rest, rfl, hz⟩ : ∃ z rest, y = z ++ rest ∧ z.length = n :=
      ⟨y.take n, y.drop n, (List.take_append_drop n y).symm, by
        rw [List.length_take]
        simp only [List.length_cons] at hle
        omega⟩
    subst hz
    rw [List.take_left] at hrun'
    refine ⟨z, rest, q, rfl, hl, hrun', ?_⟩
    rcases rest with _ | ⟨c, r'⟩
    · exact Or.inl rfl
    · right
      have hstep : (symAut B).step (some q) c = none := by
        cases hc : (symAut B).step (some q) c with
        | none => rfl
        | some s =>
          exfalso
          have hs : ∃ q', s = some q' := by
            cases s with
            | none => exact absurd hc (symAut_step_ne_root B _ _)
            | some q' => exact ⟨q', rfl⟩
          obtain ⟨q', rfl⟩ := hs
          have hm' : (symAut B).Match (.marker p :: (z ++ c :: r')) (z.length + 1 + 1) () := by
            refine ⟨Nat.succ_pos _, by simp, some q', ?_, rfl⟩
            have htake : (Sym.marker p :: (z ++ c :: r')).take
              (z.length + 1 + 1) = .marker p :: (z ++ [c]) := by
              rw [List.take_succ_cons, List.take_append, List.take_of_length_le (Nat.le_succ _)]
              simp
            rw [htake]
            exact (symAut B).run_cons_eq_some.2 ⟨some p, rfl,
              (symAut B).run_append_eq_some.2
                ⟨some q, hrun', (symAut B).run_cons_eq_some.2 ⟨_, hc, rfl⟩⟩⟩
          have := hl.2 _ _ hm'
          omega
      cases c with
      | letter a =>
        refine Or.inr ⟨a, r', rfl, ?_⟩
        rw [symAut_step_letter] at hstep
        cases hq : B.step q a with
        | none => rfl
        | some q' => rw [hq] at hstep; cases hstep
      | marker r =>
        refine Or.inl ⟨r', ?_⟩
        by_cases hr : r = q
        · rw [hr]
        · rw [symAut_step_marker B hr] at hstep
          cases hstep

/-- An input that begins with the marker `m_p` is completely tokenizable exactly when `γ(p, π(y))`
is defined for the rest `y` of the input. -/
theorem complete_marker_cons (p : P) (y : List (Sym P Λ)) :
    (symAut B).Complete (.marker p :: y) ↔ ∃ q, B.run p (letters y) = some q := by
  induction hn : y.length using Nat.strongRecOn generalizing p y with
  | ind m ih =>
    obtain ⟨z, rest, q, rfl, hl, hrun, hrest⟩ := first_token B p y
    obtain ⟨q', hq', hq, -⟩ := symAut_run B hrun
    cases hq'
    have hcon := con_of_longestMatch hl
    have hdrop : (Sym.marker p :: (z ++ rest)).drop (z.length + 1) = rest := by simp
    rw [hdrop] at hcon
    rw [Complete, hcon, letters_append, B.run_append, hq]
    simp only [List.length_cons, List.length_append, Option.bind_some]
    rcases hrest with rfl | ⟨r', rfl⟩ | ⟨a, r', rfl, ha⟩
    · simp [con]
    · have := ih r'.length (by simp at hn; omega) q r' rfl
      rw [letters_cons_marker, ← this, Complete]
      simp only [List.length_cons]
      omega
    · rw [con, symAut_tok_letter, letters_cons_letter, B.run_cons, ha]
      simp

/-- A completely tokenizable input that is not empty begins with a marker. -/
theorem exists_marker_of_complete {c : Sym P Λ} {y : List (Sym P Λ)}
    (h : (symAut B).Complete (c :: y)) :
    ∃ p, c = .marker p := by
  cases c with
  | marker p => exact ⟨p, rfl⟩
  | letter a =>
    rw [Complete, con, symAut_tok_letter] at h
    simp at h

/-- A token begins at a symbol `c` of the rest `y₁ c y₂` of an input that begins with the marker
`m_p` exactly when `c` is the marker of the state reached by the letters before it. The letters up
to `c` are assumed to be defined at `p`, which holds in every completely tokenizable input. -/
theorem boundary_marker_iff (p : P) (y₁ : List (Sym P Λ)) (c : Sym P Λ) (y₂ : List (Sym P Λ))
    (hdef : ∃ q, B.run p (letters (y₁ ++ [c])) = some q) :
    (symAut B).Boundary (.marker p :: (y₁ ++ c :: y₂)) (y₁.length + 1) ↔
      ∃ r, c = .marker r ∧ B.run p (letters y₁) = some r := by
  induction hn : y₁.length using Nat.strongRecOn generalizing p y₁ with
  | ind m ih =>
    subst hn
    obtain ⟨z, rest, q, hy, hl, hrun, hrest⟩ := first_token B p (y₁ ++ c :: y₂)
    obtain ⟨q', hq', hq, hno⟩ := symAut_run B hrun
    cases hq'
    obtain ⟨qd, hqd⟩ := hdef
    -- the token ends exactly before `c`
    have hend : z = y₁ → rest = c :: y₂ →
        ((symAut B).Boundary (.marker p :: (y₁ ++ c :: y₂)) (y₁.length + 1) ↔
        ∃ r, c = .marker r ∧ B.run p (letters y₁) = some r) := by
      rintro rfl rfl
      have hb : (symAut B).Boundary (.marker p :: (z ++ c :: y₂)) (z.length + 1) :=
        Boundary.shift (s := 0) hl (boundary_zero _)
      refine ⟨fun _ ↦ ?_, fun _ ↦ hb⟩
      rcases hrest with h | ⟨r', h⟩ | ⟨a, r', h, ha⟩
      · cases h
      · cases h
        exact ⟨q, rfl, hq⟩
      · cases h
        rw [letters_append, B.run_append, hq, letters_cons_letter,
          letters_nil, Option.bind_some, B.run_cons,
          ha] at hqd
        cases hqd
    rcases List.append_eq_append_iff.1 hy with ⟨a', rfl, ha'⟩ | ⟨c', rfl, hc'⟩
    · rcases a' with _ | ⟨d, a''⟩
      · rw [List.nil_append] at ha'
        exact hend (List.append_nil _) ha'.symm
      · rw [List.cons_append, List.cons.injEq] at ha'
        obtain ⟨rfl, rfl⟩ := ha'
        have hcov : (symAut B).Covers (.marker p :: (y₁ ++ c :: (a'' ++ rest))) 0 (y₁.length + 1) :=
          Covers.of_match (boundary_zero _) hl.1 (Nat.zero_le _) (by simp)
        constructor
        · intro hb
          exact absurd hb (hcov.not_boundary (Nat.succ_pos _) (Nat.le_refl _))
        · rintro ⟨r, rfl, hr⟩
          exact absurd hr (hno _ _ _ rfl)
    · rcases c' with _ | ⟨d, c''⟩
      · rw [List.nil_append] at hc'
        exact hend (List.append_nil _).symm hc'
      · subst hc'
        rw [List.append_assoc, List.cons_append, letters_append,
          B.run_append, hq, Option.bind_some] at hqd
        rcases hrest with h | ⟨r', h⟩ | ⟨a, r', h, ha⟩
        · cases h
        · rw [List.cons_append, List.cons.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          rw [letters_cons_marker] at hqd
          have hlen : c''.length < (z ++ Sym.marker q :: c'').length := by
            simp
            omega
          have hih := ih c''.length hlen q c'' ⟨qd, hqd⟩ rfl
          rw [letters_append, letters_cons_marker, B.run_append, hq, Option.bind_some, ← hih]
          have hdrop : (Sym.marker p :: (z ++ .marker q :: (c'' ++ c :: y₂))).drop (z.length + 1) =
              .marker q :: (c'' ++ c :: y₂) := by simp
          have hidx : (z ++ Sym.marker q :: c'').length + 1 = z.length + 1 + (c''.length + 1) := by
            simp
            omega
          rw [hidx]
          rw [List.append_assoc, List.cons_append] at hl ⊢
          constructor
          · intro hb
            have := boundary_drop_of_longestMatch hl hb
            rwa [hdrop] at this
          · intro hb
            refine Boundary.shift hl ?_
            rwa [hdrop]
        · rw [List.cons_append, List.cons.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          rw [letters_cons_letter, B.run_cons, ha] at hqd
          cases hqd

/-- In a completely tokenizable input a token begins only at a marker. -/
theorem exists_marker_of_boundary {y₁ : List (Sym P Λ)} {c : Sym P Λ} {y₂ : List (Sym P Λ)}
    (hx : (symAut B).Complete (y₁ ++ c :: y₂))
    (hb : (symAut B).Boundary (y₁ ++ c :: y₂) y₁.length) :
    ∃ r, c = .marker r := by
  rcases y₁ with _ | ⟨d, y₁⟩
  · exact exists_marker_of_complete B hx
  · obtain ⟨p, rfl⟩ := exists_marker_of_complete B hx
    obtain ⟨q, hq⟩ := (complete_marker_cons B p (y₁ ++ c :: y₂)).1 hx
    have hdef : ∃ q, B.run p (letters (y₁ ++ [c])) = some q := by
      have : y₁ ++ c :: y₂ = (y₁ ++ [c]) ++ y₂ := by simp
      rw [this, letters_append] at hq
      exact B.run_prefix hq
    obtain ⟨r, hr, -⟩ := (boundary_marker_iff B p y₁ c y₂ hdef).1 hb
    exact ⟨r, hr⟩

/-- The root does not accept. -/
theorem symAut_not_accepting_init : ¬ (symAut B).Accepting (symAut B).init := by
  rw [symAut_accepting]
  rintro ⟨p, h⟩
  cases h

/-- No run of positive length ends in the root. -/
theorem symAut_run_ne_root {s : Option P} {u : List (Sym P Λ)} (hu : u ≠ []) :
    (symAut B).run s u ≠ some none := by
  induction u generalizing s with
  | nil => exact absurd rfl hu
  | cons c u ih =>
    intro h
    obtain ⟨s', hs', hrun⟩ := (symAut B).run_cons_eq_some.1 h
    rcases u with _ | ⟨d, u⟩
    · rw [Automaton.run_nil, Option.some.injEq] at hrun
      exact symAut_step_ne_root B s c (hrun ▸ hs')
    · exact ih (List.cons_ne_nil d u) hrun

/-- The root is not re-entrant. -/
theorem symAut_not_reEntrant : ¬ (symAut B).ReEntrant := by
  rintro ⟨u, hu, h⟩
  exact symAut_run_ne_root B hu h.run

/-- Every state is live, as soon as the partial automaton has a state. -/
theorem symAut_live [Nonempty P] (s : Option P) : (symAut B).Live s := by
  cases s with
  | none =>
    obtain ⟨p⟩ := ‹Nonempty P›
    exact ⟨reachable_init _, [.marker p], some p, rfl, (symAut_accepting B).2 ⟨p, rfl⟩⟩
  | some p => exact ⟨⟨[.marker p], rfl⟩, Accepting.coAcc ((symAut_accepting B).2 ⟨p, rfl⟩)⟩

/-- A word of rank one, read after any symbol of a completely tokenizable input, is followed by a
token boundary when the marker of the state it leads to comes next. -/
theorem boundary_of_rankOneTo {w : List Λ} {r : P} (hw : B.RankOneTo w r) {u : List (Sym P Λ)}
    {c : Sym P Λ} {v : List (Sym P Λ)}
    (hx : (symAut B).Complete (u ++ c :: (w.map .letter ++ .marker r :: v))) :
    (symAut B).Boundary (u ++ c :: (w.map .letter ++ .marker r :: v))
      (u.length + 1 + w.length) := by
  obtain ⟨d, t, ht⟩ : ∃ d t, u ++ [c] = d :: t := by
    rcases u with _ | ⟨d, u⟩
    · exact ⟨c, [], rfl⟩
    · exact ⟨d, u ++ [c], rfl⟩
  have hlen : u.length + 1 = t.length + 1 := by
    have := congrArg List.length ht
    simpa using this
  have hxe : u ++ c :: (w.map .letter ++ .marker r :: v) =
    d :: ((t ++ w.map .letter) ++ .marker r :: v) := by
    have h1 : u ++ c :: (w.map .letter ++ .marker r :: v) =
      (u ++ [c]) ++ (w.map .letter ++ .marker r :: v) := by
      simp
    rw [h1, ht]
    simp
  rw [hxe] at hx ⊢
  obtain ⟨p, rfl⟩ := exists_marker_of_complete B hx
  obtain ⟨q, hq⟩ := (complete_marker_cons B p _).1 hx
  rw [letters_append] at hq
  obtain ⟨q', hq'⟩ := B.run_prefix hq
  have hr : B.run p (letters (t ++ w.map .letter)) = some r := by
    rw [hq']
    rw [letters_append, letters_map_letter, B.run_append] at hq'
    cases hp' : B.run p (letters t) with
    | none => rw [hp'] at hq'; cases hq'
    | some p' =>
      rw [hp', Option.bind_some] at hq'
      rw [hw.2 p' q' hq']
  have hidx : u.length + 1 + w.length = (t ++ w.map (Sym.letter (P := P))).length + 1 := by
    simp
    omega
  rw [hidx]
  exact (boundary_marker_iff B p _ _ _ ⟨r, by simpa using hr⟩).2 ⟨r, rfl, hr⟩

/-! ### The code `1^i 0` -/

/-- The codeword `1^i 0` of symbol number `i`, with `true` for the byte `1`. -/
def codeword (i : ℕ) : List Bool := List.replicate i true ++ [false]

/-- The codeword of symbol number `0` is `0`. -/
theorem codeword_zero : codeword 0 = [false] := rfl

/-- The codeword `1^(i+1) 0` is `1` followed by `1^i 0`. -/
theorem codeword_succ (i : ℕ) : codeword (i + 1) = true :: codeword i := rfl

/-- No codeword is empty. -/
theorem codeword_ne_nil (i : ℕ) : codeword i ≠ [] := by simp [codeword]

/-- No codeword is a prefix of another. -/
theorem eq_of_codeword_prefix {i j : ℕ} (h : codeword i <+: codeword j) : i = j := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => rfl
    | succ j =>
      rw [codeword_zero, codeword_succ, List.cons_prefix_cons] at h
      exact absurd h.1 (by decide)
  | succ i ih =>
    cases j with
    | zero =>
      rw [codeword_zero, codeword_succ, List.cons_prefix_cons] at h
      exact absurd h.1 (by decide)
    | succ j =>
      rw [codeword_succ, codeword_succ, List.cons_prefix_cons] at h
      rw [ih h.2]

/-- A byte `0` in a word that begins with a codeword: it ends that codeword or lies after it. -/
theorem codeword_append_eq {i : ℕ} {t a b : List Bool} (h : codeword i ++ t = a ++ false :: b) :
    (a ++ [false] = codeword i ∧ t = b) ∨ ∃ a', a = codeword i ++ a' ∧ t = a' ++ false :: b := by
  induction i generalizing a with
  | zero =>
    rcases a with _ | ⟨d, a⟩
    · simp only [codeword_zero, List.cons_append, List.nil_append, List.cons.injEq] at h
      exact Or.inl ⟨rfl, h.2⟩
    · simp only [codeword_zero, List.cons_append, List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Or.inr ⟨a, rfl, rfl⟩
  | succ i ih =>
    rcases a with _ | ⟨d, a⟩
    · rw [codeword_succ, List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd h.1 (by decide)
    · rw [codeword_succ, List.cons_append, List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      rcases ih h with ⟨h1, h2⟩ | ⟨a', rfl, h2⟩
      · exact Or.inl ⟨by rw [codeword_succ, ← h1, List.cons_append], h2⟩
      · exact Or.inr ⟨a', rfl, h2⟩

variable (num : Sym P Λ → ℕ)

/-- The encoding of the symbols: symbol number `i` is written `1^i 0`. -/
def enc (c : Sym P Λ) : List Bool := codeword (num c)

/-- The code as a decoding map. -/
noncomputable abbrev dec : List Bool → Option (Sym P Λ) := decOfEnc (enc num)

variable {num}

/-- The encoding of every symbol is non-empty. -/
theorem enc_ne_nil (c : Sym P Λ) : enc num c ≠ [] := codeword_ne_nil _

/-- Under an injective numbering, the encoding of a symbol is a prefix of the encoding of another
only when the two symbols are equal. -/
theorem eq_of_enc_prefix (hnum : Function.Injective num) (c c' : Sym P Λ)
    (h : enc num c <+: enc num c') :
    c = c' :=
  hnum (eq_of_codeword_prefix h)

/-- Under an injective numbering, the encoding of the symbols is injective. -/
theorem enc_injective (hnum : Function.Injective num) : Function.Injective (enc num) := fun c c' h ↦
  eq_of_enc_prefix hnum c c' (h ▸ List.prefix_refl _)

/-- The code `1^i 0` is a prefix code. -/
theorem isCode_dec (hnum : Function.Injective num) : IsCode (dec num) :=
  isCode_decOfEnc enc_ne_nil (eq_of_enc_prefix hnum)

/-- Under an injective numbering, the encoding of a word of symbols is a coding of it under the code
`1^i 0`. -/
theorem coded_encode (hnum : Function.Injective num) (y : List (Sym P Λ)) :
    Coded (dec num) (encode (enc num) y) y :=
  (coded_decOfEnc (enc_injective hnum)).2 rfl

/-- Under an injective numbering, the codeword of a symbol decodes to that symbol. -/
theorem dec_enc (hnum : Function.Injective num) (c : Sym P Λ) : dec num (enc num c) = some c :=
  (decOfEnc_eq_some (enc_injective hnum)).2 rfl

/-- Every symbol has a codeword. -/
theorem dec_covers (hnum : Function.Injective num) (q : Option P) (g : Sym P Λ) (q' : Option P)
    (_ : (symAut B).step q g = some q') : ∃ k, dec num k = some g :=
  ⟨enc num g, dec_enc hnum g⟩

/-- In a coding every byte `0` ends a codeword: a coding cut after a byte `0` is cut at a codeword
boundary. -/
theorem encode_eq_append_false {y : List (Sym P Λ)} {a b : List Bool}
    (h : encode (enc num) y = a ++ false :: b) :
    ∃ y₁ c y₂, y = y₁ ++ c :: y₂ ∧
      encode (enc num) (y₁ ++ [c]) = a ++ [false] ∧ encode (enc num) y₂ = b := by
  induction y generalizing a with
  | nil =>
    rw [encode_nil] at h
    exact absurd h (by simp)
  | cons c y ih =>
    rw [encode_cons] at h
    rcases codeword_append_eq h with ⟨h1, h2⟩ | ⟨a', rfl, h2⟩
    · exact ⟨[], c, y, rfl, by simp [h1, enc], h2⟩
    · obtain ⟨y₁, c', y₂, rfl, h3, h4⟩ := ih h2
      exact ⟨c :: y₁, c', y₂, rfl,
        by rw [List.cons_append, encode_cons, h3, List.append_assoc, enc], h4⟩

/-! ### The token automaton over `0` and `1` -/

variable (num) in
/-- The token automaton of the construction, over the bytes `0` and `1`, which are `false` and
`true`: the token automaton over the symbols with every symbol written as its codeword, so that
under the root and under each state of `P` a chain of states that do not accept reads the bytes `1`
of a codeword and the byte `0` then leads to the target of the symbol. It has one token kind. -/
noncomputable def tokAut : Automaton Bool {s // (symAut B).Used (dec num) s} Unit :=
  (symAut B).codedTrie (dec num)

variable (num) in
/-- The window `0 c(w m_r)` of the forward direction. -/
def window (w : List Λ) (r : P) : List Bool :=
  false :: encode (enc num) (w.map .letter ++ [.marker r])

variable (num) in
/-- The origin of the window `0 c(w m_r)`: the offset of the first byte of `c(m_r)`. -/
def origin (w : List Λ) : ℕ := (encode (enc num) (w.map .letter)).length + 1

/-- The root does not accept. -/
theorem tokAut_not_accepting_init : ¬ (tokAut B num).Accepting (tokAut B num).init := fun h ↦
  symAut_not_accepting_init B (coded_accepting_init.1 (codedTrie_accepting.1 h))

/-- The accepting states are the states of `P`. -/
theorem tokAut_accepting {s : {s // (symAut B).Used (dec num) s}} :
    (tokAut B num).Accepting s ↔ ∃ p, s.1 = (some p, []) := by
  obtain ⟨⟨q, k⟩, hs⟩ := s
  rw [tokAut, codedTrie_accepting, coded_accepting, symAut_accepting]
  constructor
  · rintro ⟨rfl, p, rfl⟩
    exact ⟨p, rfl⟩
  · rintro ⟨p, h⟩
    cases h
    exact ⟨rfl, p, rfl⟩

/-- Nothing enters the root. -/
theorem tokAut_step_ne_init (s : {s // (symAut B).Used (dec num) s}) (c : Bool) :
    (tokAut B num).step s c ≠ some (tokAut B num).init := by
  intro h
  obtain ⟨⟨q, k⟩, hs⟩ := s
  have h' : ((symAut B).coded (dec num)).step (q, k) c = some (none, []) := by
    unfold tokAut codedTrie at h
    exact restrict_step.1 h
  rcases coded_step_eq_some.1 h' with ⟨g, -, hg, -⟩ | ⟨-, -, -, hk⟩
  · exact symAut_step_ne_root B q g hg
  · simp at hk

/-- The root is not re-entrant. -/
theorem tokAut_not_reEntrant (hnum : Function.Injective num) : ¬ (tokAut B num).ReEntrant := by
  rw [tokAut, codedTrie_reEntrant, coded_reEntrant (isCode_dec hnum) (dec_covers B hnum)]
  exact symAut_not_reEntrant B

/-- Every state is live, as soon as the partial automaton has a state. -/
theorem tokAut_live [Nonempty P] (hnum : Function.Injective num)
    (s : {s // (symAut B).Used (dec num) s}) :
    (tokAut B num).Live s :=
  codedTrie_live_all (isCode_dec hnum) (dec_covers B hnum) (symAut_live B) s

/-! ### The forward direction -/

/-- The window `0 c(w m_r)` is as long as its origin plus the codeword of `m_r`. -/
theorem length_window (w : List Λ) (r : P) :
    (window num w r).length = origin num w + (enc num (.marker r)).length := by
  simp [window, origin]
  omega

/-- The forward direction: if `w` has rank one and leads to `r`, then the window `0 c(w m_r)` with
its origin at the first byte of `c(m_r)` is a witnessed certified split window of the coded
automaton. -/
theorem coded_witnessed_of_rankOneTo (hnum : Function.Injective num) {w : List Λ} {r : P}
    (hw : B.RankOneTo w r) :
    ((symAut B).coded (dec num)).Witnessed (window num w r) (origin num w) := by
  have hc := isCode_dec hnum
  have hpos : 0 < (enc num (.marker r)).length := List.length_pos_iff.2 (enc_ne_nil _)
  refine ⟨⟨by rw [length_window]; omega, fun ub vb hx ↦ ?_⟩, ?_⟩
  · obtain ⟨y, hy, hyc⟩ := (coded_complete hc).1 hx
    have hxe := (coded_decOfEnc (enc_injective hnum)).1 hy
    have hxe' : encode (enc num) y =
        ub ++ false :: (encode (enc num) (w.map .letter ++ [.marker r]) ++ vb) := by
      rw [← hxe]
      simp [window]
    obtain ⟨y₁, c, y₂, rfl, h1, h2⟩ := encode_eq_append_false hxe'
    obtain ⟨v, rfl, hv⟩ := (coded_encode hnum _).cancel_left hc (h2 ▸ coded_encode hnum y₂)
    have hyc' : (symAut B).Complete (y₁ ++ c :: (w.map .letter ++ .marker r :: v)) := by
      simpa using hyc
    have hb := boundary_of_rankOneTo B hw hyc'
    have hyeq : y₁ ++ c :: (w.map .letter ++ [.marker r] ++ v) =
        (y₁ ++ [c] ++ w.map .letter) ++ .marker r :: v := by simp
    have hyeq' : y₁ ++ c :: (w.map .letter ++ .marker r :: v) =
        (y₁ ++ [c] ++ w.map .letter) ++ .marker r :: v := by simp
    rw [hyeq] at hy hyc
    rw [hyeq'] at hb
    have hj : y₁.length + 1 + w.length = (y₁ ++ [c] ++ w.map (Sym.letter (P := P))).length := by
      simp
      omega
    rw [hj] at hb
    have hlen0 : (encode (enc num) (y₁ ++ [c] ++ w.map .letter)).length =
      ub.length + origin num w := by
      rw [encode_append, h1]
      simp [origin]
    have hx0 : ub ++ window num w r ++ vb =
        encode (enc num) (y₁ ++ [c] ++ w.map .letter) ++ (enc num (.marker r) ++ vb) := by
      rw [encode_append, h1]
      simp [window]
    generalize y₁ ++ [c] ++ w.map (Sym.letter (P := P)) = y₀ at hy hyc hb hlen0 hx0
    have hcov : (symAut B).Covers (y₀ ++ .marker r :: v) y₀.length y₀.length := by
      rcases (boundary_iff_begins hyc).1 hb with h | h
      · exact h
      · exact absurd h (by simp)
    have hp0 : codePos (dec num) (ub ++ window num w r ++ vb) y₀.length =
      ub.length + origin num w := by
      rw [hx0, (coded_encode hnum y₀).codePos_length hc, hlen0]
    have hp1 : codePos (dec num) (ub ++ window num w r ++ vb) (y₀.length + 1) =
        ub.length + (window num w r).length := by
      have hx1 : ub ++ window num w r ++ vb = encode (enc num) (y₀ ++ [.marker r]) ++ vb := by
        rw [hx0]
        simp
      have hl1 : y₀.length + 1 = (y₀ ++ [Sym.marker r]).length := by simp
      rw [hx1, hl1, (coded_encode hnum _).codePos_length hc,
        encode_append, List.length_append, hlen0,
        length_window]
      simp
      omega
    have hlw := length_window (num := num) w r
    have key := (hy.covers_iff hc (s := y₀.length) (p := y₀.length)
      (i := ub.length + (window num w r).length - 1) (Nat.le_refl _) (by simp) (by rw [hp0]; omega)
      (by rw [hp1]; omega)).2 hcov
    rw [hp0] at key
    exact key
  · obtain ⟨⟨p, hp⟩, -⟩ := hw
    have hyc : (symAut B).Complete (.marker p :: (w.map .letter ++ [.marker r])) :=
      (complete_marker_cons B p _).2 ⟨r, by simpa using hp⟩
    have hxc := ((coded_encode hnum _).complete_iff hc).2 hyc
    refine ⟨List.replicate (num (.marker p)) true, [], ?_⟩
    have he : List.replicate (num (.marker p)) true ++ window num w r ++ [] =
        encode (enc num) (.marker p :: (w.map .letter ++ [.marker r])) := by
      simp [window, enc, codeword]
    rw [he]
    exact hxc

/-- The forward direction for the token automaton. -/
theorem witnessed_of_rankOneTo (hnum : Function.Injective num) {w : List Λ} {r : P}
    (hw : B.RankOneTo w r) :
    (tokAut B num).Witnessed (window num w r) (origin num w) :=
  codedTrie_witnessed.2 (coded_witnessed_of_rankOneTo B hnum hw)

/-! ### The converse -/

/-- The converse: a witnessed certified split window of the coded automaton gives a word of rank
one. Take an occurrence in a completely tokenizable input, the coding of `y₁ m_r y₂` with the marker
`m_r` at the origin; the word is `π(y₁ y₂)`. -/
theorem exists_rankOne_of_coded_witnessed (hnum : Function.Injective num) {W : List Bool} {o : ℕ}
    (h : ((symAut B).coded (dec num)).Witnessed W o) : ∃ w, B.RankOne w := by
  have hc := isCode_dec hnum
  obtain ⟨⟨ho, hcert⟩, ub, vb, hx⟩ := h
  obtain ⟨y, hy, hyc⟩ := (coded_complete hc).1 hx
  obtain ⟨j, hbj, hj⟩ := hy.exists_of_boundary hc (hcert ub vb hx).boundary
  have hjy : j < y.length := by
    by_contra hge
    rw [hy.codePos_of_le hc (Nat.le_of_not_lt hge)] at hj
    simp at hj
    omega
  obtain ⟨y₁, c, y₂, rfl, rfl⟩ : ∃ y₁ c y₂, y = y₁ ++ c :: y₂ ∧ y₁.length = j :=
    ⟨y.take j, y[j], y.drop (j + 1),
      by rw [← List.drop_eq_getElem_cons hjy, List.take_append_drop], by
      rw [List.length_take]
      omega⟩
  obtain ⟨r, rfl⟩ := exists_marker_of_boundary B hyc hbj
  -- at every state where the word is defined, the letters before the marker lead to `r`
  have key : ∀ p q, B.run p (letters y₁ ++ letters y₂) = some q →
    B.run p (letters y₁) = some r := by
    intro p q hpq
    have hyc' : (symAut B).Complete (.marker p :: (y₁ ++ .marker r :: y₂)) :=
      (complete_marker_cons B p _).2 ⟨q, by simpa using hpq⟩
    have hy' : Coded (dec num) (enc num (.marker p) ++ (ub ++ W ++ vb))
      (.marker p :: (y₁ ++ .marker r :: y₂)) :=
      .cons (dec_enc hnum _) hy
    have hx' : ((symAut B).coded (dec num)).Complete ((enc num (.marker p) ++ ub) ++ W ++ vb) := by
      have := (hy'.complete_iff hc).2 hyc'
      simpa using this
    have hb := (hcert _ vb hx').boundary
    have hpos : codePos (dec num) (enc num (.marker p) ++ (ub ++ W ++ vb)) (y₁.length + 1) =
        (enc num (Sym.marker p) ++ ub).length + o := by
      rw [codePos_succ_append hc (dec_enc hnum _), hj, List.length_append]
      omega
    have hb' : (symAut B).Boundary (.marker p :: (y₁ ++ .marker r :: y₂)) (y₁.length + 1) := by
      refine (hy'.boundary_iff hc (j := y₁.length + 1) (by simp)).1 ?_
      rw [hpos]
      simpa using hb
    obtain ⟨r', hr', hrun⟩ :=
      (boundary_marker_iff B p y₁ (.marker r) y₂ (by simpa using B.run_prefix hpq)).1 hb'
    cases hr'
    exact hrun
  -- the word is defined at some state
  obtain ⟨p₀, q₀, h₀⟩ : ∃ p q, B.run p (letters y₁ ++ letters y₂) = some q := by
    rcases y₁ with _ | ⟨d, y₁⟩
    · obtain ⟨q, hq⟩ := (complete_marker_cons B r y₂).1 hyc
      exact ⟨r, q, hq⟩
    · obtain ⟨p, rfl⟩ := exists_marker_of_complete B hyc
      obtain ⟨q, hq⟩ := (complete_marker_cons B p (y₁ ++ .marker r :: y₂)).1 hyc
      exact ⟨p, q, by simpa using hq⟩
  have hto : ∀ p q, B.run p (letters y₁ ++ letters y₂) = some q →
    B.run r (letters y₂) = some q := by
    intro p q hpq
    have := key p q hpq
    rwa [B.run_append, this, Option.bind_some] at hpq
  refine ⟨letters y₁ ++ letters y₂, q₀, ⟨p₀, h₀⟩, fun p q hpq ↦ ?_⟩
  have h1 := hto p q hpq
  rw [hto p₀ q₀ h₀, Option.some.injEq] at h1
  exact h1.symm

/-- The converse for the token automaton. -/
theorem exists_rankOne_of_witnessed (hnum : Function.Injective num) {W : List Bool} {o : ℕ}
    (h : (tokAut B num).Witnessed W o) : ∃ w, B.RankOne w :=
  exists_rankOne_of_coded_witnessed B hnum (codedTrie_witnessed.1 h)

/-- The correctness of the construction: the token set has a witnessed certified split window
exactly when the partial automaton has a word of rank one. -/
theorem exists_witnessed_iff (hnum : Function.Injective num) :
    (∃ W o, (tokAut B num).Witnessed W o) ↔ ∃ w, B.RankOne w := by
  constructor
  · rintro ⟨W, o, h⟩
    exact exists_rankOne_of_witnessed B hnum h
  · rintro ⟨w, r, hw⟩
    exact ⟨_, _, witnessed_of_rankOneTo B hnum hw⟩

/-! ### The scans of the token automaton over `0` and `1` -/

/-- Every completely tokenizable input of the token automaton is the coding of a completely
tokenizable word of symbols. -/
theorem tokAut_complete_iff (hnum : Function.Injective num) {x : List Bool} :
    (tokAut B num).Complete x ↔ ∃ y, x = encode (enc num) y ∧ (symAut B).Complete y := by
  rw [tokAut, codedTrie_complete, coded_complete (isCode_dec hnum)]
  simp only [coded_decOfEnc (enc_injective hnum)]

/-- The input `c(m_p y)` is completely tokenizable exactly when `γ(p, π(y))` is defined. -/
theorem tokAut_complete_marker_cons (hnum : Function.Injective num) (p : P) (y : List (Sym P Λ)) :
    (tokAut B num).Complete (encode (enc num) (.marker p :: y)) ↔
      ∃ q, B.run p (letters y) = some q := by
  rw [tokAut, codedTrie_complete,
    (coded_encode hnum _).complete_iff (isCode_dec hnum), complete_marker_cons]

/-- In the input `c(m_p y₁ s y₂)`, with the letters up to the symbol `s` defined at `p`, a token
begins at the first byte of `c(s)` exactly when `s` is the marker of the state reached by the
letters before it. -/
theorem tokAut_boundary_marker_iff (hnum : Function.Injective num) (p : P) (y₁ : List (Sym P Λ))
    (c : Sym P Λ) (y₂ : List (Sym P Λ)) (hdef : ∃ q, B.run p (letters (y₁ ++ [c])) = some q) :
    (tokAut B num).Boundary (encode (enc num) (.marker p :: (y₁ ++ c :: y₂)))
        (encode (enc num) (.marker p :: y₁)).length ↔
      ∃ r, c = .marker r ∧ B.run p (letters y₁) = some r := by
  have hc := isCode_dec hnum
  have hpos : codePos (dec num) (encode (enc num) (.marker p :: (y₁ ++ c :: y₂))) (y₁.length + 1) =
      (encode (enc num) (.marker p :: y₁)).length := by
    have h1 : encode (enc num) (.marker p :: (y₁ ++ c :: y₂)) =
        encode (enc num) (.marker p :: y₁) ++ encode (enc num) (c :: y₂) := by
      rw [← encode_append, List.cons_append]
    have h2 : y₁.length + 1 = (Sym.marker p :: y₁).length := rfl
    rw [h1, h2, (coded_encode hnum _).codePos_length hc]
  rw [tokAut, codedTrie_boundary, ← hpos, (coded_encode hnum _).boundary_iff hc (by simp),
    boundary_marker_iff B p y₁ c y₂ hdef]

/-! ### The chains and the number of states -/

/-- The prefixes of the codeword `1^i 0`: the codeword itself and the words `1^j` with `j ≤ i`. -/
theorem prefix_codeword_iff {i : ℕ} {k : List Bool} :
    k <+: codeword i ↔ k = codeword i ∨ ∃ j, j ≤ i ∧ k = List.replicate j true := by
  induction i generalizing k with
  | zero =>
    rw [codeword_zero, List.prefix_cons_iff]
    constructor
    · rintro (rfl | ⟨t, rfl, ht⟩)
      · exact Or.inr ⟨0, Nat.le_refl _, rfl⟩
      · rw [List.prefix_nil] at ht
        exact Or.inl (by rw [ht])
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact Or.inr ⟨[], rfl, List.nil_prefix⟩
      · obtain rfl : j = 0 := by omega
        exact Or.inl rfl
  | succ i ih =>
    rw [codeword_succ, List.prefix_cons_iff]
    constructor
    · rintro (rfl | ⟨t, rfl, ht⟩)
      · exact Or.inr ⟨0, Nat.zero_le _, rfl⟩
      · rcases ih.1 ht with rfl | ⟨j, hj, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨j + 1, by omega, rfl⟩
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact Or.inr ⟨_, rfl, List.prefix_refl _⟩
      · cases j with
        | zero => exact Or.inl rfl
        | succ j => exact Or.inr ⟨_, rfl, ih.2 (Or.inr ⟨j, by omega, rfl⟩)⟩

/-- No word `1^j` is a codeword. -/
theorem replicate_ne_codeword (j i : ℕ) : List.replicate j true ≠ codeword i := by
  intro h
  have : false ∈ List.replicate j true := by rw [h]; simp [codeword]
  simp at this

/-- The chain under a state: its states are the words `1^j` with `1 ≤ j` at most the number of a
symbol that the state reads, so the chain ends at the highest symbol that its state reads. -/
theorem inner_iff (hnum : Function.Injective num) {q : Option P} {k : List Bool} :
    (symAut B).Inner (dec num) q k ↔
      ∃ j, 1 ≤ j ∧ k = List.replicate j true ∧
        ∃ g q', (symAut B).step q g = some q' ∧ j ≤ num g := by
  constructor
  · rintro ⟨hne, kk, g, q', hk, hstep, hpre, hneq⟩
    rw [decOfEnc_eq_some (enc_injective hnum)] at hk
    subst hk
    rcases prefix_codeword_iff.1 hpre with h | ⟨j, hj, rfl⟩
    · exact absurd h hneq
    · refine ⟨j, ?_, rfl, g, q', hstep, hj⟩
      rcases j with _ | j
      · exact absurd rfl hne
      · omega
  · rintro ⟨j, hj, rfl, g, q', hstep, hjg⟩
    refine ⟨?_, enc num g, g, q', dec_enc hnum g, hstep,
      prefix_codeword_iff.2 (Or.inr ⟨j, hjg, rfl⟩),
      replicate_ne_codeword _ _⟩
    intro h
    have := congrArg List.length h
    simp at this
    omega

/-- The chain under a state that reads symbols up to number `h` and no higher: the words
`1^1, …, 1^h`. -/
theorem inner_eq_image (hnum : Function.Injective num) {q : Option P} {h : ℕ}
    (hh : ∀ j, 1 ≤ j → ((∃ g q', (symAut B).step q g = some q' ∧ j ≤ num g) ↔ j ≤ h)) :
    {k | (symAut B).Inner (dec num) q k} =
      (fun j ↦ List.replicate (j + 1) true) '' (Finset.range h : Set ℕ) := by
  ext k
  simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.coe_range, Set.mem_Iio]
  rw [inner_iff B hnum]
  constructor
  · rintro ⟨j, hj, rfl, hg⟩
    exact ⟨j - 1, by have := (hh j hj).1 hg; omega, by congr 1; omega⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j + 1, by omega, rfl, (hh (j + 1) (by omega)).2 (by omega)⟩

/-- The map `j ↦ 1^(j+1)` is injective. -/
theorem replicate_succ_injective : Function.Injective fun j : ℕ ↦ List.replicate (j + 1) true := by
  intro j j' h
  have := congrArg List.length h
  simpa using this

/-- Under an injective numbering, when a state `q` reads symbols up to number `h` and no higher, the
chain under `q` is finite. -/
theorem finite_inner (hnum : Function.Injective num) {q : Option P} {h : ℕ}
    (hh : ∀ j, 1 ≤ j → ((∃ g q', (symAut B).step q g = some q' ∧ j ≤ num g) ↔ j ≤ h)) :
    Finite {k // (symAut B).Inner (dec num) q k} := by
  have hfin : {k | (symAut B).Inner (dec num) q k}.Finite := by
    rw [inner_eq_image B hnum hh]
    exact (Finset.finite_toSet _).image _
  exact Set.finite_coe_iff.2 hfin

/-- The chain under a state has as many states as the highest number of a symbol that the state
reads. -/
theorem card_inner (hnum : Function.Injective num) {q : Option P} {h : ℕ}
    (hh : ∀ j, 1 ≤ j → ((∃ g q', (symAut B).step q g = some q' ∧ j ≤ num g) ↔ j ≤ h)) :
    Nat.card {k // (symAut B).Inner (dec num) q k} = h := by
  have h1 : Nat.card {k // (symAut B).Inner (dec num) q k} =
    Set.ncard {k | (symAut B).Inner (dec num) q k} :=
    (Nat.card_congr (Equiv.subtypeEquivRight fun k ↦ by simp)).trans (Nat.card_coe_set_eq _)
  rw [h1, inner_eq_image B hnum hh, Set.ncard_image_of_injective _ replicate_succ_injective,
    Set.ncard_coe_finset, Finset.card_range]

/-- The number of states of the token automaton: the root, the states of `P`, and under each of them
a chain as long as the highest number `h q` of a symbol that it reads. -/
theorem card_states [Fintype P] (hnum : Function.Injective num) (h : Option P → ℕ)
    (hh : ∀ q j, 1 ≤ j → ((∃ g q', (symAut B).step q g = some q' ∧ j ≤ num g) ↔ j ≤ h q)) :
    Nat.card {s // (symAut B).Used (dec num) s} = Nat.card P + 1 + ∑ q, h q := by
  have : ∀ q, Finite {k // (symAut B).Inner (dec num) q k} := fun q ↦ finite_inner B hnum (hh q)
  rw [card_used_sum, Nat.card_eq_fintype_card, Fintype.card_option, Nat.card_eq_fintype_card]
  congr 1
  exact Finset.sum_congr rfl fun q _ ↦ card_inner B hnum (hh q)

/-! ### The numbering of the paper -/

/-- The numbering of the symbols of a partial automaton with the states `0, …, n - 1` and the
letters `0, …, k - 1`: from `1`, with the letters first. Letter `a` has the number `a + 1` and the
marker of state `p` the number `k + p + 1`. -/
def number {n k : ℕ} : Sym (Fin n) (Fin k) → ℕ
  | .letter a => a + 1
  | .marker p => k + p + 1

/-- The numbering of the paper is injective. -/
theorem number_injective {n k : ℕ} : Function.Injective (number (n := n) (k := k)) := by
  rintro (a | p) (a' | p') h <;> simp only [number] at h
  · exact congrArg Sym.letter (Fin.ext (by omega))
  · have := a.isLt
    omega
  · have := a'.isLt
    omega
  · exact congrArg Sym.marker (Fin.ext (by omega))

/-- The numbers are the numbers from `1` to `k + n`. -/
theorem number_range {n k : ℕ} (i : ℕ) :
    (∃ c, number (n := n) (k := k) c = i) ↔ 1 ≤ i ∧ i ≤ k + n := by
  constructor
  · rintro ⟨a | p, rfl⟩
    · have := a.isLt
      simp only [number]
      omega
    · have := p.isLt
      simp only [number]
      omega
  · rintro ⟨h1, h2⟩
    by_cases hi : i ≤ k
    · exact ⟨.letter ⟨i - 1, by omega⟩, by simp only [number]; omega⟩
    · exact ⟨.marker ⟨i - k - 1, by omega⟩, by simp only [number]; omega⟩

/-- The construction with the numbering of the paper: the token set built from a partial automaton
has a witnessed certified split window exactly when the partial automaton has a word of rank one. -/
theorem existence_iff {n k : ℕ} (B : PartialAutomaton (Fin n) (Fin k)) :
    (∃ W o, (tokAut B number).Witnessed W o) ↔ ∃ w, B.RankOne w :=
  exists_witnessed_iff B number_injective

/-- The highest number of a symbol read, in the numbering of the paper and with at least two states:
the root reads every marker, and a state reads every marker but its own. -/
theorem number_reads {n k : ℕ} (hn : 2 ≤ n) (B : PartialAutomaton (Fin n) (Fin k))
    (q : Option (Fin n)) (j : ℕ) (hj : 1 ≤ j) :
    (∃ g q', (symAut B).step q g = some q' ∧ j ≤ number g) ↔
      j ≤ match q with
        | none => k + n
        | some p => if (p : ℕ) + 1 = n then k + n - 1 else k + n := by
  cases q with
  | none =>
    constructor
    · rintro ⟨g, q', hstep, hjg⟩
      have := (number_range (n := n) (k := k) (number g)).1 ⟨g, rfl⟩
      simp only
      omega
    · intro hle
      exact ⟨.marker ⟨n - 1, by omega⟩, _, symAut_step_root_marker B _,
        by simp only [number] at hle ⊢; omega⟩
  | some p =>
    have hp := p.isLt
    constructor
    · rintro ⟨g, q', hstep, hjg⟩
      have hr := (number_range (n := n) (k := k) (number g)).1 ⟨g, rfl⟩
      simp only
      split
      · rename_i hlast
        cases g with
        | letter a =>
          have := a.isLt
          simp only [number] at hjg
          omega
        | marker r =>
          have hrp : r ≠ p := by
            rintro rfl
            rw [symAut_step_marker_self] at hstep
            cases hstep
          have : (r : ℕ) ≠ p := fun h ↦ hrp (Fin.ext h)
          have := r.isLt
          simp only [number] at hjg
          omega
      · omega
    · intro hle
      simp only at hle
      by_cases hlast : (p : ℕ) + 1 = n
      · rw [ite_eq_left hlast] at hle
        have hne : (⟨n - 2, by omega⟩ : Fin n) ≠ p := fun h ↦ by
          have := congrArg Fin.val h
          simp at this
          omega
        exact ⟨.marker ⟨n - 2, by omega⟩, _, symAut_step_marker B hne, by simp only [number]; omega⟩
      · rw [ite_eq_right hlast] at hle
        have hne : (⟨n - 1, by omega⟩ : Fin n) ≠ p := fun h ↦ by
          have := congrArg Fin.val h
          simp at this
          omega
        exact ⟨.marker ⟨n - 1, by omega⟩, _, symAut_step_marker B hne, by simp only [number]; omega⟩

/-- With the numbering of the paper, `n ≥ 2` states and `k` letters, the token automaton has
`(n + 1) (k + n) + n` states, whatever the transitions of the partial automaton. -/
theorem card_states_number {n k : ℕ} (hn : 2 ≤ n) (B : PartialAutomaton (Fin n) (Fin k)) :
    Nat.card {s // (symAut B).Used (dec (number (n := n) (k := k))) s} = (n + 1) * (k + n) + n := by
  rw [card_states B number_injective _ (number_reads hn B),
    Fintype.sum_option, Nat.card_eq_fintype_card,
    Fintype.card_fin]
  have hsum : ∑ p : Fin n, (if (p : ℕ) + 1 = n then k + n - 1 else k + n) + 1 = n * (k + n) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hterm : ∀ i : Fin m,
        (if (i.castSucc : ℕ) + 1 = m + 1 then k + (m + 1) - 1 else
          k + (m + 1)) = k + (m + 1) := fun i ↦
      ite_eq_right (by have := i.isLt; simp only [Fin.val_castSucc]; omega)
    rw [Fin.sum_univ_castSucc, Finset.sum_congr rfl fun i _ ↦
      hterm i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, Fin.val_last, ite_eq_left rfl, smul_eq_mul, Nat.add_mul, Nat.one_mul]
    omega
  simp only
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-! ### Two small partial automata -/

namespace Example

/-- Two states and one letter, defined at state `0` only, which it sends to state `1`. -/
def move : PartialAutomaton (Fin 2) (Fin 1) where
  step p _ := if p = 0 then some 1 else none

/-- Two states and one letter that leaves every state where it is. -/
def keep : PartialAutomaton (Fin 2) (Fin 1) where
  step p _ := some p

/-- The letter has rank one in the first automaton: it is defined at state `0` alone and leads to
state `1`. -/
theorem rankOneTo_move : move.RankOneTo [0] 1 := by
  refine ⟨⟨0, rfl⟩, fun p q h ↦ ?_⟩
  revert h
  revert p q
  decide

/-- The empty word does not have rank one over two states: it is defined at both and leads them to
different states. -/
theorem not_rankOne_nil : ¬ move.RankOne [] := by
  rintro ⟨r, -, h⟩
  have h0 := h 0 0 rfl
  have h1 := h 1 1 rfl
  exact absurd (h0.trans h1.symm) (by decide)

/-- In the second automaton every word leaves every state where it is. -/
theorem run_keep (p : Fin 2) (w : List (Fin 1)) : keep.run p w = some p := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [PartialAutomaton.run_cons]; exact ih

/-- No word has rank one in the second automaton: every word is defined at both states and leaves
each where it is. -/
theorem not_rankOne_keep (w : List (Fin 1)) : ¬ keep.RankOne w := by
  rintro ⟨r, -, h⟩
  have h0 := h 0 0 (run_keep 0 w)
  have h1 := h 1 1 (run_keep 1 w)
  exact absurd (h0.trans h1.symm) (by decide)

/-- The letter is number `1`, written `10`, and the markers of the two states are numbers `2` and
`3`, written `110` and `1110`. -/
theorem enc_values :
    enc (number (n := 2) (k := 1)) (.letter 0) = [true, false] ∧
      enc (number (n := 2) (k := 1)) (.marker 0) = [true, true, false] ∧
      enc (number (n := 2) (k := 1)) (.marker 1) = [true, true, true, false] :=
  ⟨rfl, rfl, rfl⟩

/-- The window of the letter of the first automaton: `0 10 1110`, with its origin at offset 3. -/
theorem window_move :
    window (number (n := 2) (k := 1)) [0] 1 = [false, true, false, true, true, true, false] ∧
    origin (number (n := 2) (k := 1)) [0] = 3 :=
  ⟨rfl, rfl⟩

/-- The token set of the first automaton has a witnessed certified split window, the window
`0 10 1110` at origin 3. -/
theorem witnessed_move :
    (tokAut move number).Witnessed [false, true, false, true, true, true, false] 3 :=
  witnessed_of_rankOneTo move number_injective rankOneTo_move

/-- The token set of the first automaton has a witnessed certified split window. -/
theorem exists_witnessed_move : ∃ W o, (tokAut move number).Witnessed W o :=
  (existence_iff move).2 ⟨_, _, rankOneTo_move⟩

/-- The token set of the second automaton has no witnessed certified split window. -/
theorem not_exists_witnessed_keep : ¬ ∃ W o, (tokAut keep number).Witnessed W o := fun h ↦
  let ⟨w, hw⟩ := (existence_iff keep).1 h
  not_rankOne_keep w hw

/-- The token automaton of each of the two examples has eleven states. -/
theorem card_states_move :
    Nat.card {s // (symAut move).Used (dec (number (n := 2) (k := 1))) s} = 11 :=
  card_states_number (Nat.le_refl 2) move

end Example

end Existence

end SplitWindows
