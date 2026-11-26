module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import SplitPoints.Modulo

import Mathlib.Data.Fintype.BigOperators

/-!
# The reduction of Theorem 6

Section 5, the reduction in the proof of Theorem 6: from complete deterministic automata
`A₁, …, A_m` over `{0, 1}` to a token automaton over six symbols in which `#` is safe modulo the
discarded kind exactly when no word is accepted by every `Aᵢ`, with two kinds and with a single
kind.

The combinatorial content is stated: the automaton, the three observations about its matches, the
scans of the proof, and both directions of the equivalence. The safety argument is carried out once,
for every automaton that follows the six-symbol one through a coding of the symbols, so that the
coded automata over three symbols reuse it.
-/

@[expose] public section

namespace SplitPoints

namespace Reduction

open Automaton

universe u v w x

/-! ### General facts about scans -/

section General

variable {α : Type u} {σ : Type v} {τ : Type w} {A : Automaton α σ τ}

/-- A state without outgoing transitions starts no match. -/
theorem not_matchFrom_of_dead {q : σ} (hq : ∀ a, A.step q a = none) (u : List α) (n : ℕ) (t : τ) :
    ¬ A.MatchFrom q u n t := by
  intro h
  cases u with
  | nil => exact matchFrom_nil h
  | cons a u =>
    obtain ⟨q', hq', _⟩ := matchFrom_cons.1 h
    rw [hq a] at hq'
    cases hq'

/-- A state without outgoing transitions runs only on the empty word. -/
theorem run_dead {q q' : σ} (hq : ∀ a, A.step q a = none) {u : List α} (h : A.run q u = some q') :
    u = [] := by
  cases u with
  | nil => rfl
  | cons a u =>
    obtain ⟨r, hr, _⟩ := A.run_cons_eq_some.1 h
    rw [hq a] at hr
    cases hr

/-- A single symbol that leads from the initial state to an accepting state without outgoing
transitions is the longest match of every input that begins with it. -/
theorem longestMatch_single {a : α} {q : σ} {t : τ} (hstep : A.step A.init a = some q)
    (hacc : A.accept q = some t) (hq : ∀ b, A.step q b = none) (r : List α) :
    A.LongestMatch (a :: r) 1 t := by
  refine ⟨matchFrom_cons.2 ⟨q, hstep, Or.inl ⟨rfl, hacc⟩⟩, fun n t' h ↦ ?_⟩
  obtain ⟨q', hq', h' | ⟨k, _, hk⟩⟩ := matchFrom_cons.1 h
  · exact Nat.le_of_eq h'.1
  · rw [hstep] at hq'
    cases hq'
    exact absurd hk (not_matchFrom_of_dead hq r k t')

/-- If every symbol is a token then every input is completely tokenizable. -/
theorem complete_of_symbols (h : ∀ a, ∃ q t, A.step A.init a = some q ∧ A.accept q = some t)
    (w : List α) :
    A.Complete w := by
  induction w using tok_induction (A := A) with
  | halt w hno htok =>
    cases w with
    | nil => simp [Complete, con]
    | cons a u =>
      obtain ⟨q, t, hq, hacc⟩ := h a
      exact absurd (matchFrom_cons.2 ⟨q, hq, Or.inl ⟨rfl, hacc⟩⟩) (hno 1 t)
  | emit w n t hl _ ih =>
    have := hl.1.le_length
    rw [Complete, List.length_drop] at ih
    rw [Complete, con_of_longestMatch hl]
    omega

/-- Complete tokenization passes across an emitted token. -/
theorem complete_drop_iff {w : List α} {n : ℕ} {t : τ} (hl : A.LongestMatch w n t) :
    A.Complete w ↔ A.Complete (w.drop n) := by
  have := hl.1.le_length
  rw [Complete, Complete, con_of_longestMatch hl, List.length_drop]
  omega

/-- If no transition leads to the initial state, only the empty word runs from it back to it. -/
theorem eq_nil_of_run_init (h : ∀ q a, A.step q a ≠ some A.init) {z : List α}
    (hz : A.run A.init z = some A.init) : z = [] := by
  rcases List.eq_nil_or_concat z with rfl | ⟨z', a, rfl⟩
  · rfl
  · rw [List.concat_eq_append] at hz
    obtain ⟨r, _, hr⟩ := A.run_append_eq_some.1 hz
    obtain ⟨r', hr', hnil⟩ := A.run_cons_eq_some.1 hr
    cases Option.some.inj hnil
    exact absurd hr' (h r a)

variable (A) in
/-- `z` is a dead end: the state it leads to from the initial state, if any, has no outgoing
transition. No token continues past such a word. -/
def DeadEnd (z : List α) : Prop := ∀ q, A.run A.init z = some q → ∀ a, A.step q a = none

/-- Past a dead end `z` the run from the initial state is undefined on every nonempty
continuation. -/
theorem DeadEnd.run_append {z s : List α} (hz : DeadEnd A z) (hs : s ≠ []) :
    A.run A.init (z ++ s) = none := by
  cases h : A.run A.init (z ++ s) with
  | none => rfl
  | some q =>
    obtain ⟨r, hr, hrs⟩ := A.run_append_eq_some.1 h
    exact absurd (run_dead (hz r hr) hrs) hs

/-- A match of an input that begins with a dead end lies inside the dead end. -/
theorem DeadEnd.match_le {z r : List α} (hz : DeadEnd A z) {n : ℕ} {t : τ}
    (h : A.Match (z ++ r) n t) :
    n ≤ z.length := by
  by_contra hn
  obtain ⟨_, hlen, qa, hrun, _⟩ := h
  rw [List.take_append, List.take_of_length_le (by omega)] at hrun
  have hne : r.take (n - z.length) ≠ [] := by
    intro h0
    have := congrArg List.length h0
    rw [List.length_take, List.length_nil] at this
    rw [List.length_append] at hlen
    omega
  rw [hz.run_append hne] at hrun
  cases hrun

/-- The longest match at the start of a dead end is also the longest match at the start of the dead
end followed by any input. -/
theorem DeadEnd.longestMatch {z : List α} (hz : DeadEnd A z) {k : ℕ} {t : τ}
    (hl : A.LongestMatch z k t) (r : List α) :
    A.LongestMatch (z ++ r) k t :=
  ⟨hl.1.of_prefix (List.prefix_append z r), fun n t' h ↦
    hl.2 n t' (h.to_prefix (List.prefix_append z r) (hz.match_le h))⟩

/-- When no match starts a dead end, none starts the dead end followed by any input. -/
theorem DeadEnd.not_match {z : List α} (hz : DeadEnd A z) (hno : ∀ n t, ¬ A.Match z n t)
    (r : List α) (n : ℕ) (t : τ) :
    ¬ A.Match (z ++ r) n t :=
  fun h ↦ hno n t (h.to_prefix (List.prefix_append z r) (hz.match_le h))

/-- A cut at a token boundary of a completely tokenizable input: both chunks are completely
tokenizable and the token sequences concatenate. -/
theorem cut_at_boundary {w : List α} {c : ℕ} (hw : A.Complete w) (hb : A.Boundary w c)
    (hc : c ≤ w.length) :
    A.Complete (w.take c) ∧ A.Complete (w.drop c) ∧
      A.tok w = A.tok (w.take c) ++ A.tok (w.drop c) := by
  have h := tok_append_of_boundary (A := A) (x := w.take c) (y := w.drop c)
    (by rw [List.take_append_drop, List.length_take, Nat.min_eq_left hc]; exact hb)
  rw [List.take_append_drop] at h
  refine ⟨h.2, ?_, h.1⟩
  have h1 : A.con w = A.con (w.take c) + A.con (w.drop c) := by simp [con, h.1]
  have h2 := h.2
  rw [Complete, List.length_take, Nat.min_eq_left hc] at h2
  rw [Complete] at hw
  rw [Complete, List.length_drop]
  omega

/-- A cut inside a token of a completely tokenizable input: the token starts at a boundary `s`
before the cut, is the longest match there, ends after the cut, and the scan continues from its end.
-/
theorem cut_inside {w : List α} {c : ℕ} (hw : A.Complete w) (hc : c < w.length)
    (hb : ¬ A.Boundary w c) :
    ∃ k s n t, A.offs w k = s ∧ s < c ∧ c < s + n ∧ A.LongestMatch (w.drop s) n t ∧
      A.tok w = (A.tok w).take k ++ (t, n) :: A.tok (w.drop (s + n)) := by
  obtain ⟨s, n₀, t₀, ⟨k, hk⟩, hsc, hcn, hm⟩ :=
    exists_token_cover (A := A) (w := w) (i := c) (by rw [hw]; exact hc)
  have hne : s ≠ c := fun h ↦ hb ⟨k, by rw [hk, h]⟩
  rcases A.tok_cases (w.drop s) with ⟨_, hno⟩ | ⟨n, t, hl, htok⟩
  · exact absurd hm (hno n₀ t₀)
  · have := hl.2 n₀ t₀ hm
    refine ⟨k, s, n, t, hk, by omega, by omega, hl, ?_⟩
    have hd := tok_drop (A := A) w k
    rw [hk, htok, List.drop_drop] at hd
    conv => lhs; rw [← List.take_append_drop k (A.tok w), hd]

end General

/-! ### The source: complete deterministic automata over `{0, 1}` -/

/-- A complete deterministic automaton over `{0, 1}`: a total transition function, a start state and
the accepting states. -/
structure DFA (Q : Type u) where
  /-- The total transition function. -/
  step : Q → Bool → Q
  /-- The start state. -/
  start : Q
  /-- Membership in the set of accepting states. -/
  acc : Q → Bool

namespace DFA

variable {Q : Type u} (D : DFA Q)

/-- The state reached from the start state on `y`. -/
def eval (y : List Bool) : Q := y.foldl D.step D.start

/-- `y ∈ L(D)`. -/
def Accepts (y : List Bool) : Prop := D.acc (D.eval y) = true

/-- Membership in `L(D)` is decidable. -/
instance (y : List Bool) : Decidable (D.Accepts y) := inferInstanceAs (Decidable (_ = true))

end DFA

/-! ### The token automaton over six symbols -/

/-- The six symbols `0`, `1`, `x`, `$`, `[` and `#`. -/
inductive Sym
  | zero | one | x | dollar | lb | hash
  deriving DecidableEq

/-- The two kinds: `K` is kept and `D` is discarded. -/
inductive Kind
  | K | D
  deriving DecidableEq

/-- The symbol of a binary digit. -/
def bit : Bool → Sym
  | false => .zero
  | true => .one

/-- A binary word as a word over the six symbols. -/
def bits (y : List Bool) : List Sym := y.map bit

/-- The right chunk of the wrapper at its cut: `# xᵐ y $`. -/
def chunk (m : ℕ) (y : List Bool) : List Sym :=
  .hash :: (List.replicate m .x ++ (bits y ++ [.dollar]))

/-- The wrapper `[ # xᵐ y $`. -/
def wrapper (m : ℕ) (y : List Bool) : List Sym := .lb :: chunk m y

/-- The states: `q₀`, the chain `h₁, …, h_m`, the chain `g, g₀, …, g_m`, a copy of every state of
every `Qᵢ`, and the accepting states `f_K`, `f_D` and `f`. The state `f_K` exists only with two
kinds. -/
inductive St {m : ℕ} (Q : Fin m → Type u) (two : Bool) : Type u
  | q0
  | h (i : Fin m)
  | g
  | gc (j : Fin (m + 1))
  | c (i : Fin m) (p : Q i)
  | fK (htwo : two = true)
  | fD
  | f

section Red

variable {m : ℕ} {Q : Fin m → Type u} (D : ∀ i, DFA (Q i)) (two : Bool) {κ : Type w} (kK kD : κ)

/-- The transitions of the token automaton, as the proof of Theorem 6 lists them. With a single kind
the transition from `q₀` on `$` is absent. -/
def step : St Q two → Sym → Option (St Q two)
  | .q0, .zero => some .fD
  | .q0, .one => some .fD
  | .q0, .hash => some .fD
  | .q0, .dollar => if htwo : two = true then some (.fK htwo) else none
  | .q0, .lb => some .g
  | .q0, .x => if hm : 0 < m then some (.h ⟨0, hm⟩) else none
  | .g, .hash => some (.gc 0)
  | .gc j, .x => if hj : j.val < m then some (.gc ⟨j.val + 1, Nat.succ_lt_succ hj⟩) else none
  | .gc j, .zero => if j.val = m then some (.gc j) else none
  | .gc j, .one => if j.val = m then some (.gc j) else none
  | .gc j, .dollar => if j.val = m then some .f else none
  | .h i, .x => if hi : i.val + 1 < m then some (.h ⟨i.val + 1, hi⟩) else none
  | .h i, .zero => some (.c i ((D i).step (D i).start false))
  | .h i, .one => some (.c i ((D i).step (D i).start true))
  | .h i, .dollar => if (D i).acc (D i).start = true then none else some .f
  | .c i p, .zero => some (.c i ((D i).step p false))
  | .c i p, .one => some (.c i ((D i).step p true))
  | .c i p, .dollar => if (D i).acc p = true then none else some .f
  | _, _ => none

/-- The accepting map: `g`, `h₁`, `f_D` and `f` accept with the discarded kind and `f_K` with the
kept kind. -/
def accept : St Q two → Option κ
  | .h i => if i.val = 0 then some kD else none
  | .g => some kD
  | .fD => some kD
  | .f => some kD
  | .fK _ => some kK
  | _ => none

/-- The token automaton of the reduction, for a kept kind `kK` and a discarded kind `kD`. With
`two = false` the token `$` is removed: there is no state `f_K` and no transition into it. -/
def red : Automaton Sym (St Q two) κ where
  step := step D two
  init := .q0
  accept := accept two kK kD

/-! ### Transitions and runs -/

/-- The state `f_K` has no outgoing transition. -/
theorem step_fK (htwo : two = true) (a : Sym) : step D two (.fK htwo) a = none := by cases a <;> rfl

/-- The state `f_D` has no outgoing transition. -/
theorem step_fD (a : Sym) : step D two .fD a = none := by cases a <;> rfl

/-- The state `f` has no outgoing transition. -/
theorem step_f (a : Sym) : step D two .f a = none := by cases a <;> rfl

/-- A binary digit leads `h i` to the copy of the state that `D i` reaches from its start state on
that digit. -/
theorem step_h_bit (i : Fin m) (b : Bool) :
    step D two (.h i) (bit b) = some (.c i ((D i).step (D i).start b)) := by cases b <;> rfl

/-- A binary digit leads the copy of a state `p` of `D i` to the copy of the state that `D i`
reaches from `p` on that digit. -/
theorem step_c_bit (i : Fin m) (p : Q i) (b : Bool) :
    step D two (.c i p) (bit b) = some (.c i ((D i).step p b)) := by cases b <;> rfl

/-- The symbol `x` leads `h i` to `h i'` when `i' = i + 1`. -/
theorem step_h_x (i i' : Fin m) (h : i'.val = i.val + 1) : step D two (.h i) .x = some (.h i') := by
  have hi : i.val + 1 < m := h ▸ i'.isLt
  obtain rfl : i' = ⟨i.val + 1, hi⟩ := Fin.ext h
  simp [step, hi]

/-- The symbol `x` leads `g_j` to `g_{j'}` when `j' = j + 1`. -/
theorem step_gc_x (j j' : Fin (m + 1)) (h : j'.val = j.val + 1) :
    step D two (.gc j) .x = some (.gc j') := by
  have hj : j.val < m := by have := j'.isLt; omega
  obtain rfl : j' = ⟨j.val + 1, Nat.succ_lt_succ hj⟩ := Fin.ext h
  simp [step, hj]

/-- No transition leads to `q₀`. -/
theorem step_ne_init (q : St Q two) (a : Sym) : step D two q a ≠ some .q0 := by
  cases q <;> cases a <;> simp only [step] <;> simp

/-- No token continues past a `$`: the transitions on `$` lead to states without outgoing
transitions. -/
theorem step_dollar_dead {q q' : St Q two} (h : step D two q .dollar = some q') (a : Sym) :
    step D two q' a = none := by
  cases q <;> simp only [step] at h
  · split at h
    · cases Option.some.inj h
      exact step_fK D two _ a
    · cases h
  · split at h
    · cases h
    · cases Option.some.inj h
      exact step_f D two a
  · cases h
  · split at h
    · cases Option.some.inj h
      exact step_f D two a
    · cases h
  · split at h
    · cases h
    · cases Option.some.inj h
      exact step_f D two a
  · cases h
  · cases h
  · cases h

/-- Every word that ends with `$` is a dead end. -/
theorem deadEnd_dollar (u : List Sym) : DeadEnd (red D two kK kD) (u ++ [.dollar]) := by
  intro q hq a
  obtain ⟨r, _, hr⟩ := (red D two kK kD).run_append_eq_some.1 hq
  obtain ⟨r', hr', hnil⟩ := (red D two kK kD).run_cons_eq_some.1 hr
  cases Option.some.inj hnil
  exact step_dollar_dead D two hr' a

/-- The word `xᵏ` leads `g_j` to `g_{j'}` when `j' = j + k`. -/
theorem run_gc_x (k : ℕ) (j j' : Fin (m + 1)) (h : j'.val = j.val + k) :
    (red D two kK kD).run (.gc j) (List.replicate k .x) = some (.gc j') := by
  induction k generalizing j with
  | zero =>
    obtain rfl : j' = j := Fin.ext h
    rfl
  | succ k ih =>
    have hj : j.val < m := by have := j'.isLt; omega
    rw [List.replicate_succ]
    exact (red D two kK kD).run_cons_eq_some.2
      ⟨_, step_gc_x D two j ⟨j.val + 1, Nat.succ_lt_succ hj⟩ rfl, ih _ (by simp; omega)⟩

/-- The word `y $` leads `g_m` to `f`. -/
theorem run_gc_bits (j : Fin (m + 1)) (hj : j.val = m) (y : List Bool) :
    (red D two kK kD).run (.gc j) (bits y ++ [.dollar]) = some .f := by
  induction y with
  | nil => simp [bits, run_cons, red, step, hj]
  | cons b y ih =>
    refine (red D two kK kD).run_cons_eq_some.2 ⟨.gc j, ?_, ih⟩
    cases b <;> simp [bit, red, step, hj]

/-- The wrapper is a token of the discarded kind: it leads from `q₀` to `f`. -/
theorem run_wrapper (y : List Bool) : (red D two kK kD).run .q0 (wrapper m y) = some .f := by
  refine (red D two kK kD).run_cons_eq_some.2 ⟨.g, rfl, ?_⟩
  refine (red D two kK kD).run_cons_eq_some.2 ⟨.gc 0, rfl, ?_⟩
  exact (red D two kK kD).run_append_eq_some.2
    ⟨.gc (Fin.last m), run_gc_x D two kK kD m 0 (Fin.last m) (by simp),
      run_gc_bits D two kK kD _ rfl y⟩

/-- Only `[` leads from `q₀` to `g`. -/
theorem eq_of_run_g {z : List Sym} (h : (red D two kK kD).run .q0 z = some .g) : z = [.lb] := by
  rcases List.eq_nil_or_concat z with rfl | ⟨z', a, rfl⟩
  · cases h
  · rw [List.concat_eq_append] at h ⊢
    obtain ⟨r, hr, hra⟩ := (red D two kK kD).run_append_eq_some.1 h
    obtain ⟨r', hr', hnil⟩ := (red D two kK kD).run_cons_eq_some.1 hra
    cases Option.some.inj hnil
    have hq : r = .q0 ∧ a = .lb := by
      change step D two r a = some .g at hr'
      cases r <;> cases a <;> simp only [step] at hr' <;>
        first | exact ⟨rfl, rfl⟩ | cases hr' | (split at hr' <;> cases hr')
    obtain ⟨rfl, rfl⟩ := hq
    rw [eq_nil_of_run_init (A := red D two kK kD) (fun q a ↦ step_ne_init D two q a) hr]
    rfl

/-- An accepting run from `g_j` spells the rest of a wrapper. -/
theorem eq_of_run_gc {u : List Sym} {j : Fin (m + 1)} {q : St Q two} {t : κ}
    (hrun : (red D two kK kD).run (.gc j) u = some q) (hacc : accept two kK kD q = some t) :
    ∃ y, u = List.replicate (m - j.val) .x ++ (bits y ++ [.dollar]) := by
  induction u generalizing j with
  | nil =>
    cases Option.some.inj hrun
    cases hacc
  | cons a u ih =>
    obtain ⟨r, hr, hru⟩ := (red D two kK kD).run_cons_eq_some.1 hrun
    change step D two (.gc j) a = some r at hr
    cases a <;> simp only [step] at hr
    · split at hr
      · cases Option.some.inj hr
        obtain ⟨y, rfl⟩ := ih hru
        exact ⟨false :: y, by simp [bits, bit, *]⟩
      · cases hr
    · split at hr
      · cases Option.some.inj hr
        obtain ⟨y, rfl⟩ := ih hru
        exact ⟨true :: y, by simp [bits, bit, *]⟩
      · cases hr
    · split at hr
      · cases Option.some.inj hr
        obtain ⟨y, rfl⟩ := ih hru
        refine ⟨y, ?_⟩
        rw [← List.cons_append, ← List.replicate_succ]
        congr 2
        simp
        omega
      · cases hr
    · split at hr
      · cases Option.some.inj hr
        cases run_dead (A := red D two kK kD) (q := .f) (step_f D two) hru
        exact ⟨[], by simp [bits, *]⟩
      · cases hr
    · cases hr
    · cases hr

/-- The first observation: a token with `#` after its first symbol is a wrapper, and the `#` is its
second symbol. -/
theorem wrapper_of_hash_inside {z₁ z₂ : List Sym} {q : St Q two} {t : κ}
    (hrun : (red D two kK kD).run .q0 (z₁ ++ .hash :: z₂) = some q)
    (hacc : accept two kK kD q = some t) (hz₁ : z₁ ≠ []) :
    t = kD ∧ z₁ = [.lb] ∧ ∃ y, .hash :: z₂ = chunk m y := by
  obtain ⟨q₁, h₁, hrest⟩ := (red D two kK kD).run_append_eq_some.1 hrun
  obtain ⟨q₂, h₂, h₃⟩ := (red D two kK kD).run_cons_eq_some.1 hrest
  change step D two q₁ .hash = some q₂ at h₂
  cases q₁ <;> simp only [step] at h₂ <;> cases h₂
  · exact absurd
      (eq_nil_of_run_init (A := red D two kK kD) (fun q a ↦ step_ne_init D two q a) h₁) hz₁
  · obtain ⟨y, hy⟩ := eq_of_run_gc D two kK kD h₃ hacc
    rw [Fin.val_zero, Nat.sub_zero] at hy
    obtain rfl := eq_of_run_g D two kK kD h₁
    subst hy
    refine ⟨?_, rfl, y, rfl⟩
    have hw := run_wrapper D two kK kD y
    rw [wrapper, chunk] at hw
    rw [List.singleton_append, hw] at hrun
    cases Option.some.inj hrun
    exact (Option.some.inj hacc).symm

/-! ### The matches of the proof -/

/-- The second observation: an input that begins with `0`, `1` or `#` begins with that single symbol
as a discarded token. -/
theorem longestMatch_hash (r : List Sym) : (red D two kK kD).LongestMatch (.hash :: r) 1 kD :=
  longestMatch_single (A := red D two kK kD) (q := .fD) rfl rfl (step_fD D two) r

/-- An input that begins with a binary digit begins with that single symbol as a discarded token. -/
theorem longestMatch_bit (b : Bool) (r : List Sym) :
    (red D two kK kD).LongestMatch (bit b :: r) 1 kD :=
  longestMatch_single (A := red D two kK kD) (q := .fD) (by cases b <;> rfl) rfl (step_fD D two) r

/-- With two kinds an input that begins with `$` begins with that single symbol as a kept token. -/
theorem longestMatch_dollar (kK kD : κ) (r : List Sym) :
    (red D true kK kD).LongestMatch (.dollar :: r) 1 kK :=
  longestMatch_single (A := red D true kK kD) (q := .fK rfl) rfl rfl (step_fK D true rfl) r

/-- With a single kind no token begins with `$`. -/
theorem not_match_dollar (kK kD : κ) (r : List Sym) (n : ℕ) (t : κ) :
    ¬ (red D false kK kD).Match (.dollar :: r) n t := by
  intro h
  obtain ⟨q', hq', _⟩ := matchFrom_cons.1 h
  cases hq'

/-- From the copy of a state `p` of `D i`, the prefix of length `n` of `y $ r` is a match of kind
`t` exactly when `n = |y| + 1`, `t` is the discarded kind and the state that `D i` reaches from `p`
on `y` does not accept. -/
theorem matchFrom_c (i : Fin m) (p : Q i) (y : List Bool) (r : List Sym) (n : ℕ) (t : κ) :
    (red D two kK kD).MatchFrom (.c i p) (bits y ++ .dollar :: r) n t ↔
      n = y.length + 1 ∧ t = kD ∧ (D i).acc (y.foldl (D i).step p) = false := by
  induction y generalizing p n with
  | nil =>
    rw [bits, List.map_nil, List.nil_append, matchFrom_cons]
    change (∃ q', step D two (.c i p) .dollar = some q' ∧ _) ↔ _
    simp only [step, List.foldl_nil]
    cases hp : (D i).acc p
    · constructor
      · rintro ⟨q', hq', ⟨rfl, hacc⟩ | ⟨k, _, hk⟩⟩
        · cases Option.some.inj hq'
          exact ⟨rfl, (Option.some.inj hacc).symm, rfl⟩
        · cases Option.some.inj hq'
          exact absurd hk
            (not_matchFrom_of_dead (A := red D two kK kD) (q := .f) (step_f D two) r k t)
      · rintro ⟨rfl, ht, _⟩
        obtain rfl := ht.symm
        exact ⟨.f, by simp, Or.inl ⟨rfl, rfl⟩⟩
    · simp
  | cons b y ih =>
    rw [bits, List.map_cons, List.cons_append, matchFrom_cons]
    constructor
    · rintro ⟨q', hq', ⟨rfl, hacc⟩ | ⟨k, rfl, hk⟩⟩
      · cases Option.some.inj ((step_c_bit D two i p b).symm.trans hq')
        cases hacc
      · cases Option.some.inj ((step_c_bit D two i p b).symm.trans hq')
        obtain ⟨rfl, rfl, h⟩ := (ih _ _).1 hk
        exact ⟨rfl, rfl, h⟩
    · rintro ⟨rfl, ht, h⟩
      obtain rfl := ht.symm
      exact ⟨_, step_c_bit D two i p b, Or.inr ⟨_, rfl, (ih _ _).2 ⟨rfl, rfl, h⟩⟩⟩

/-- From `h i`, the prefix of length `n` of `y $ r` is a match of kind `t` exactly when
`n = |y| + 1`, `t` is the discarded kind and `D i` does not accept `y`. -/
theorem matchFrom_h_bits (i : Fin m) (y : List Bool) (r : List Sym) (n : ℕ) (t : κ) :
    (red D two kK kD).MatchFrom (.h i) (bits y ++ .dollar :: r) n t ↔
      n = y.length + 1 ∧ t = kD ∧ ¬ (D i).Accepts y := by
  rw [DFA.Accepts, Bool.not_eq_true]
  cases y with
  | nil =>
    rw [bits, List.map_nil, List.nil_append, matchFrom_cons]
    change (∃ q', step D two (.h i) .dollar = some q' ∧ _) ↔ _
    simp only [step, DFA.eval, List.foldl_nil]
    cases hp : (D i).acc (D i).start
    · constructor
      · rintro ⟨q', hq', ⟨rfl, hacc⟩ | ⟨k, _, hk⟩⟩
        · cases Option.some.inj hq'
          exact ⟨rfl, (Option.some.inj hacc).symm, rfl⟩
        · cases Option.some.inj hq'
          exact absurd hk
            (not_matchFrom_of_dead (A := red D two kK kD) (q := .f) (step_f D two) r k t)
      · rintro ⟨rfl, ht, _⟩
        obtain rfl := ht.symm
        exact ⟨.f, by simp, Or.inl ⟨rfl, rfl⟩⟩
    · simp
  | cons b y =>
    rw [bits, List.map_cons, List.cons_append, matchFrom_cons]
    constructor
    · rintro ⟨q', hq', ⟨rfl, hacc⟩ | ⟨k, rfl, hk⟩⟩
      · cases Option.some.inj ((step_h_bit D two i b).symm.trans hq')
        cases hacc
      · cases Option.some.inj ((step_h_bit D two i b).symm.trans hq')
        obtain ⟨rfl, rfl, h⟩ := (matchFrom_c D two kK kD i _ y r _ _).1 hk
        exact ⟨rfl, rfl, h⟩
    · rintro ⟨rfl, ht, h⟩
      obtain rfl := ht.symm
      exact ⟨_, step_h_bit D two i b,
        Or.inr ⟨_, rfl, (matchFrom_c D two kK kD i _ y r _ _).2 ⟨rfl, rfl, h⟩⟩⟩

/-- From `h i`, the prefix of length `n` of `xᵏ y $ r` is a match of kind `t` exactly when
`n = k + |y| + 1`, `t` is the discarded kind and `D j` does not accept `y`, for `j = i + k`. -/
theorem matchFrom_h_x (k : ℕ) (i j : Fin m) (hj : j.val = i.val + k) (y : List Bool) (r : List Sym)
    (n : ℕ) (t : κ) :
    (red D two kK kD).MatchFrom (.h i) (List.replicate k .x ++ (bits y ++ .dollar :: r)) n t ↔
      n = k + y.length + 1 ∧ t = kD ∧ ¬ (D j).Accepts y := by
  induction k generalizing i n with
  | zero =>
    obtain rfl : j = i := Fin.ext hj
    rw [List.replicate_zero, List.nil_append, matchFrom_h_bits, Nat.zero_add]
  | succ k ih =>
    have hi : i.val + 1 < m := by have := j.isLt; omega
    have hstep := step_h_x D two i ⟨i.val + 1, hi⟩ rfl
    rw [List.replicate_succ, List.cons_append, matchFrom_cons]
    constructor
    · rintro ⟨q', hq', ⟨rfl, hacc⟩ | ⟨k', rfl, hk⟩⟩
      · cases Option.some.inj (hstep.symm.trans hq')
        simp [red, accept] at hacc
      · cases Option.some.inj (hstep.symm.trans hq')
        obtain ⟨rfl, rfl, h⟩ := (ih _ (by simp; omega) _).1 hk
        exact ⟨by omega, rfl, h⟩
    · rintro ⟨rfl, ht, h⟩
      obtain rfl := ht.symm
      exact ⟨_, hstep,
        Or.inr ⟨k + y.length + 1, by omega, (ih _ (by simp; omega) _).2 ⟨rfl, rfl, h⟩⟩⟩

/-- The third observation: where the remaining input is `xⁱ y $ r` with `1 ≤ i ≤ m`, the tokens that
are prefixes of it are the single symbol `x` and, exactly when `y ∉ L(Aᵢ)`, the tester `xⁱ y $`. -/
theorem match_tester (i : Fin m) (y : List Bool) (r : List Sym) (n : ℕ) (t : κ) :
    (red D two kK kD).Match (List.replicate (i.val + 1) .x ++ (bits y ++ .dollar :: r)) n t ↔
      (n = 1 ∧ t = kD) ∨ (n = i.val + y.length + 2 ∧ t = kD ∧ ¬ (D i).Accepts y) := by
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hstep : (red D two kK kD).step .q0 .x = some (.h ⟨0, hm⟩) := by simp [red, step, hm]
  rw [Match, List.replicate_succ, List.cons_append, matchFrom_cons]
  constructor
  · rintro ⟨q', hq', ⟨rfl, hacc⟩ | ⟨k', rfl, hk⟩⟩
    · cases Option.some.inj (hstep.symm.trans hq')
      exact Or.inl ⟨rfl, by simpa [red, accept] using hacc.symm⟩
    · cases Option.some.inj (hstep.symm.trans hq')
      obtain ⟨rfl, rfl, h⟩ := (matchFrom_h_x D two kK kD i.val ⟨0, hm⟩ i (by simp) y r _ _).1 hk
      exact Or.inr ⟨by omega, rfl, h⟩
  · rintro (⟨rfl, ht⟩ | ⟨rfl, ht, h⟩) <;> obtain rfl := ht.symm
    · exact ⟨_, hstep, Or.inl ⟨rfl, by simp [red, accept]⟩⟩
    · exact ⟨_, hstep, Or.inr ⟨i.val + y.length + 1, rfl,
        (matchFrom_h_x D two kK kD i.val ⟨0, hm⟩ i (by simp) y r _ _).2 ⟨rfl, rfl, h⟩⟩⟩

/-- Where `y ∈ L(Aᵢ)` the scanner emits the single symbol `x`. -/
theorem longestMatch_x (i : Fin m) {y : List Bool} (hy : (D i).Accepts y) (r : List Sym) :
    (red D two kK kD).LongestMatch
      (List.replicate (i.val + 1) .x ++ (bits y ++ .dollar :: r)) 1 kD := by
  refine ⟨(match_tester D two kK kD i y r 1 kD).2 (Or.inl ⟨rfl, rfl⟩), fun n t h ↦ ?_⟩
  rcases (match_tester D two kK kD i y r n t).1 h with ⟨rfl, _⟩ | ⟨_, _, h⟩
  · exact Nat.le_refl 1
  · exact absurd hy h

/-- Where `y ∉ L(Aᵢ)` the scanner emits the tester `xⁱ y $`. -/
theorem longestMatch_tester (i : Fin m) {y : List Bool} (hy : ¬ (D i).Accepts y) (r : List Sym) :
    (red D two kK kD).LongestMatch (List.replicate (i.val + 1) .x ++ (bits y ++ .dollar :: r))
      (i.val + y.length + 2) kD := by
  refine ⟨(match_tester D two kK kD i y r _ kD).2 (Or.inr ⟨rfl, rfl, hy⟩), fun n t h ↦ ?_⟩
  rcases (match_tester D two kK kD i y r n t).1 h with ⟨rfl, _⟩ | ⟨rfl, _, _⟩
  · omega
  · exact Nat.le_refl _

/-! ### The scans of the proof -/

/-- The scan of `y r`, for a binary word `y`, emits each digit of `y` as a discarded token of length
`1` and then the tokens of the scan of `r`. -/
theorem tok_bits (y : List Bool) (r : List Sym) :
    (red D two kK kD).tok (bits y ++ r) =
      List.replicate y.length (kD, 1) ++ (red D two kK kD).tok r := by
  induction y with
  | nil => rfl
  | cons b y ih =>
    rw [bits, List.map_cons, List.cons_append,
      tok_of_longestMatch (longestMatch_bit D two kK kD b _)]
    rw [List.drop_one, List.tail_cons, ← bits, ih]
    rfl

/-- While `y ∈ L(A_j)` for the indices in turn, the scan of `xʲ y $ r` emits single symbols `x`. -/
theorem tok_x_of_accepts (y : List Bool) (r : List Sym) (j k : ℕ) (hjk : j + k ≤ m)
    (hy : ∀ i : Fin m, j ≤ i.val → i.val < j + k → (D i).Accepts y) :
    (red D two kK kD).tok (List.replicate (j + k) .x ++ (bits y ++ .dollar :: r)) =
      List.replicate k (kD, 1) ++
        (red D two kK kD).tok (List.replicate j .x ++ (bits y ++ .dollar :: r)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hl :=
      longestMatch_x D two kK kD ⟨j + k, by omega⟩ (hy ⟨j + k, by omega⟩ (by simp) (by simp)) r
    rw [← Nat.add_assoc, tok_of_longestMatch hl, List.replicate_succ (n := j + k),
      List.cons_append, List.drop_one,
      List.tail_cons, ih (by omega) (fun i h₁ h₂ ↦ hy i h₁ (by omega))]
    rfl

/-- If some `Aᵢ` with `i ≤ j` rejects `y`, the scan of `xʲ y $` emits single symbols `x` and a
tester, all discarded, and consumes the input. -/
theorem tok_x_of_rejects (y : List Bool) (j : ℕ) (hj : j ≤ m)
    (hy : ∃ i : Fin m, i.val < j ∧ ¬ (D i).Accepts y) :
    (∀ p ∈ (red D two kK kD).tok (List.replicate j .x ++ (bits y ++ [.dollar])), p.1 = kD) ∧
      (red D two kK kD).con (List.replicate j .x ++ (bits y ++ [.dollar])) = j + y.length + 1 := by
  induction j with
  | zero =>
    obtain ⟨i, hi, _⟩ := hy
    omega
  | succ j ih =>
    by_cases hacc : (D ⟨j, hj⟩).Accepts y
    · have hl := longestMatch_x D two kK kD ⟨j, hj⟩ hacc []
      have hy' : ∃ i : Fin m, i.val < j ∧ ¬ (D i).Accepts y := by
        obtain ⟨i, hi, hrej⟩ := hy
        refine ⟨i, ?_, hrej⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
        · exact h
        · obtain rfl : i = ⟨j, hj⟩ := Fin.ext h
          exact absurd hacc hrej
      obtain ⟨h₁, h₂⟩ := ih (by omega) hy'
      have hd : (List.replicate (j + 1) Sym.x ++ (bits y ++ [Sym.dollar])).drop 1 =
          List.replicate j .x ++ (bits y ++ [.dollar]) := rfl
      refine ⟨fun p hp ↦ ?_, ?_⟩
      · rw [tok_of_longestMatch hl, hd] at hp
        rcases List.mem_cons.1 hp with rfl | hp
        · rfl
        · exact h₁ p hp
      · rw [con_of_longestMatch hl, hd, h₂]
        omega
    · have hl := longestMatch_tester D two kK kD ⟨j, hj⟩ hacc []
      have hd : (List.replicate (j + 1) Sym.x ++
        (bits y ++ [Sym.dollar])).drop (j + y.length + 2) = [] :=
        List.drop_eq_nil_of_le (by simp [bits]; omega)
      refine ⟨fun p hp ↦ ?_, ?_⟩
      · rw [tok_of_longestMatch hl, hd, tok_nil] at hp
        rcases List.mem_cons.1 hp with rfl | hp
        · rfl
        · cases hp
      · rw [con_of_longestMatch hl, hd]
        simp [con]
        omega

/-- If no word is accepted by every `Aᵢ`, the scan of `# xᵐ y $` consumes it and emits discarded
tokens only. -/
theorem tok_chunk_of_rejects (y : List Bool) (hy : ∃ i, ¬ (D i).Accepts y) :
    (red D two kK kD).Complete (chunk m y) ∧ ∀ p ∈ (red D two kK kD).tok (chunk m y), p.1 = kD := by
  obtain ⟨i, hi⟩ := hy
  obtain ⟨h₁, h₂⟩ := tok_x_of_rejects D two kK kD y m (Nat.le_refl m) ⟨i, i.isLt, hi⟩
  have hl := longestMatch_hash D two kK kD (List.replicate m .x ++ (bits y ++ [.dollar]))
  refine ⟨?_, fun p hp ↦ ?_⟩
  · rw [Complete, chunk, con_of_longestMatch hl, List.drop_one, List.tail_cons, h₂]
    simp [bits]
    omega
  · rw [chunk, tok_of_longestMatch hl, List.drop_one, List.tail_cons] at hp
    rcases List.mem_cons.1 hp with rfl | hp
    · rfl
    · exact h₁ p hp

/-- If `y` is accepted by every `Aᵢ`, the scan of `# xᵐ y $` emits `#`, the symbols `x` and the
symbols of `y` one at a time and then stands at the final `$`. -/
theorem tok_chunk_of_accepts (y : List Bool) (hy : ∀ i, (D i).Accepts y) :
    (red D two kK kD).tok (chunk m y) =
      List.replicate (1 + m + y.length) (kD, 1) ++ (red D two kK kD).tok [.dollar] := by
  have hx := tok_x_of_accepts D two kK kD y [] 0 m (by omega) (fun i _ _ ↦ hy i)
  rw [Nat.zero_add, List.replicate_zero, List.nil_append, tok_bits] at hx
  rw [chunk, tok_of_longestMatch (longestMatch_hash D two kK kD _),
    List.drop_one, List.tail_cons, hx,
    List.replicate_add, List.replicate_add, List.replicate_one]
  simp only [List.append_assoc, List.nil_append, List.cons_append]

end Red

/-! ### Automata that follow a source automaton through a coding of the six symbols -/

section Follows

variable {β : Type x} {σ : Type v} {σ' : Type u} {κ : Type w}

/-- The image of a token sequence of `z` under a coding: each token keeps its kind and takes the
length of the image of the piece of `z` it spans. -/
def img (code : Sym → List β) : List Sym → List (κ × ℕ) → List (κ × ℕ)
  | _, [] => []
  | z, p :: ts => (p.1, ((z.take p.2).flatMap code).length) :: img code (z.drop p.2) ts

/-- Every token of an image has the kind of some token of the original sequence. -/
theorem mem_img {code : Sym → List β} {z : List Sym} {ts : List (κ × ℕ)} {p : κ × ℕ}
    (hp : p ∈ img code z ts) :
    ∃ p' ∈ ts, p'.1 = p.1 := by
  induction ts generalizing z with
  | nil => cases hp
  | cons p₀ ts ih =>
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨p₀, List.mem_cons_self, rfl⟩
    · obtain ⟨p', hp', h⟩ := ih hp
      exact ⟨p', List.mem_cons_of_mem _ hp', h⟩

/-- The lengths in the image of a token sequence of `z` add up to the length of the image of the
part of `z` that the sequence spans. -/
theorem lens_img (code : Sym → List β) (z : List Sym) (ts : List (κ × ℕ)) :
    lens (img code z ts) = ((z.take (lens ts)).flatMap code).length := by
  induction ts generalizing z with
  | nil => simp [img]
  | cons p ts ih =>
    simp only [img, lens_cons, ih, List.take_add, List.flatMap_append, List.length_append]

/-- The image of `ts ++ ts'` is the image of `ts` followed by the image of `ts'` over `z` with the
part spanned by `ts` dropped. -/
theorem img_append (code : Sym → List β) (z : List Sym) (ts ts' : List (κ × ℕ)) :
    img code z (ts ++ ts') = img code z ts ++ img code (z.drop (lens ts)) ts' := by
  induction ts generalizing z with
  | nil => simp [img]
  | cons p ts ih => simp [img, ih, List.drop_drop]

/-- When every token of `ts` has its kind in `I`, `π_I` deletes the whole image of `ts`. -/
theorem kept_img (code : Sym → List β) (z : List Sym) {ts : List (κ × ℕ)} (I : κ → Prop)
    [DecidablePred I] (h : ∀ p ∈ ts, I p.1) :
    kept I (img code z ts) = [] :=
  kept_eq_nil I fun p hp ↦ by
    obtain ⟨p', hp', h'⟩ := mem_img hp
    exact h' ▸ h p' hp'

/-- A word that is empty or ends with `$`. -/
def Closed (z : List Sym) : Prop := z = [] ∨ ∃ u, z = u ++ [.dollar]

/-- Dropping symbols from the front of a word that is empty or ends with `$` leaves a word that is
empty or ends with `$`. -/
theorem Closed.drop {z : List Sym} (hz : Closed z) (n : ℕ) : Closed (z.drop n) := by
  rcases hz with rfl | ⟨u, rfl⟩
  · exact Or.inl List.drop_nil
  · rcases Nat.le_total n u.length with h | h
    · exact Or.inr ⟨u.drop n, List.drop_append_of_le_length h⟩
    · rcases Nat.eq_or_lt_of_le h with h | h
      · exact Or.inr ⟨[], by rw [← h, List.drop_left]; rfl⟩
      · exact Or.inl (List.drop_eq_nil_of_le (by simp; omega))

/-- The right chunk `# xᵐ y $` is a word that is empty or ends with `$`. -/
theorem closed_chunk (m : ℕ) (y : List Bool) : Closed (chunk m y) :=
  Or.inr ⟨.hash :: (List.replicate m .x ++ bits y), by simp [chunk]⟩

/-- `B` follows `A` through `code`: the image of a token is a token of the same kind, at a dead end
the longest match and the absence of a match carry over to the image followed by any input, and a
token of `B` with the image `hb` of `#` strictly inside is the image of a token of `A` with `#` at
the corresponding place. -/
structure Follows (A : Automaton Sym σ κ) (B : Automaton β σ' κ)
  (code : Sym → List β) (hb : β) : Prop where
  /-- No image of a symbol is empty. -/
  code_ne : ∀ s, code s ≠ []
  /-- The image of `#` is the single symbol `hb`. -/
  code_hash : code .hash = [hb]
  /-- The image of a token is a token of the same kind. -/
  token : ∀ {z q t}, A.run A.init z = some q → A.accept q = some t →
    ∃ q', B.run B.init (z.flatMap code) = some q' ∧ B.accept q' = some t
  /-- The longest match carries over. -/
  longest : ∀ {z k t}, DeadEnd A z → A.LongestMatch z k t →
    ∀ r, B.LongestMatch (z.flatMap code ++ r) ((z.take k).flatMap code).length t
  /-- The absence of a match carries over. -/
  halt : ∀ {z}, z ≠ [] → DeadEnd A z → (∀ n t, ¬ A.Match z n t) → ∀ r n t,
    ¬ B.Match (z.flatMap code ++ r) n t
  /-- A token with `hb` strictly inside is the image of a token with `#` strictly inside. -/
  inside : ∀ {X n t j}, B.Match X n t → 0 < j → j < n → X[j]? = some hb →
    ∃ z₁ z₂ q, X.take n = (z₁ ++ .hash :: z₂).flatMap code ∧
      A.run A.init (z₁ ++ .hash :: z₂) = some q ∧
      A.accept q = some t ∧ z₁ ≠ [] ∧ j = (z₁.flatMap code).length

/-- Every automaton over the six symbols follows itself through the identity coding. -/
theorem follows_self (A : Automaton Sym σ κ) : Follows A A (fun s ↦ [s]) .hash where
  code_ne := by simp
  code_hash := rfl
  token := fun {z q t} hrun hacc ↦ ⟨q, by rwa [List.flatMap_singleton'], hacc⟩
  longest := fun {z k t} hd hl r ↦ by
    simp only [List.flatMap_singleton', List.length_take, Nat.min_eq_left hl.1.le_length]
    exact hd.longestMatch hl r
  halt := fun {z} _ hd hno r n t ↦ by
    rw [List.flatMap_singleton']
    exact hd.not_match hno r n t
  inside := fun {X n t j} hm hj hjn hX ↦ by
    obtain ⟨_, hn, qa, hrun, hacc⟩ := hm
    have h2 : j < (X.take n).length := by rw [List.length_take]; omega
    have h3 : (X.take n)[j] = Sym.hash := by
      rw [List.getElem_take]
      exact Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans hX)
    have hsplit : X.take n = (X.take n).take j ++ Sym.hash :: (X.take n).drop (j + 1) := by
      rw [← h3, ← List.drop_eq_getElem_cons h2, List.take_append_drop]
    refine ⟨(X.take n).take j, (X.take n).drop (j + 1), qa, ?_, ?_, hacc, ?_, ?_⟩
    · rw [List.flatMap_singleton']
      exact hsplit
    · rw [← hsplit]
      exact hrun
    · intro h0
      have := congrArg List.length h0
      rw [List.length_take, List.length_nil] at this
      omega
    · rw [List.flatMap_singleton', List.length_take]
      omega

variable {A : Automaton Sym σ κ} {B : Automaton β σ' κ} {code : Sym → List β} {hb : β}

/-- The scanner of `B` follows the scanner of `A`: on the image of a word `z` that is empty or ends
with `$`, followed by any input `r`, it emits the images of the tokens the scan of `z` emits. If the
scan of `z` consumes `z` it then proceeds as the scan of `r`, and otherwise it halts where the scan
of `z` halts. -/
theorem Follows.tok (F : Follows A B code hb) (hdead : ∀ u, DeadEnd A (u ++ [.dollar]))
    {z : List Sym} (hz : Closed z) (r : List β) :
    (A.Complete z → B.tok (z.flatMap code ++ r) = img code z (A.tok z) ++ B.tok r) ∧
      (¬ A.Complete z → B.tok (z.flatMap code ++ r) = img code z (A.tok z)) := by
  induction z using tok_induction (A := A) with
  | halt z hno htok =>
    rw [htok]
    cases z with
    | nil => exact ⟨fun _ ↦ rfl, fun h ↦ absurd (by simp [Complete, con]) h⟩
    | cons a z =>
      have hd : DeadEnd A (a :: z) := by
        rcases hz with h | ⟨u, hu⟩
        · cases h
        · rw [hu]
          exact hdead u
      have hB := tok_of_no_match (F.halt (List.cons_ne_nil a z) hd hno r)
      refine ⟨fun hc ↦ ?_, fun _ ↦ hB⟩
      rw [Complete, con_of_tok_nil htok] at hc
      cases hc
  | emit z n t hl htok ih =>
    have hn := hl.1.pos
    have hlen := hl.1.le_length
    have hd : DeadEnd A z := by
      rcases hz with h | ⟨u, hu⟩
      · subst h
        simp at hlen
        omega
      · rw [hu]
        exact hdead u
    have hlB := F.longest hd hl r
    have hz' : z.flatMap code = (z.take n).flatMap code ++ (z.drop n).flatMap code := by
      rw [← List.flatMap_append, List.take_append_drop]
    have hsplit : (z.flatMap code ++ r).drop ((z.take n).flatMap code).length =
      (z.drop n).flatMap code ++ r := by
      rw [hz', List.append_assoc, List.drop_left]
    obtain ⟨ih₁, ih₂⟩ := ih (hz.drop n)
    have himg : img code z (A.tok z) =
        (t, ((z.take n).flatMap code).length) :: img code (z.drop n) (A.tok (z.drop n)) := by
      rw [htok]
      rfl
    rw [tok_of_longestMatch hlB, hsplit, himg]
    refine ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩
    · rw [ih₁ ((complete_drop_iff hl).1 hc)]
      rfl
    · rw [ih₂ (fun h ↦ hc ((complete_drop_iff hl).2 h))]

end Follows

/-! ### Safety of `#` for every automaton that follows the reduction automaton -/

section Safety

variable {m : ℕ} {Q : Fin m → Type u} (D : ∀ i, DFA (Q i)) (two : Bool) {κ : Type w} (kK kD : κ)
  {β : Type x} {σ' : Type v} {B : Automaton β σ' κ} {code : Sym → List β} {hb : β}

/-- In an automaton that follows the reduction automaton, the scan of the image of `[` emits that
image as one discarded token. -/
theorem Follows.tok_lb (F : Follows (red D two kK kD) B code hb) :
    B.tok (code .lb) = [(kD, (code .lb).length)] := by
  obtain ⟨q', hq', hacc'⟩ := F.token (z := [.lb]) (q := .g) (t := kD) rfl rfl
  rw [List.flatMap_singleton] at hq'
  exact tok_single (F.code_ne _) hq' hacc'

/-- In an automaton that follows the reduction automaton, the scan of the image of the wrapper emits
that image as one discarded token. -/
theorem Follows.tok_wrapper (F : Follows (red D two kK kD) B code hb) (y : List Bool) :
    B.tok ((wrapper m y).flatMap code) = [(kD, ((wrapper m y).flatMap code).length)] := by
  obtain ⟨q', hq', hacc'⟩ := F.token (run_wrapper D two kK kD y) (t := kD) rfl
  refine tok_single (fun h0 ↦ F.code_ne .lb ?_) hq' hacc'
  rw [wrapper, List.flatMap_cons] at h0
  exact (List.append_eq_nil_iff.1 h0).1

/-- The cut of the coded wrapper: the image of `#` stands at the offset where the image of `[` ends,
the left chunk is the image of `[` and the right chunk is the image of `# xᵐ y $`. -/
theorem Follows.wrapper_cut (F : Follows (red D two kK kD) B code hb) (y : List Bool) :
    0 < (code .lb).length ∧ (code .lb).length < ((wrapper m y).flatMap code).length ∧
      ((wrapper m y).flatMap code)[(code .lb).length]? = some hb ∧
      ((wrapper m y).flatMap code).take (code .lb).length = code .lb ∧
      ((wrapper m y).flatMap code).drop (code .lb).length = (chunk m y).flatMap code := by
  have hw : (wrapper m y).flatMap code =
      code .lb ++ hb :: (List.replicate m Sym.x ++ (bits y ++ [Sym.dollar])).flatMap code := by
    rw [wrapper, chunk, List.flatMap_cons, List.flatMap_cons, F.code_hash]
    rfl
  have hc : (chunk m y).flatMap code =
    hb :: (List.replicate m Sym.x ++ (bits y ++ [Sym.dollar])).flatMap code := by
    rw [chunk, List.flatMap_cons, F.code_hash]
    rfl
  refine ⟨List.length_pos_iff.2 (F.code_ne _), ?_, ?_, ?_, ?_⟩
  · rw [hw, List.length_append, List.length_cons]
    omega
  · rw [hw, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  · rw [hw, List.take_left]
  · rw [hw, hc, List.drop_left]

/-- If no word is accepted by every `Aᵢ` then the image of `#` is safe modulo every `I` that
contains the discarded kind, in every automaton that follows the reduction automaton. -/
theorem Follows.safeMod (F : Follows (red D two kK kD) B code hb) (I : κ → Prop) [DecidablePred I]
    (hI : I kD) (hno : ¬ ∃ y, ∀ i, (D i).Accepts y) :
    B.SafeMod I hb := by
  intro w hw c hc0 hcw hwc
  by_cases hbd : B.Boundary w c
  · obtain ⟨h₁, h₂, h₃⟩ := cut_at_boundary hw hbd (Nat.le_of_lt hcw)
    exact ⟨h₁, h₂, by rw [h₃, kept_append]⟩
  · obtain ⟨k, s, n, t, hk, hsc, hcn, hl, htok⟩ := cut_inside hw hcw hbd
    have hX : (w.drop s)[c - s]? = some hb := by
      rw [List.getElem?_drop, show s + (c - s) = c by omega]
      exact hwc
    obtain ⟨z₁, z₂, q, hz, hrun, hacc, hz₁, hj⟩ := F.inside hl.1 (by omega) (by omega) hX
    obtain ⟨ht, rfl, y, hch⟩ := wrapper_of_hash_inside D two kK kD hrun hacc hz₁
    rw [List.singleton_append, List.flatMap_cons, hch] at hz
    rw [List.flatMap_singleton] at hj
    have hnle := hl.1.le_length
    rw [List.length_drop] at hnle
    have hws : w.drop s = code .lb ++ ((chunk m y).flatMap code ++ w.drop (s + n)) := by
      rw [← List.append_assoc, ← hz, ← List.drop_drop, List.take_append_drop]
    have hv : w.drop c = (chunk m y).flatMap code ++ w.drop (s + n) := by
      have h : w.drop c = (w.drop s).drop (c - s) := by
        rw [List.drop_drop, show s + (c - s) = c by omega]
      rw [h, hws, hj, List.drop_left]
    have hu : (w.take c).drop s = code .lb := by
      rw [List.drop_take, hws, hj, List.take_left]
    have htu : B.tok (w.take c) = (B.tok w).take k ++ [(kD, (code .lb).length)] := by
      have h := tok_prefix (A := B) (List.take_prefix c w) k (by rw [hk, List.length_take]; omega)
      rw [hk, hu, F.tok_lb D two kK kD] at h
      exact h
    obtain ⟨y', hy'⟩ : ∃ i, ¬ (D i).Accepts y := not_forall.1 fun hy ↦ hno ⟨y, hy⟩
    obtain ⟨hcc, hD⟩ := tok_chunk_of_rejects D two kK kD y ⟨y', hy'⟩
    have htv := (F.tok (deadEnd_dollar D two kK kD) (closed_chunk m y) (w.drop (s + n))).1 hcc
    rw [← hv] at htv
    have hs : lens ((B.tok w).take k) = s := hk
    have hcon : lens (B.tok (w.drop (s + n))) = (w.drop (s + n)).length := by
      have h : B.con w = s + (n + lens (B.tok (w.drop (s + n)))) := by
        rw [con, htok, lens_append, lens_cons, hs]
      rw [Complete] at hw
      rw [List.length_drop]
      omega
    have hcc' : lens ((red D two kK kD).tok (chunk m y)) = (chunk m y).length := hcc
    refine ⟨?_, ?_, ?_⟩
    · rw [Complete, con, htu, lens_append, hs, List.length_take, lens_cons, lens_nil]
      omega
    · rw [Complete, con, htv, lens_append, lens_img, hcc',
        List.take_length, hcon, hv, List.length_append]
    · rw [htok, htu, htv]
      simp only [kept_append]
      rw [kept_cons_of_mem I (p := (t, n)) (ht ▸ hI),
        kept_cons_of_mem I (p := (kD, (code Sym.lb).length)) hI,
        kept_img code _ I (fun p hp ↦ hD p hp ▸ hI)]
      simp

/-- The right chunk `# xᵐ y $` is `#` followed by `xᵐ y`, followed by `$`. -/
theorem chunk_eq_append (m : ℕ) (y : List Bool) :
    chunk m y = (Sym.hash :: (List.replicate m Sym.x ++ bits y)) ++ [Sym.dollar] := by
  simp [chunk]

/-- With two kinds, if `y` is accepted by every `Aᵢ` then the right chunk of the coded wrapper has
the kept stream that consists of the image of `$`. -/
theorem Follows.kept_chunk (F : Follows (red D true kK kD) B code hb) (I : κ → Prop)
    [DecidablePred I] (hI : I kD) (hK : ¬ I kK) {y : List Bool} (hy : ∀ i, (D i).Accepts y) :
    kept I (B.tok ((chunk m y).flatMap code)) = [(kK, (code .dollar).length)] := by
  have hA := tok_chunk_of_accepts D true kK kD y hy
  rw [tok_of_longestMatch (longestMatch_dollar D kK kD []), List.drop_one,
    List.tail_cons, tok_nil] at hA
  have hlens : lens (List.replicate (1 + m + y.length) (kD, 1)) = 1 + m + y.length := by simp [lens]
  have hcomp : (red D true kK kD).Complete (chunk m y) := by
    rw [Complete, con, hA, lens_append, hlens]
    simp [chunk, bits]
    omega
  have htv := (F.tok (deadEnd_dollar D true kK kD) (closed_chunk m y) []).1 hcomp
  have hdrop : (chunk m y).drop (1 + m + y.length) = [.dollar] := by
    rw [chunk_eq_append, List.drop_left' (by simp [bits]; omega)]
  rw [List.append_nil, tok_nil, List.append_nil, hA, img_append, hlens, hdrop] at htv
  rw [htv, kept_append, kept_img code _ I (fun p hp ↦ (List.eq_of_mem_replicate hp) ▸ hI)]
  simp [img, kept_cons_of_not_mem I (p := (kK, (code Sym.dollar).length)) hK]

/-- With a single kind, if `y` is accepted by every `Aᵢ` then the right chunk of the coded wrapper
is not completely tokenizable. -/
theorem Follows.not_complete_chunk (F : Follows (red D false kK kD) B code hb) {y : List Bool}
    (hy : ∀ i, (D i).Accepts y) : ¬ B.Complete ((chunk m y).flatMap code) := by
  have hA := tok_chunk_of_accepts D false kK kD y hy
  rw [tok_of_no_match (not_match_dollar D kK kD []), List.append_nil] at hA
  have hlens : lens (List.replicate (1 + m + y.length) (kD, 1)) = 1 + m + y.length := by simp [lens]
  have hcomp : ¬ (red D false kK kD).Complete (chunk m y) := by
    rw [Complete, con, hA, hlens]
    simp [chunk, bits]
    omega
  have htv := (F.tok (deadEnd_dollar D false kK kD) (closed_chunk m y) []).2 hcomp
  have htake : (chunk m y).take (1 + m + y.length) =
    Sym.hash :: (List.replicate m Sym.x ++ bits y) := by
    rw [chunk_eq_append, List.take_left' (by simp [bits]; omega)]
  rw [List.append_nil, hA] at htv
  rw [Complete, con, htv, lens_img, hlens, htake]
  conv => rhs; rw [chunk_eq_append, List.flatMap_append, List.length_append, List.flatMap_singleton]
  have := List.length_pos_iff.2 (F.code_ne .dollar)
  omega

/-- With two kinds, if some word is accepted by every `Aᵢ` then the image of `#` is not safe modulo
any `I` that contains the discarded kind and not the kept one. -/
theorem Follows.not_safeMod_two (F : Follows (red D true kK kD) B code hb) (I : κ → Prop)
    [DecidablePred I] (hI : I kD) (hK : ¬ I kK) {y : List Bool} (hy : ∀ i, (D i).Accepts y) :
    ¬ B.SafeMod I hb := by
  intro hs
  obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := F.wrapper_cut D true kK kD y
  have htw := F.tok_wrapper D true kK kD y
  obtain ⟨_, _, h⟩ := hs _ (by simp [Complete, con, htw]) _ h₀ h₁ h₂
  rw [h₃, h₄, htw, F.tok_lb D true kK kD, F.kept_chunk D kK kD I hI hK hy, kept_cons_of_mem I hI,
    kept_cons_of_mem I hI] at h
  cases h

/-- With a single kind, if some word is accepted by every `Aᵢ` then the image of `#` is not safe
modulo any `I`. -/
theorem Follows.not_safeMod_one (F : Follows (red D false kK kD) B code hb) (I : κ → Prop)
    [DecidablePred I] {y : List Bool} (hy : ∀ i, (D i).Accepts y) :
    ¬ B.SafeMod I hb := by
  intro hs
  obtain ⟨h₀, h₁, h₂, _, h₄⟩ := F.wrapper_cut D false kK kD y
  have htw := F.tok_wrapper D false kK kD y
  obtain ⟨_, h, _⟩ := hs _ (by simp [Complete, con, htw]) _ h₀ h₁ h₂
  rw [h₄] at h
  exact F.not_complete_chunk D kK kD hy h

end Safety

/-! ### The state count -/

section Count

variable {m : ℕ} (Q : Fin m → Type u)

/-- The states with two kinds, listed: five single states, the chain `h`, the chain `g₀, …, g_m` and
the copies. -/
def stEquivTwo :
    St Q true ≃
      Option (Option (Option (Option (Option (Fin m ⊕ (Fin (m + 1) ⊕ (Σ i, Q i))))))) where
  toFun
    | .q0 => none
    | .g => some none
    | .fK _ => some (some none)
    | .fD => some (some (some none))
    | .f => some (some (some (some none)))
    | .h i => some (some (some (some (some (.inl i)))))
    | .gc j => some (some (some (some (some (.inr (.inl j))))))
    | .c i p => some (some (some (some (some (.inr (.inr ⟨i, p⟩))))))
  invFun
    | none => .q0
    | some none => .g
    | some (some none) => .fK rfl
    | some (some (some none)) => .fD
    | some (some (some (some none))) => .f
    | some (some (some (some (some (.inl i))))) => .h i
    | some (some (some (some (some (.inr (.inl j)))))) => .gc j
    | some (some (some (some (some (.inr (.inr ⟨i, p⟩)))))) => .c i p
  left_inv := by rintro (_ | _ | _ | _ | _ | _ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | _ | _ | _ | (_ | _ | ⟨_, _⟩)) <;> rfl

/-- The states with a single kind: there is no state `f_K`. -/
def stEquivOne :
    St Q false ≃ Option (Option (Option (Option (Fin m ⊕ (Fin (m + 1) ⊕ (Σ i, Q i)))))) where
  toFun
    | .q0 => none
    | .g => some none
    | .fD => some (some none)
    | .f => some (some (some none))
    | .h i => some (some (some (some (.inl i))))
    | .gc j => some (some (some (some (.inr (.inl j)))))
    | .c i p => some (some (some (some (.inr (.inr ⟨i, p⟩)))))
  invFun
    | none => .q0
    | some none => .g
    | some (some none) => .fD
    | some (some (some none)) => .f
    | some (some (some (some (.inl i)))) => .h i
    | some (some (some (some (.inr (.inl j))))) => .gc j
    | some (some (some (some (.inr (.inr ⟨i, p⟩))))) => .c i p
  left_inv := by rintro (_ | _ | _ | _ | _ | h | _ | _) <;> first | rfl | cases h
  right_inv := by rintro (_ | _ | _ | _ | (_ | _ | ⟨_, _⟩)) <;> rfl

/-- With two kinds the automaton has `|Q₁| + ⋯ + |Q_m| + 2m + 6` states. -/
theorem card_st_two [∀ i, Fintype (Q i)] [Fintype (St Q true)] :
    Fintype.card (St Q true) = (∑ i, Fintype.card (Q i)) + 2 * m + 6 := by
  rw [Fintype.card_congr (stEquivTwo Q)]
  simp [Fintype.card_sigma]
  omega

/-- With a single kind the state `f_K` is absent and the automaton has one state fewer. -/
theorem card_st_one [∀ i, Fintype (Q i)] [Fintype (St Q false)] :
    Fintype.card (St Q false) = (∑ i, Fintype.card (Q i)) + 2 * m + 5 := by
  rw [Fintype.card_congr (stEquivOne Q)]
  simp [Fintype.card_sigma]
  omega

end Count

/-! ### Theorem 6, the reduction over six symbols -/

section Main

variable {m : ℕ} {Q : Fin m → Type u} (D : ∀ i, DFA (Q i))

/-- The token automaton with the kept kind `K` and the discarded kind `D`. -/
abbrev twoKind : Automaton Sym (St Q true) Kind := red D true Kind.K Kind.D

/-- The token automaton with a single kind, which is discarded: the token `$` is removed. -/
abbrev oneKind : Automaton Sym (St Q false) Unit := red D false () ()

/-- **Theorem 6, two kinds, complete tokenization**. With `m ≥ 1` every one of the six symbols is a
token, so every input over the six symbols is completely tokenizable. -/
theorem twoKind_complete (hm : 0 < m) (w : List Sym) : (twoKind D).Complete w := by
  refine complete_of_symbols (A := twoKind D) (fun a ↦ ?_) w
  cases a
  · exact ⟨.fD, .D, rfl, rfl⟩
  · exact ⟨.fD, .D, rfl, rfl⟩
  · exact ⟨.h ⟨0, hm⟩, .D, by simp [red, step, hm], rfl⟩
  · exact ⟨.fK rfl, .K, rfl, rfl⟩
  · exact ⟨.g, .D, rfl, rfl⟩
  · exact ⟨.fD, .D, rfl, rfl⟩

/-- **Theorem 6, two kinds, the witness**. If `y` is accepted by every `Aᵢ` then the wrapper
`[ # xᵐ y $` is completely tokenizable with `#` at the cut `1`, its kept stream is empty, the left
chunk `[` has the empty kept stream and the right chunk `# xᵐ y $` has the kept stream `(K, 1)`. -/
theorem twoKind_witness {y : List Bool} (hy : ∀ i, (D i).Accepts y) :
    (twoKind D).Complete (wrapper m y) ∧ (wrapper m y)[1]? = some .hash ∧
      (wrapper m y).take 1 = [.lb] ∧ (wrapper m y).drop 1 = chunk m y ∧
      kept (· = Kind.D) ((twoKind D).tok (wrapper m y)) = [] ∧
      kept (· = Kind.D) ((twoKind D).tok [.lb]) = [] ∧
      kept (· = Kind.D) ((twoKind D).tok (chunk m y)) = [(.K, 1)] := by
  have F := follows_self (twoKind D)
  have htw := F.tok_wrapper D true Kind.K Kind.D y
  have htl := F.tok_lb D true Kind.K Kind.D
  have hk := F.kept_chunk D Kind.K Kind.D (· = Kind.D) rfl (by decide) hy
  rw [List.flatMap_singleton'] at htw hk
  refine ⟨by simp [Complete, con, htw], rfl, rfl, rfl, ?_, ?_, hk⟩
  · rw [htw]
    rfl
  · rw [htl]
    rfl

/-- **Theorem 6, two kinds**. In the token automaton over six symbols with the kept kind `K` and the
discarded kind `D`, the symbol `#` is safe modulo `{D}` exactly when no word is accepted by every
`Aᵢ`. -/
theorem twoKind_safeMod_iff :
    (twoKind D).SafeMod (· = Kind.D) .hash ↔ ¬ ∃ y, ∀ i, (D i).Accepts y := by
  constructor
  · rintro hs ⟨y, hy⟩
    exact (follows_self (twoKind D)).not_safeMod_two D Kind.K Kind.D
      (· = Kind.D) rfl (by decide) hy hs
  · exact (follows_self (twoKind D)).safeMod D true Kind.K Kind.D (· = Kind.D) rfl

/-- **Theorem 6, a single kind, the witness**. If `y` is accepted by every `Aᵢ` then the wrapper
`[ # xᵐ y $` is completely tokenizable with `#` at the cut `1`, and its right chunk `# xᵐ y $` is
not completely tokenizable. -/
theorem oneKind_witness {y : List Bool} (hy : ∀ i, (D i).Accepts y) :
    (oneKind D).Complete (wrapper m y) ∧ (wrapper m y)[1]? = some .hash ∧
      (wrapper m y).drop 1 = chunk m y ∧ ¬ (oneKind D).Complete (chunk m y) := by
  have F := follows_self (oneKind D)
  have htw := F.tok_wrapper D false () () y
  have hk := F.not_complete_chunk D () () hy
  rw [List.flatMap_singleton'] at htw hk
  exact ⟨by simp [Complete, con, htw], rfl, rfl, hk⟩

/-- **Theorem 6, a single kind**. In the token automaton over six symbols with the single kind,
which is discarded, the symbol `#` is safe modulo the set of all kinds exactly when no word is
accepted by every `Aᵢ`. -/
theorem oneKind_safeMod_iff :
    (oneKind D).SafeMod (fun _ ↦ True) .hash ↔ ¬ ∃ y, ∀ i, (D i).Accepts y := by
  constructor
  · rintro hs ⟨y, hy⟩
    exact (follows_self (oneKind D)).not_safeMod_one D () () (fun _ ↦ True) hy hs
  · exact (follows_self (oneKind D)).safeMod D false () () (fun _ ↦ True) trivial

/-- With a single kind not every input is completely tokenizable: no token begins with `$`. -/
theorem oneKind_not_complete : ¬ (oneKind D).Complete [.dollar] := by
  rw [Complete, con, tok_of_no_match (not_match_dollar D () () [])]
  simp

end Main

/-! ### A closed instance -/

section Instance

/-- The one-state automaton over `{0, 1}` that accepts every word, or none. -/
def trivialDFA (b : Bool) : DFA Unit := ⟨fun _ _ ↦ (), (), fun _ ↦ b⟩

/-- The family of the single automaton `trivialDFA b`. -/
def trivialFamily (b : Bool) : ∀ _ : Fin 1, DFA Unit := fun _ ↦ trivialDFA b

/-- The automaton `trivialDFA true` accepts every word. -/
theorem trivialDFA_accepts (y : List Bool) : (trivialDFA true).Accepts y := rfl

/-- The automaton `trivialDFA false` accepts no word. -/
theorem trivialDFA_rejects (y : List Bool) : ¬ (trivialDFA false).Accepts y := by
  simp [DFA.Accepts, trivialDFA]

/-- Where the automaton accepts every word, the wrapper `[ # x $` is one discarded token and its
right chunk ends with a kept token. -/
theorem trivial_accepts_tok :
    (twoKind (trivialFamily true)).tok (wrapper 1 []) = [(.D, 4)] ∧
      (twoKind (trivialFamily true)).tok (chunk 1 []) = [(.D, 1), (.D, 1), (.K, 1)] ∧
      (oneKind (trivialFamily true)).tok (chunk 1 []) = [((), 1), ((), 1)] := by
  decide

/-- Where the automaton accepts no word, the right chunk ends with a tester. -/
theorem trivial_rejects_tok :
    (twoKind (trivialFamily false)).tok (wrapper 1 []) = [(.D, 4)] ∧
      (twoKind (trivialFamily false)).tok (chunk 1 []) = [(.D, 1), (.D, 2)] ∧
      (oneKind (trivialFamily false)).tok (chunk 1 [true, false]) = [((), 1), ((), 4)] := by
  decide

/-- Where the automaton accepts every word, `#` is not safe modulo `{D}` in the token automaton with
two kinds. -/
theorem trivial_accepts_not_safe : ¬ (twoKind (trivialFamily true)).SafeMod (· = Kind.D) .hash :=
  fun h ↦ (twoKind_safeMod_iff _).1 h ⟨[], fun _ ↦ rfl⟩

/-- Where the automaton accepts no word, `#` is safe modulo `{D}` in the token automaton with two
kinds. -/
theorem trivial_rejects_safe : (twoKind (trivialFamily false)).SafeMod (· = Kind.D) .hash :=
  (twoKind_safeMod_iff _).2 fun ⟨y, hy⟩ ↦ trivialDFA_rejects y (hy 0)

end Instance

end Reduction

end SplitPoints
