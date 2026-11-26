module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Computability.NFA
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Vector.Defs
public import SplitPoints.Boundary

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Vector

/-!
# Proposition 5, exponentially many states

Proposition 5 of Section 5: complete and failed scans need exponentially many states.

For every `k ≥ 1` a token automaton with `k + 2` states over three symbols is given whose completely
tokenizable words are accepted by a deterministic automaton with `2 ^ k + 2` states and by no
nondeterministic automaton with fewer, and likewise for the words it does not tokenize completely.
The lower bounds are fooling-set bounds, proved once for the nondeterministic automata of mathlib.
-/

@[expose] public section

namespace SplitPoints

universe u v w

/-! ### The fooling-set bound -/

/-- The fooling-set bound: if `xᵢ yᵢ ∈ L` for every index `i`, and for distinct `i` and `j` one of
`xᵢ yⱼ` and `xⱼ yᵢ` lies outside `L`, then every nondeterministic automaton accepting `L` has at
least as many states as there are indices. -/
theorem card_le_of_fooling {α : Type u} {σ : Type v} {ι : Type w} [Fintype σ] [Fintype ι]
    (M : NFA α σ) {L : Language α} (hM : M.accepts = L) (x y : ι → List α)
    (hin : ∀ i, x i ++ y i ∈ L) (hout : ∀ i j, i ≠ j → x i ++ y j ∉ L ∨ x j ++ y i ∉ L) :
    Fintype.card ι ≤ Fintype.card σ := by
  subst hM
  have hmid : ∀ i, ∃ m, m ∈ M.evalFrom M.start (x i) ∧
    ∃ s ∈ M.accept, s ∈ M.evalFrom {m} (y i) := by
    intro i
    obtain ⟨s, hs, hev⟩ := NFA.mem_accepts.1 (hin i)
    rw [NFA.evalFrom_append, NFA.mem_evalFrom_iff_exists] at hev
    obtain ⟨m, hm, hsm⟩ := hev
    exact ⟨m, hm, s, hs, hsm⟩
  choose mid hmid₁ hmid₂ using hmid
  have splice : ∀ i j, mid i = mid j → x i ++ y j ∈ M.accepts := by
    intro i j h
    obtain ⟨s, hs, hsm⟩ := hmid₂ j
    refine NFA.mem_accepts.2 ⟨s, hs, ?_⟩
    rw [NFA.evalFrom_append, NFA.mem_evalFrom_iff_exists]
    exact ⟨mid j, h ▸ hmid₁ i, hsm⟩
  refine Fintype.card_le_of_injective mid fun i j hij ↦ ?_
  by_contra hne
  rcases hout i j hne with h | h
  · exact h (splice i j hij)
  · exact h (splice j i hij.symm)

/-! ### Scans through a loop at an accepting initial state -/

namespace Automaton

variable {α : Type u} {σ : Type v} {τ : Type w} {A : Automaton α σ τ}

/-- Behind a word that leads from the initial state back to it, the matches are those of the rest.
-/
theorem match_append_of_loop {x t : List α} (hx : A.run A.init x = some A.init) {m : ℕ} {t' : τ}
    (hm : 0 < m) :
    A.Match (x ++ t) (x.length + m) t' ↔ A.Match t m t' := by
  have hrun : A.run A.init ((x ++ t).take (x.length + m)) = A.run A.init (t.take m) := by
    rw [List.take_length_add_append, run_append, hx]
    rfl
  constructor
  · rintro ⟨_, hn, qa, hr, hacc⟩
    exact ⟨hm, by simpa using hn, qa, by rwa [hrun] at hr, hacc⟩
  · rintro ⟨_, hn, qa, hr, hacc⟩
    exact ⟨by omega, by simpa using hn, qa, by rwa [hrun], hacc⟩

/-- The first fact in the proof of Proposition 5, for every token automaton: a nonempty word that
leads from an accepting initial state back to it moves the committed offset of what follows by its
own length. -/
theorem con_append_of_loop {x : List α} {t₀ : τ} (hx : A.run A.init x = some A.init)
    (hacc : A.accept A.init = some t₀) (hne : x ≠ []) (t : List α) :
    A.con (x ++ t) = x.length + A.con t := by
  have hpos : 0 < x.length := List.length_pos_iff.2 hne
  have key : ∀ m t', A.Match (x ++ t) m t' → x.length < m → A.Match t (m - x.length) t' := by
    intro m t' hm hlt
    have h : m = x.length + (m - x.length) := by omega
    rw [h] at hm
    exact (match_append_of_loop hx (by omega)).1 hm
  rcases A.tok_cases t with ⟨htok, hno⟩ | ⟨n, tt, hl, _⟩
  · have hl : A.LongestMatch (x ++ t) x.length t₀ := by
      refine ⟨⟨hpos, by simp, A.init, by simpa using hx, hacc⟩, fun m t' hm ↦ ?_⟩
      by_contra hlt
      exact hno _ t' (key m t' hm (by omega))
    rw [con_of_longestMatch hl, List.drop_left, con_of_tok_nil htok]
  · have hl' : A.LongestMatch (x ++ t) (x.length + n) tt := by
      refine ⟨(match_append_of_loop hx hl.1.pos).2 hl.1, fun m t' hm ↦ ?_⟩
      by_contra hlt
      have := hl.2 _ t' (key m t' hm (by omega))
      omega
    rw [con_of_longestMatch hl', con_of_longestMatch hl, List.drop_length_add_append]
    omega

/-- Such a word in front changes nothing about complete tokenization. -/
theorem complete_append_of_loop {x : List α} {t₀ : τ} (hx : A.run A.init x = some A.init)
    (hacc : A.accept A.init = some t₀) (hne : x ≠ []) (t : List α) :
    A.Complete (x ++ t) ↔ A.Complete t := by
  rw [Complete, Complete, con_append_of_loop hx hacc hne, List.length_append]
  omega

/-- A word is completely tokenizable when a token starts at each of its offsets. -/
theorem complete_of_forall_match {w : List α} (h : ∀ i < w.length, ∃ n t, A.Match (w.drop i) n t) :
    A.Complete w := by
  induction w using tok_induction (A := A) with
  | halt w hno htok =>
    rcases Nat.eq_zero_or_pos w.length with h0 | h0
    · rw [Complete, con_of_tok_nil htok, h0]
    · obtain ⟨n, t, hm⟩ := h 0 h0
      exact absurd (by simpa using hm) (hno n t)
  | emit w n t hl _ ih =>
    have := hl.1.le_length
    have hc : A.Complete (w.drop n) := ih fun i hi ↦ by
      rw [List.length_drop] at hi
      obtain ⟨n', t', hm⟩ := h (n + i) (by omega)
      exact ⟨n', t', by rwa [List.drop_drop]⟩
    rw [Complete, con_of_longestMatch hl, hc, List.length_drop]
    omega

/-- A word on which the scan emits nothing is completely tokenizable only if it is empty. -/
theorem not_complete_of_no_match {w : List α} (hw : w ≠ []) (h : ∀ n t, ¬ A.Match w n t) :
    ¬ A.Complete w := by
  intro hc
  rw [Complete, con_of_tok_nil (tok_of_no_match h)] at hc
  exact hw (List.eq_nil_of_length_eq_zero hc.symm)

end Automaton

/-! ### The token automata -/

namespace Exponential

open Automaton

/-- The three symbols: the letters `a` and `b`, and `!`. -/
inductive Sym3
  | a | b | bang
  deriving DecidableEq

open Sym3

/-- The three symbols form a finite type. -/
instance : Fintype Sym3 := ⟨{a, b, bang}, fun x ↦ by cases x <;> simp⟩

/-- There are three symbols. -/
theorem card_sym3 : Fintype.card Sym3 = 3 := rfl

/-- The `k + 2` states: the initial state, the chain `s₁, …, s_k` (indexed from `0` here) and `h`.
-/
inductive State (k : ℕ)
  | q0
  | s (j : Fin k)
  | h
  deriving DecidableEq

/-- The states are two more than the chain. -/
def stateEquiv (k : ℕ) : State k ≃ Option (Option (Fin k)) where
  toFun
    | .s j => some (some j)
    | .q0 => some none
    | .h => none
  invFun
    | some (some j) => .s j
    | some none => .q0
    | none => .h
  left_inv q := by cases q <;> rfl
  right_inv o := by rcases o with _ | _ | _ <;> rfl

/-- The states of the token automaton form a finite type. -/
instance (k : ℕ) : Fintype (State k) := Fintype.ofEquiv _ (stateEquiv k).symm

/-- The token automaton has `k + 2` states. -/
theorem card_state (k : ℕ) : Fintype.card (State k) = k + 2 := by
  rw [Fintype.card_congr (stateEquiv k)]
  simp

/-- The token automaton of Proposition 5. From `q₀` the letter `b` leads back, `a` leads to `s₁` and
`!` to `h`; either letter leads along the chain, `b` leads from `s_k` to `h`, which loops on the
letters and returns to `q₀` on `!`. The accepting states are `q₀` and `s₁`. -/
def chain (k : ℕ) : Automaton Sym3 (State k) Unit where
  init := .q0
  step
    | .q0, a => if h : 0 < k then some (.s ⟨0, h⟩) else none
    | .q0, b => some .q0
    | .q0, bang => some .h
    | .s j, a => if h : j.val + 1 < k then some (.s ⟨j.val + 1, h⟩) else none
    | .s j, b => if h : j.val + 1 < k then some (.s ⟨j.val + 1, h⟩) else some .h
    | .s _, bang => none
    | .h, a => some .h
    | .h, b => some .h
    | .h, bang => some .q0
  accept
    | .q0 => some ()
    | .s j => if j.val = 0 then some () else none
    | .h => none

/-- The letter a truth value stands for: `a` for true and `b` for false. -/
def letter : Bool → Sym3
  | true => a
  | false => b

/-- The word of letters a list of truth values stands for. -/
local notation "letters" => List.map letter

variable {k : ℕ}

/-- The truth value true stands for the letter `a`. -/
@[simp] theorem letter_true : letter true = a := rfl

/-- The truth value false stands for the letter `b`. -/
@[simp] theorem letter_false : letter false = b := rfl

/-- The initial state of the token automaton is `q₀`. -/
@[simp] theorem chain_init : (chain k).init = .q0 := rfl

/-- From `q₀` the letter `a` leads to `s₁`. -/
@[simp] theorem step_q0_a (hk : 0 < k) : (chain k).step .q0 a = some (.s ⟨0, hk⟩) := by
  simp [chain, hk]

/-- From `q₀` the letter `b` leads back to `q₀`. -/
@[simp] theorem step_q0_b : (chain k).step .q0 b = some .q0 := rfl

/-- From `q₀` the symbol `!` leads to `h`. -/
@[simp] theorem step_q0_bang : (chain k).step .q0 bang = some .h := rfl

/-- Either letter leads from `h` back to `h`. -/
@[simp] theorem step_h_letter (c : Bool) : (chain k).step .h (letter c) = some .h := by
  cases c <;> rfl

/-- From `h` the symbol `!` leads to `q₀`. -/
@[simp] theorem step_h_bang : (chain k).step .h bang = some .q0 := rfl

/-- No state of the chain has a transition on `!`. -/
@[simp] theorem step_s_bang (j : Fin k) : (chain k).step (.s j) bang = none := rfl

/-- Either letter leads from the chain state with index `j` to the one with index `j + 1`, when that
one exists. -/
theorem step_s_letter {j : ℕ} (hj : j + 1 < k) (c : Bool) :
    (chain k).step (.s ⟨j, by omega⟩) (letter c) = some (.s ⟨j + 1, hj⟩) := by
  cases c <;> simp [chain, hj]

/-- From `s_k`, the last state of the chain, the letter `a` has no transition. -/
theorem step_s_last_a {j : ℕ} (hj : j + 1 = k) : (chain k).step (.s ⟨j, by omega⟩) a = none := by
  simp [chain, hj]

/-- From `s_k`, the last state of the chain, the letter `b` leads to `h`. -/
theorem step_s_last_b {j : ℕ} (hj : j + 1 = k) : (chain k).step (.s ⟨j, by omega⟩) b = some .h := by
  simp [chain, hj]

/-- The state `q₀` is accepting. -/
@[simp] theorem accept_q0 : (chain k).accept .q0 = some () := rfl

/-- The state `h` is not accepting. -/
@[simp] theorem accept_h : (chain k).accept .h = none := rfl

/-- No state of the chain after `s₁` is accepting. -/
theorem accept_s_succ {j : ℕ} (hj : j + 1 < k) : (chain k).accept (.s ⟨j + 1, hj⟩) = none := by
  simp [chain]

/-- The state `s₁` is accepting. -/
theorem accept_s_zero (hk : 0 < k) : (chain k).accept (.s ⟨0, hk⟩) = some () := by simp [chain]

/-! ### Runs -/

/-- Every word of letters leads from `h` back to `h`. -/
theorem run_h_letters (y : List Bool) : (chain k).run .h (letters y) = some .h := by
  induction y with
  | nil => rfl
  | cons c y ih => simpa [run_cons] using ih

/-- Letters lead along the chain. -/
theorem run_s_letters (y : List Bool) {j m : ℕ} (hm : m < k) (hjm : j + y.length = m) :
    (chain k).run (.s ⟨j, by omega⟩) (letters y) = some (.s ⟨m, hm⟩) := by
  induction y generalizing j with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at hjm
    subst hjm
    rfl
  | cons c y ih =>
    simp only [List.length_cons] at hjm
    rw [List.map_cons, run_cons, step_s_letter (by omega)]
    exact ih (by omega)

/-- Every word `b^n` leads from `q₀` back to `q₀`. -/
theorem run_q0_bs (n : ℕ) : (chain k).run .q0 (letters (List.replicate n false)) = some .q0 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ, run_cons] using ih

/-- An `a`, then `k - 1` letters, then `b` lead from `q₀` to `h`. -/
theorem run_q0_overflow {y : List Bool} (hy : y.length + 1 = k) :
    (chain k).run .q0 (letters (true :: y ++ [false])) = some .h := by
  have h0 : 0 < k := by omega
  have h1 : (chain k).run (.s ⟨0, h0⟩) (letters y) = some (.s ⟨y.length, by omega⟩) :=
    run_s_letters y (by omega) (by omega)
  simp [run_cons, run_append, h0, h1, step_s_last_b hy]

/-! ### The scanner facts -/

/-- From `h` no match starts on a word of letters. -/
theorem no_match_h_letters (y : List Bool) (n : ℕ) (t : Unit) :
    ¬ (chain k).MatchFrom .h (letters y) n t := by
  induction y generalizing n with
  | nil => exact matchFrom_nil
  | cons c y ih =>
    intro hm
    obtain ⟨q', hq', h | ⟨m, _, h⟩⟩ := matchFrom_cons.1 hm
    · rw [step_h_letter] at hq'
      cases hq'
      simp at h
    · rw [step_h_letter] at hq'
      cases hq'
      exact ih m h

/-- No word `!y` with `y` a word of letters is completely tokenizable. -/
theorem not_complete_bang_letters (y : List Bool) : ¬ (chain k).Complete (bang :: letters y) := by
  refine not_complete_of_no_match (by simp) fun n t hm ↦ ?_
  obtain ⟨q', hq', h | ⟨m, _, h⟩⟩ := matchFrom_cons.1 hm
  · rw [chain_init, step_q0_bang] at hq'
    cases hq'
    simp at h
  · rw [chain_init, step_q0_bang] at hq'
    cases hq'
    exact no_match_h_letters y m t h

/-- From the chain no accepting state is reached on letters followed by a symbol the chain cannot
read. -/
theorem no_match_chain (y : List Bool) {j m : ℕ} (hm : m < k) (hjm : j + y.length = m) {c : Sym3}
    (hc : (chain k).step (.s ⟨m, hm⟩) c = none) (t : List Sym3) (n : ℕ) (u : Unit) :
    ¬ (chain k).MatchFrom (.s ⟨j, by omega⟩) (letters y ++ c :: t) n u := by
  induction y generalizing j n with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at hjm
    subst hjm
    intro h
    obtain ⟨q', hq', _⟩ := matchFrom_cons.1 h
    rw [hc] at hq'
    cases hq'
  | cons l y ih =>
    simp only [List.length_cons] at hjm
    intro h
    rw [List.map_cons, List.cons_append] at h
    obtain ⟨q', hq', h' | ⟨n', _, h'⟩⟩ := matchFrom_cons.1 h
    · rw [step_s_letter (by omega)] at hq'
      cases hq'
      rw [accept_s_succ] at h'
      cases h'.2
    · rw [step_s_letter (by omega)] at hq'
      cases hq'
      exact ih (by omega) n' h'

/-- The second fact: a leading `a` is a token of its own when the chain cannot read what follows it.
-/
theorem complete_a_chain (y : List Bool) {m : ℕ} (hm : m < k) (hym : y.length = m) {c : Sym3}
    (hc : (chain k).step (.s ⟨m, hm⟩) c = none) (t : List Sym3) :
    (chain k).Complete (a :: (letters y ++ c :: t)) ↔ (chain k).Complete (letters y ++ c :: t) := by
  have h0 : 0 < k := by omega
  have hl : (chain k).LongestMatch (a :: (letters y ++ c :: t)) 1 () := by
    refine ⟨matchFrom_cons.2 ⟨_, step_q0_a h0, Or.inl ⟨rfl, accept_s_zero h0⟩⟩, fun n u hn ↦ ?_⟩
    obtain ⟨q', hq', h' | ⟨n', _, h'⟩⟩ := matchFrom_cons.1 hn
    · exact Nat.le_of_eq h'.1
    · rw [chain_init, step_q0_a h0] at hq'
      cases hq'
      exact absurd h' (no_match_chain y hm (by omega) hc t n' u)
  rw [Complete, Complete, con_of_longestMatch hl, List.drop_one, List.tail_cons, List.length_cons]
  omega

/-- A leading `b` is interchangeable with the empty word, by the first fact. -/
theorem complete_b (t : List Sym3) : (chain k).Complete (b :: t) ↔ (chain k).Complete t :=
  complete_append_of_loop (A := chain k) (x := [b]) rfl rfl (by simp) t

/-- Every word of letters is completely tokenizable. -/
theorem complete_letters (hk : 0 < k) (y : List Bool) : (chain k).Complete (letters y) := by
  refine complete_of_forall_match fun i hi ↦ ?_
  rw [← List.map_drop]
  rw [List.length_map] at hi
  obtain ⟨c, z, hz⟩ : ∃ c z, y.drop i = c :: z := List.exists_cons_of_ne_nil (by simp; omega)
  rw [hz, List.map_cons]
  refine ⟨1, (), matchFrom_cons.2 ?_⟩
  cases c
  · exact ⟨_, step_q0_b, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨_, step_q0_a hk, Or.inl ⟨rfl, accept_s_zero hk⟩⟩

/-- Every word is a word of letters, or a word of letters followed by `!` and a rest. -/
theorem letters_or_bang (t : List Sym3) :
    (∃ y, t = letters y) ∨ ∃ y t', t = letters y ++ bang :: t' := by
  induction t with
  | nil => exact Or.inl ⟨[], rfl⟩
  | cons c t ih =>
    cases c with
    | bang => exact Or.inr ⟨[], t, rfl⟩
    | a =>
      rcases ih with ⟨y, rfl⟩ | ⟨y, t', rfl⟩
      · exact Or.inl ⟨true :: y, rfl⟩
      · exact Or.inr ⟨true :: y, t', rfl⟩
    | b =>
      rcases ih with ⟨y, rfl⟩ | ⟨y, t', rfl⟩
      · exact Or.inl ⟨false :: y, rfl⟩
      · exact Or.inr ⟨false :: y, t', rfl⟩

/-- The third fact: words that lead from `q₀` to `h` and agree on complete tokenization before every
word of letters agree on it before every word. -/
theorem complete_congr_of_h {x x' : List Sym3} (hx : (chain k).run .q0 x = some .h)
    (hx' : (chain k).run .q0 x' = some .h)
    (hl : ∀ y, (chain k).Complete (x ++ letters y) ↔ (chain k).Complete (x' ++ letters y))
    (t : List Sym3) :
    (chain k).Complete (x ++ t) ↔ (chain k).Complete (x' ++ t) := by
  rcases letters_or_bang t with ⟨y, rfl⟩ | ⟨y, t', rfl⟩
  · exact hl y
  · have loop : ∀ {z : List Sym3}, (chain k).run .q0 z = some .h →
        ((chain k).Complete (z ++ (letters y ++ bang :: t')) ↔ (chain k).Complete t') := by
      intro z hz
      have hrun : (chain k).run (chain k).init
        (z ++ letters y ++ [bang]) = some (chain k).init := by
        simp [run_append, run_cons, hz, run_h_letters]
      have := complete_append_of_loop (A := chain k) hrun rfl (by simp) t'
      simpa using this
    rw [loop hx, loop hx']

/-- Letters before a `!` are removed one at a time: at most `k` of them change nothing. -/
theorem complete_letters_bang (y : List Bool) (hy : y.length ≤ k) (t : List Sym3) :
    (chain k).Complete (letters y ++ bang :: t) ↔ (chain k).Complete (bang :: t) := by
  induction y with
  | nil => rfl
  | cons c y ih =>
    simp only [List.length_cons] at hy
    cases c
    · rw [List.map_cons, List.cons_append, letter_false, complete_b]
      exact ih (by omega)
    · rw [List.map_cons, List.cons_append, letter_true,
        complete_a_chain y (m := y.length) (by omega) rfl (step_s_bang _)]
      exact ih (by omega)

/-! ### The deterministic automaton -/

/-- The states of the deterministic automaton `M`: the `2 ^ k` histories, `held` and `pending`. -/
inductive Scan (k : ℕ)
  | hist (x : List.Vector Bool k)
  | held
  | pending

/-- The states of `M` are two more than the histories. -/
def scanEquiv (k : ℕ) : Scan k ≃ Option (Option (List.Vector Bool k)) where
  toFun
    | .hist x => some (some x)
    | .held => some none
    | .pending => none
  invFun
    | some (some x) => .hist x
    | some none => .held
    | none => .pending
  left_inv q := by cases q <;> rfl
  right_inv o := by rcases o with _ | _ | _ <;> rfl

/-- The states of `M` form a finite type. -/
@[no_expose] noncomputable instance (k : ℕ) : Fintype (Scan k) :=
  Fintype.ofEquiv _ (scanEquiv k).symm

/-- `M` has `2 ^ k + 2` states. -/
theorem card_scan (k : ℕ) : Fintype.card (Scan k) = 2 ^ k + 2 := by
  rw [Fintype.card_congr (scanEquiv k)]
  simp

/-- The history after a further letter: the oldest letter leaves. -/
def shift (x : List.Vector Bool k) (c : Bool) : List.Vector Bool k := ⟨(x.1 ++ [c]).tail, by simp⟩

/-- The transitions of `M`. A history moves to `held` when its oldest letter is `a` and `b` is read,
and shifts otherwise; `!` leads every history to `pending` and the two further states to the history
`b^k`. -/
def scanStep : Scan k → Sym3 → Scan k
  | .hist x, a => .hist (shift x true)
  | .hist x, b => if x.1.head? = some true then .held else .hist (shift x false)
  | .hist _, bang => .pending
  | .held, a => .held
  | .held, b => .held
  | .held, bang => .hist (List.Vector.replicate k false)
  | .pending, a => .pending
  | .pending, b => .pending
  | .pending, bang => .hist (List.Vector.replicate k false)

/-- The automaton `M` for the complete scans: every state but `pending` is final. -/
def completeDFA (k : ℕ) : DFA Sym3 (Scan k) where
  step := scanStep
  start := .hist (List.Vector.replicate k false)
  accept := {q | q ≠ .pending}

/-- The automaton `M` for the failed scans: `pending` is the only final state. -/
def failedDFA (k : ℕ) : DFA Sym3 (Scan k) where
  step := scanStep
  start := .hist (List.Vector.replicate k false)
  accept := {.pending}

/-- The representative of a state: a history for itself, `a^k b` for `held` and `!` for `pending`.
-/
def rep : Scan k → List Sym3
  | .hist x => letters x.1
  | .held => letters (List.replicate k true ++ [false])
  | .pending => [bang]

/-- The word `a^k b`, the representative of `held`, leads from `q₀` to `h`. -/
theorem run_q0_rep_held (hk : 0 < k) :
    (chain k).run .q0 (letters (List.replicate k true ++ [false])) = some .h := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  rw [List.replicate_succ, List.cons_append]
  exact run_q0_overflow (by simp)

/-- Appending a symbol to the representative of a state gives a word interchangeable with the
representative of the successor. -/
theorem complete_rep_step (hk : 0 < k) (q : Scan k) (c : Sym3) (t : List Sym3) :
    (chain k).Complete (rep q ++ c :: t) ↔ (chain k).Complete (rep (scanStep q c) ++ t) := by
  have hb : ∀ t,
    (chain k).Complete (letters (List.replicate k false) ++ t) ↔ (chain k).Complete t := by
    intro t
    refine complete_append_of_loop (A := chain k) (run_q0_bs k) rfl ?_ t
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    simp [List.replicate_succ]
  cases q with
  | hist x =>
    obtain ⟨l, hl⟩ := x
    cases l with
    | nil => simp at hl; omega
    | cons x₀ y =>
      simp only [List.length_cons] at hl
      cases c with
      | bang => exact complete_letters_bang _ (by simp; omega) t
      | a =>
        have hgoal : rep
          (scanStep (.hist ⟨x₀ :: y, by simpa using hl⟩) a) ++ t = letters y ++ a :: t := by
          simp [rep, scanStep, shift]
        rw [hgoal]
        cases x₀
        · exact complete_b _
        · exact complete_a_chain y (m := y.length) (by omega) rfl (step_s_last_a hl) t
      | b =>
        cases x₀
        · have hgoal : rep
            (scanStep (.hist ⟨false :: y, by simpa using hl⟩) b) ++ t = letters y ++ b :: t := by
            simp [rep, scanStep, shift]
          rw [hgoal]
          exact complete_b _
        · have hgoal : rep (scanStep (.hist ⟨true :: y, by simpa using hl⟩) b) ++ t =
              letters (List.replicate k true ++ [false]) ++ t := by
            simp [rep, scanStep]
          have hlhs : rep (.hist ⟨true :: y, by simpa using hl⟩) ++ b :: t =
              letters (true :: y ++ [false]) ++ t := by
            simp [rep]
          rw [hgoal, hlhs]
          refine complete_congr_of_h (run_q0_overflow hl) (run_q0_rep_held hk) (fun z ↦ ?_) t
          rw [← List.map_append, ← List.map_append]
          exact iff_of_true (complete_letters hk _) (complete_letters hk _)
  | held =>
    cases c with
    | bang =>
      have hrun : (chain k).run (chain k).init
          (letters (List.replicate k true ++ [false]) ++ [bang]) =
          some (chain k).init := by
        simp only [chain_init]
        rw [run_append, run_q0_rep_held hk]
        rfl
      have := complete_append_of_loop (A := chain k) hrun rfl (by simp) t
      rw [show rep (scanStep (.held : Scan k) bang) = letters (List.replicate k false) from rfl, hb]
      simpa [rep] using this
    | a =>
      have hrun : (chain k).run .q0
        (letters (List.replicate k true ++ [false]) ++ [a]) = some .h := by
        rw [run_append, run_q0_rep_held hk]
        rfl
      have := complete_congr_of_h hrun (run_q0_rep_held hk) (fun z ↦ ?_) t
      · simpa [rep, scanStep] using this
      · rw [show letters (List.replicate k true ++ [false]) ++ [a] ++ letters z =
          letters (List.replicate k true ++ [false] ++ true :: z) by simp, ← List.map_append]
        exact iff_of_true (complete_letters hk _) (complete_letters hk _)
    | b =>
      have hrun : (chain k).run .q0
        (letters (List.replicate k true ++ [false]) ++ [b]) = some .h := by
        rw [run_append, run_q0_rep_held hk]
        rfl
      have := complete_congr_of_h hrun (run_q0_rep_held hk) (fun z ↦ ?_) t
      · simpa [rep, scanStep] using this
      · rw [show letters (List.replicate k true ++ [false]) ++ [b] ++ letters z =
          letters (List.replicate k true ++ [false] ++ false :: z) by simp, ← List.map_append]
        exact iff_of_true (complete_letters hk _) (complete_letters hk _)
  | pending =>
    cases c with
    | bang =>
      have := complete_append_of_loop (A := chain k) (x := [bang, bang]) rfl rfl (by simp) t
      rw [show rep (scanStep (.pending : Scan k) bang) =
        letters (List.replicate k false) from rfl, hb]
      simpa [rep] using this
    | a =>
      refine complete_congr_of_h (x := [bang, a]) (x' := [bang]) rfl rfl (fun z ↦ ?_) t
      exact iff_of_false (not_complete_bang_letters (true :: z)) (not_complete_bang_letters z)
    | b =>
      refine complete_congr_of_h (x := [bang, b]) (x' := [bang]) rfl rfl (fun z ↦ ?_) t
      exact iff_of_false (not_complete_bang_letters (false :: z)) (not_complete_bang_letters z)

/-- Every word is interchangeable with the representative of the state that `M` reaches on it. -/
theorem complete_append_rep (hk : 0 < k) (w t : List Sym3) :
    (chain k).Complete (w ++ t) ↔ (chain k).Complete (rep ((completeDFA k).eval w) ++ t) := by
  induction w using List.reverseRecOn generalizing t with
  | nil =>
    refine (complete_append_of_loop (A := chain k) (run_q0_bs k) rfl ?_ t).symm
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    simp [List.replicate_succ]
  | append_singleton w c ih =>
    rw [DFA.eval_append_singleton, List.append_assoc, List.singleton_append, ih]
    exact complete_rep_step hk _ c t

/-- A word is completely tokenizable exactly when `M` does not reach `pending` on it. -/
theorem complete_iff_eval (hk : 0 < k) (w : List Sym3) :
    (chain k).Complete w ↔ (completeDFA k).eval w ≠ .pending := by
  have h := complete_append_rep hk w []
  rw [List.append_nil, List.append_nil] at h
  rw [h]
  cases (completeDFA k).eval w with
  | hist x => exact iff_of_true (complete_letters hk _) (by simp)
  | held => exact iff_of_true (complete_letters hk _) (by simp)
  | pending => exact iff_of_false (not_complete_bang_letters []) (by simp)

/-- `M` accepts exactly the completely tokenizable words. -/
theorem completeDFA_accepts (hk : 0 < k) :
    (completeDFA k).accepts = {w | (chain k).Complete w} := by
  ext w
  exact (complete_iff_eval hk w).symm

/-- With `pending` as its only final state, `M` accepts exactly the words that are not completely
tokenizable. -/
theorem failedDFA_accepts (hk : 0 < k) : (failedDFA k).accepts = {w | ¬ (chain k).Complete w} := by
  ext w
  exact (not_congr (complete_iff_eval hk w)).trans not_not |>.symm

/-! ### The runs of `M` on two words of `k` letters -/

/-- The pair `(u, v)` is blocked: some index holds `a` in `u` and `b` in `v`. -/
def blocked : List Bool → List Bool → Bool
  | x :: u, c :: v => (x && !c) || blocked u v
  | _, _ => false

/-- No pair `(u, [])` is blocked. -/
theorem blocked_nil_right (u : List Bool) : blocked u [] = false := by cases u <;> rfl

/-- No pair `(u, u)` is blocked. -/
theorem blocked_self (u : List Bool) : blocked u u = false := by
  induction u with
  | nil => rfl
  | cons x u ih => simp [blocked, ih]

/-- Of two distinct words of the same length, one blocks the other. -/
theorem blocked_of_ne :
    ∀ u v : List Bool, u.length = v.length → u ≠ v → blocked u v = true ∨ blocked v u = true
  | [], [], _, h => absurd rfl h
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | x :: u, c :: v, h, hne => by
    by_cases hxc : x = c
    · subst hxc
      have := blocked_of_ne u v (by simpa using h) (by simpa using hne)
      simpa [blocked] using this
    · cases x <;> cases c <;> simp_all [blocked]

/-- When `v` is no longer than `u`, extending `u` on the right does not change whether `(u, v)` is
blocked. -/
theorem blocked_append_left :
    ∀ u w v : List Bool, v.length ≤ u.length → blocked (u ++ w) v = blocked u v
  | u, w, [], _ => by rw [blocked_nil_right, blocked_nil_right]
  | [], _, _ :: _, h => by simp at h
  | x :: u, w, c :: v, h => by
    simp [blocked, blocked_append_left u w v (by simpa using h)]

/-- No pair `(b^n, v)` is blocked. -/
theorem blocked_replicate_false (n : ℕ) (v : List Bool) :
    blocked (List.replicate n false) v = false := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => cases v <;> simp [blocked, List.replicate_succ, ih]

/-- On every word of letters `M` stays in `held`. -/
theorem evalFrom_held_letters (y : List Bool) :
    (completeDFA k).evalFrom .held (letters y) = .held := by
  induction y with
  | nil => rfl
  | cons c y ih =>
    rw [List.map_cons, DFA.evalFrom_cons]
    cases c <;> exact ih

/-- On every word of letters `M` stays in `pending`. -/
theorem evalFrom_pending_letters (y : List Bool) :
    (completeDFA k).evalFrom .pending (letters y) = .pending := by
  induction y with
  | nil => rfl
  | cons c y ih =>
    rw [List.map_cons, DFA.evalFrom_cons]
    cases c <;> exact ih

/-- Shifting the history `x` by the letters of `v` in turn gives `x ++ v` with its first `|v|`
letters dropped. -/
theorem foldl_shift_val (v : List Bool) (x : List.Vector Bool k) :
    (v.foldl shift x).1 = (x.1 ++ v).drop v.length := by
  induction v generalizing x with
  | nil => simp
  | cons c v ih =>
    rw [List.foldl_cons, ih]
    obtain ⟨l, hl⟩ := x
    cases l <;> simp [shift]

/-- While `M` reads at most `k` letters from a history it moves to `held` at the first blocked index
and shifts otherwise. -/
theorem evalFrom_hist_letters (v : List Bool) (x : List.Vector Bool k) (hv : v.length ≤ k) :
    (completeDFA k).evalFrom (.hist x) (letters v) =
      if blocked x.1 v then .held else .hist (v.foldl shift x) := by
  induction v generalizing x with
  | nil => simp [blocked_nil_right]
  | cons c v ih =>
    simp only [List.length_cons] at hv
    obtain ⟨l, hl⟩ := x
    cases l with
    | nil => simp at hl; omega
    | cons x₀ l =>
      simp only [List.length_cons] at hl
      rw [List.map_cons, DFA.evalFrom_cons]
      by_cases hb : (x₀ && !c) = true
      · have hstep : (completeDFA k).step
          (.hist ⟨x₀ :: l, by simpa using hl⟩) (letter c) = .held := by
          cases c <;> cases x₀ <;> simp_all [completeDFA, scanStep]
        rw [hstep, evalFrom_held_letters]
        simp [blocked, hb]
      · have hstep : (completeDFA k).step (.hist ⟨x₀ :: l, by simpa using hl⟩) (letter c) =
            .hist (shift ⟨x₀ :: l, by simpa using hl⟩ c) := by
          cases c <;> cases x₀ <;> simp_all [completeDFA, scanStep]
        rw [hstep, ih _ (by omega)]
        have hsh :
          (shift (⟨x₀ :: l,
          by simpa using hl⟩ : List.Vector Bool k) c).1 = l ++ [c] := by simp [shift]
        rw [hsh, blocked_append_left l [c] v (by omega)]
        simp [blocked, hb]
        rfl

/-- From the history `u` on a word `v` of `k` letters, `M` reaches `held` if `(u, v)` is blocked and
the history `v` otherwise. -/
theorem evalFrom_hist_hist (u v : List.Vector Bool k) :
    (completeDFA k).evalFrom (.hist u) (letters v.1) =
      if blocked u.1 v.1 then .held else .hist v := by
  rw [evalFrom_hist_letters v.1 u (by simp)]
  have : v.1.foldl shift u = v := by
    apply Subtype.ext
    rw [foldl_shift_val]
    have h : v.1.length = u.1.length := by simp
    rw [h, List.drop_left]
  rw [this]

/-- On a word of `k` letters `M` moves from the initial history to that word. -/
theorem eval_letters (u : List.Vector Bool k) : (completeDFA k).eval (letters u.1) = .hist u := by
  have h := evalFrom_hist_hist (List.Vector.replicate k false) u
  rw [show (List.Vector.replicate k false).1 =
    List.replicate k false from rfl, blocked_replicate_false] at h
  exact h

/-- `M` reaches each state on its representative. -/
theorem eval_rep (hk : 0 < k) (q : Scan k) : (completeDFA k).eval (rep q) = q := by
  cases q with
  | hist x => exact eval_letters x
  | pending => rfl
  | held =>
    have h := eval_letters (List.Vector.replicate k true)
    rw [show (List.Vector.replicate k true).1 = List.replicate k true from rfl] at h
    rw [rep, List.map_append, List.map_cons, List.map_nil, DFA.eval_append_singleton, h]
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    simp [completeDFA, scanStep, List.Vector.replicate, List.replicate_succ]

/-- On `rep q ++ z`, `M` reaches the state it reaches from `q` on `z`. -/
theorem eval_rep_append (hk : 0 < k) (q : Scan k) (z : List Sym3) :
    (completeDFA k).eval (rep q ++ z) = (completeDFA k).evalFrom q z := by
  rw [DFA.eval, DFA.evalFrom_of_append, ← DFA.eval, eval_rep hk]

/-- `M` for the complete scans accepts `rep q ++ z` exactly when it does not reach `pending` from
`q` on `z`. -/
theorem rep_append_mem_complete (hk : 0 < k) (q : Scan k) (z : List Sym3) :
    rep q ++ z ∈ (completeDFA k).accepts ↔ (completeDFA k).evalFrom q z ≠ .pending := by
  rw [DFA.mem_accepts, eval_rep_append hk]
  rfl

/-- `M` for the failed scans accepts `rep q ++ z` exactly when `M` reaches `pending` from `q` on
`z`. -/
theorem rep_append_mem_failed (hk : 0 < k) (q : Scan k) (z : List Sym3) :
    rep q ++ z ∈ (failedDFA k).accepts ↔ (completeDFA k).evalFrom q z = .pending := by
  rw [DFA.mem_accepts,
    show (failedDFA k).eval (rep q ++ z) = (completeDFA k).eval (rep q ++ z) from rfl,
    eval_rep_append hk]
  rfl

/-- For words `u` and `v` of `k` letters, `M` reaches `pending` on `u v !!` exactly when `(u, v)` is
blocked. -/
theorem evalFrom_hist_bang_bang (u v : List.Vector Bool k) :
    (completeDFA k).evalFrom (.hist u) (letters v.1 ++ [bang, bang]) =
      if blocked u.1 v.1 then .pending else .hist (List.Vector.replicate k false) := by
  rw [DFA.evalFrom_of_append, evalFrom_hist_hist]
  split <;> rfl

/-- For words `u` and `v` of `k` letters, `M` reaches `pending` on `u v !` exactly when `(u, v)` is
not blocked. -/
theorem evalFrom_hist_bang (u v : List.Vector Bool k) :
    (completeDFA k).evalFrom (.hist u) (letters v.1 ++ [bang]) =
      if blocked u.1 v.1 then .hist (List.Vector.replicate k false) else .pending := by
  rw [DFA.evalFrom_of_append, evalFrom_hist_hist]
  split <;> rfl

/-- From `held`, `M` reaches on a word of letters followed by `z` the state it reaches on `z`. -/
theorem evalFrom_held_append (y : List Bool) (z : List Sym3) :
    (completeDFA k).evalFrom .held (letters y ++ z) = (completeDFA k).evalFrom .held z := by
  rw [DFA.evalFrom_of_append, evalFrom_held_letters]

/-- From `pending`, `M` reaches on a word of letters followed by `z` the state it reaches on `z`. -/
theorem evalFrom_pending_append (y : List Bool) (z : List Sym3) :
    (completeDFA k).evalFrom .pending (letters y ++ z) = (completeDFA k).evalFrom .pending z := by
  rw [DFA.evalFrom_of_append, evalFrom_pending_letters]

/-- Of two distinct histories, one blocks the other. -/
theorem blocked_of_hist_ne {u v : List.Vector Bool k} (h : (Scan.hist u) ≠ .hist v) :
    blocked u.1 v.1 = true ∨ blocked v.1 u.1 = true :=
  blocked_of_ne u.1 v.1 (by simp) fun he ↦ h (congrArg Scan.hist (Subtype.ext he))

/-! ### The lower bounds -/

/-- The second components of the pairs for the complete scans: `u !!` beside a word `u` of `k`
letters, `!` beside `!`, and the empty word beside `a^k b`. The first components are the
representatives. -/
def completeRight : Scan k → List Sym3
  | .hist u => letters u.1 ++ [bang, bang]
  | .held => []
  | .pending => [bang]

/-- The second components of the pairs for the failed scans: `u !` beside a word `u` of `k` letters,
the empty word beside `!`, and `!!` beside `a^k b`. -/
def failedRight : Scan k → List Sym3
  | .hist u => letters u.1 ++ [bang]
  | .held => [bang, bang]
  | .pending => []

/-- Every nondeterministic automaton accepting the completely tokenizable words has at least
`2 ^ k + 2` states. -/
theorem card_ge_of_accepts_complete (hk : 0 < k) {σ : Type v} [Fintype σ] (N : NFA Sym3 σ)
    (hN : N.accepts = {w | (chain k).Complete w}) : 2 ^ k + 2 ≤ Fintype.card σ := by
  rw [← card_scan k]
  refine card_le_of_fooling N
    (hN.trans (completeDFA_accepts hk).symm) rep completeRight (fun i ↦ ?_)
    fun i j hne ↦ ?_
  · rw [rep_append_mem_complete hk]
    cases i with
    | hist u => rw [completeRight, evalFrom_hist_bang_bang, blocked_self]; simp
    | held => simp [completeRight]
    | pending => exact fun h ↦ nomatch h
  · rw [rep_append_mem_complete hk, rep_append_mem_complete hk, not_not, not_not]
    cases i with
    | hist u =>
      cases j with
      | hist v =>
        simp only [completeRight, evalFrom_hist_bang_bang]
        rcases blocked_of_hist_ne hne with h | h
        · exact Or.inl (by simp [h])
        · exact Or.inr (by simp [h])
      | held => exact Or.inr (by rw [completeRight, evalFrom_held_append]; rfl)
      | pending => exact Or.inl rfl
    | held =>
      cases j with
      | hist v => exact Or.inl (by rw [completeRight, evalFrom_held_append]; rfl)
      | held => exact absurd rfl hne
      | pending => exact Or.inr rfl
    | pending =>
      cases j with
      | hist v => exact Or.inr rfl
      | held => exact Or.inl rfl
      | pending => exact absurd rfl hne

/-- Every nondeterministic automaton accepting the words that are not completely tokenizable has at
least `2 ^ k + 2` states. -/
theorem card_ge_of_accepts_failed (hk : 0 < k) {σ : Type v} [Fintype σ] (N : NFA Sym3 σ)
    (hN : N.accepts = {w | ¬ (chain k).Complete w}) : 2 ^ k + 2 ≤ Fintype.card σ := by
  rw [← card_scan k]
  refine card_le_of_fooling N (hN.trans (failedDFA_accepts hk).symm) rep failedRight (fun i ↦ ?_)
    fun i j hne ↦ ?_
  · rw [rep_append_mem_failed hk]
    cases i with
    | hist u => rw [failedRight, evalFrom_hist_bang, blocked_self]; simp
    | held => rfl
    | pending => rfl
  · rw [rep_append_mem_failed hk, rep_append_mem_failed hk]
    cases i with
    | hist u =>
      cases j with
      | hist v =>
        simp only [failedRight, evalFrom_hist_bang]
        rcases blocked_of_hist_ne hne with h | h
        · exact Or.inl (by simp [h])
        · exact Or.inr (by simp [h])
      | held => exact Or.inl fun h ↦ nomatch h
      | pending => exact Or.inl fun h ↦ nomatch h
    | held =>
      cases j with
      | hist v => exact Or.inr fun h ↦ nomatch h
      | held => exact absurd rfl hne
      | pending => exact Or.inl fun h ↦ nomatch h
    | pending =>
      cases j with
      | hist v => exact Or.inr fun h ↦ nomatch h
      | held => exact Or.inr fun h ↦ nomatch h
      | pending => exact absurd rfl hne

/-! ### Liveness -/

/-- All `k + 2` states are live. -/
theorem live_chain (q : State k) : (chain k).Live q := by
  have hq0 : (chain k).CoAcc .q0 := Accepting.coAcc ⟨(), rfl⟩
  have hh : (chain k).CoAcc .h := CoAcc.of_step step_h_bang hq0
  cases q with
  | q0 => exact ⟨reachable_init _, hq0⟩
  | h => exact ⟨⟨[bang], rfl⟩, hh⟩
  | s j =>
    obtain ⟨j, hj⟩ := j
    have h0 : 0 < k := by omega
    refine ⟨⟨a :: letters (List.replicate j true), ?_⟩, ?_⟩
    · rw [chain_init, run_cons, step_q0_a h0]
      exact run_s_letters _ hj (by simp)
    · have hrun : (chain k).run (.s ⟨j, hj⟩) (letters (List.replicate (k - 1 - j) true)) =
          some (.s ⟨k - 1, by omega⟩) := run_s_letters _ (by omega) (by simp; omega)
      exact CoAcc.of_run hrun (CoAcc.of_step (step_s_last_b (by omega)) hh)

/-! ### The instances `k = 1` and `k = 2` -/

/-- For `k = 1` the scan of `ab!!` emits `ab!` and halts at the last symbol. -/
example : (chain 1).tok [a, b, bang, bang] = [((), 3)] := by decide

/-- For `k = 1` the scan of `aa!!` emits `a`, `a` and `!!`. -/
example : (chain 1).tok [a, a, bang, bang] = [((), 1), ((), 1), ((), 2)] := by decide

/-- For `k = 2` the scan of `aab!!` emits `aab!` and halts at the last symbol. -/
example : (chain 2).tok [a, a, b, bang, bang] = [((), 4)] := by decide

/-- For `k = 2` the scan of `abab!!` emits `a`, `ba` and `b!!`. -/
example : (chain 2).tok [a, b, a, b, bang, bang] = [((), 1), ((), 2), ((), 3)] := by decide

example : ¬ (chain 1).Complete [a, b, bang, bang] := by decide

example : (chain 1).Complete [a, a, bang, bang] := by decide

example : ¬ (chain 2).Complete [a, a, b, bang, bang] := by decide

example :
    (chain 2).Complete [a, b, a, b, bang, bang] ∧ (chain 2).Complete [b, a, b, a, bang, bang] := by
  decide

/-- For `k = 2` the pair `(ab, bb)` is blocked and `(bb, ab)` is not: `abbb!!` is not completely
tokenizable and `bbab!!` is. -/
example :
    ¬ (chain 2).Complete [a, b, b, b, bang, bang] ∧
      (chain 2).Complete [b, b, a, b, bang, bang] := by
  decide

/-- The deterministic automaton for `k = 2` accepts `abab!!` and rejects `aab!!`. -/
example :
    [a, b, a, b, bang, bang] ∈ (completeDFA 2).accepts ∧
      [a, a, b, bang, bang] ∉ (completeDFA 2).accepts :=
  ⟨(complete_iff_eval (k := 2) (by decide) _).1 (by decide),
    fun h ↦ absurd ((complete_iff_eval (k := 2) (by decide) _).2 h) (by decide)⟩

/-! ### Proposition 5 -/

/-- Proposition 5 (Complete and failed scans need exponentially many states). For every `k ≥ 1` the
token automaton `chain k` over three symbols has `k + 2` states, all of them live; a deterministic
automaton with `2 ^ k + 2` states accepts its completely tokenizable words and every
nondeterministic automaton accepting them has at least `2 ^ k + 2` states; and the same holds for
the words it does not tokenize completely. -/
theorem proposition_5 (k : ℕ) (hk : 1 ≤ k) :
    Fintype.card Sym3 = 3 ∧ Fintype.card (State k) = k + 2 ∧ (∀ q, (chain k).Live q) ∧
      Fintype.card (Scan k) = 2 ^ k + 2 ∧
      (completeDFA k).accepts = {w | (chain k).Complete w} ∧
      (failedDFA k).accepts = {w | ¬ (chain k).Complete w} ∧
      (∀ (σ : Type v) [Fintype σ] (N : NFA Sym3 σ),
        N.accepts = {w | (chain k).Complete w} → 2 ^ k + 2 ≤ Fintype.card σ) ∧
      ∀ (σ : Type v) [Fintype σ] (N : NFA Sym3 σ),
        N.accepts = {w | ¬ (chain k).Complete w} → 2 ^ k + 2 ≤ Fintype.card σ :=
  ⟨card_sym3, card_state k, live_chain, card_scan k, completeDFA_accepts hk, failedDFA_accepts hk,
    fun _ _ N hN ↦ card_ge_of_accepts_complete hk N hN, fun _ _ N hN ↦
      card_ge_of_accepts_failed hk N hN⟩

/-- The count of Proposition 5 is attained by nondeterministic automata as well: the deterministic
automata, read as nondeterministic ones, accept the two languages with `2 ^ k + 2` states. -/
theorem proposition_5_attained (k : ℕ) (hk : 1 ≤ k) :
    (∃ N : NFA Sym3 (Scan k), N.accepts = {w | (chain k).Complete w}) ∧
      (∃ N : NFA Sym3 (Scan k), N.accepts = {w | ¬ (chain k).Complete w}) ∧
      Fintype.card (Scan k) = 2 ^ k + 2 :=
  ⟨⟨_, (DFA.toNFA_correct _).trans (completeDFA_accepts hk)⟩,
    ⟨_, (DFA.toNFA_correct _).trans (failedDFA_accepts hk)⟩, card_scan k⟩

end Exponential

end SplitPoints
