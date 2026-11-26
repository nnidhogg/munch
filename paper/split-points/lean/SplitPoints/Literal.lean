module

public import SplitPoints.ModuloExamples

/-!
# Theorem 7, literal vocabularies

Theorem 7, the scanner `B` of its proof: a scanner whose state is a buffer, the uncommitted suffix
of the input, and that emits the scanner's tokens with delay. It is defined for every token
automaton, a buffer being an input on which the run from the initial state is defined; for a listed
vocabulary these are the prefixes of the words. No cost bound is claimed.
-/

@[expose] public section

namespace SplitPoints

namespace Automaton

universe u v w

variable {α : Type u} {σ : Type v} {τ : Type w} (A : Automaton α σ τ)

/-- The run from the initial state is defined on `y`: for a listed vocabulary, `y` is a prefix of
some word. -/
def viable (y : List α) : Bool := (A.run A.init y).isSome

/-- The drain: while the remainder is not viable, emit and remove its longest accepted prefix, and
fail if it has none. Returns the tokens emitted and the remainder left, which becomes the buffer. -/
def drain : ℕ → List α → Option (List (τ × ℕ) × List α)
  | 0, y => if A.viable y then some ([], y) else none
  | f + 1, y =>
    if A.viable y then some ([], y)
    else
      match A.longest y with
      | none => none
      | some (t, n) => (drain f (y.drop n)).map fun p ↦ ((t, n) :: p.1, p.2)

/-- The flush at the end of the input: while the buffer is nonempty, emit and remove its longest
accepted prefix, and fail if it has none. -/
def flush : ℕ → List α → Option (List (τ × ℕ))
  | _, [] => some []
  | 0, _ :: _ => none
  | f + 1, a :: y =>
    match A.longest (a :: y) with
    | none => none
    | some (t, n) => (flush f ((a :: y).drop n)).map fun ts ↦ (t, n) :: ts

/-- The scanner `B` from the buffer `x` on the input `r`: a symbol that keeps the buffer viable is
appended and nothing is emitted; otherwise the buffer with the symbol is drained; at the end of the
input the buffer is flushed. The result is the token sequence emitted, or `none` on failure. -/
def runB : List α → List α → Option (List (τ × ℕ))
  | x, [] => A.flush x.length x
  | x, a :: r =>
    if A.viable (x ++ [a]) then runB (x ++ [a]) r
    else (A.drain (x.length + 1) (x ++ [a])).bind fun p ↦ (runB p.2 r).map fun ts ↦ p.1 ++ ts

/-- The scanner `B` on an input, from the empty buffer. -/
def scanB (w : List α) : Option (List (τ × ℕ)) := A.runB [] w

/-- What a correct scanner returns: the tokens of `w` when `w` is completely tokenizable, and
failure otherwise. -/
def result (w : List α) : Option (List (τ × ℕ)) := if A.Complete w then some (A.tok w) else none

variable {A}

/-- A correct scanner returns the empty token sequence on the empty input. -/
theorem result_nil : A.result [] = some [] := by simp [result, Complete, con]

/-- A correct scanner fails on a nonempty input with no match at its start. -/
theorem result_of_no_match {w : List α} (hw : w ≠ []) (h : ∀ n t, ¬ A.Match w n t) :
    A.result w = none := by
  have hlen := List.length_pos_iff.2 hw
  have : ¬ A.Complete w := by
    rw [Complete, con, tok_of_no_match h, lens_nil]
    omega
  simp [result, this]

/-- When the longest match at the start of `w` has length `n` and kind `t`, a correct scanner
returns on `w` the token `(t, n)` followed by what it returns on `w` with its first `n` symbols
dropped, and fails when it fails there. -/
theorem result_of_longestMatch {w : List α} {n : ℕ} {t : τ} (h : A.LongestMatch w n t) :
    A.result w = (A.result (w.drop n)).map fun ts ↦ (t, n) :: ts := by
  have hle := h.1.le_length
  have hiff : A.Complete w ↔ A.Complete (w.drop n) := by
    rw [Complete, Complete, con_of_longestMatch h, List.length_drop]
    omega
  by_cases hc : A.Complete (w.drop n)
  · simp [result, hc, hiff.2 hc, tok_of_longestMatch h]
  · simp [result, hc, mt hiff.1 hc]

/-- An input on which the run is undefined has, with any continuation, exactly its own accepting
positions. -/
theorem match_append_of_not_viable {y : List α} (hy : A.viable y = false) (r : List α) {n : ℕ}
    {t : τ} :
    A.Match (y ++ r) n t ↔ A.Match y n t := by
  constructor
  · rintro ⟨hn, hle, qa, hrun, hacc⟩
    by_cases hny : n ≤ y.length
    · exact ⟨hn, hny, qa, by rwa [List.take_append_of_le_length hny] at hrun, hacc⟩
    · exfalso
      rw [List.take_append, List.take_of_length_le (by omega)] at hrun
      obtain ⟨q, hq, _⟩ := A.run_append_eq_some.1 hrun
      simp [viable, hq] at hy
  · exact fun h ↦ h.of_prefix (List.prefix_append y r)

/-- When the run from the initial state is undefined on `y`, the longest match at the start of `y`
is also the longest match at the start of `y ++ r`. -/
theorem longestMatch_append_of_not_viable {y : List α} (hy : A.viable y = false) (r : List α)
    {n : ℕ} {t : τ} (h : A.LongestMatch y n t) :
    A.LongestMatch (y ++ r) n t :=
  ⟨(match_append_of_not_viable hy r).2 h.1,
    fun m t' hm ↦ h.2 m t' ((match_append_of_not_viable hy r).1 hm)⟩

/-- The run from the initial state is defined on the empty word. -/
theorem viable_nil : A.viable [] = true := rfl

/-- The flush returns the tokens of the buffer when the buffer is completely tokenizable, and fails
otherwise. -/
theorem flush_eq (f : ℕ) (y : List α) (hf : y.length ≤ f) : A.flush f y = A.result y := by
  induction f generalizing y with
  | zero =>
    cases y with
    | nil => exact result_nil.symm
    | cons a y => simp at hf
  | succ f ih =>
    cases y with
    | nil => exact result_nil.symm
    | cons a y =>
      rw [flush]
      cases hl : A.longest (a :: y) with
      | none => exact (result_of_no_match (by simp) (longest_eq_none.1 hl)).symm
      | some p =>
        obtain ⟨t, n⟩ := p
        have hlm := longest_eq_some.1 hl
        have hpos := hlm.1.pos
        rw [result_of_longestMatch hlm]
        simp only
        rw [ih _ (by rw [List.length_drop]; simp only [List.length_cons] at hf ⊢; omega)]

/-- The drain commits the tokens a correct scanner returns on every completely tokenizable
continuation, and fails only when the scanner fails on every continuation. -/
theorem drain_spec (f : ℕ) (y : List α) (hf : y.length ≤ f) :
    match A.drain f y with
    | none => ∀ r, A.result (y ++ r) = none
    | some p =>
      A.viable p.2 = true ∧
      ∀ r, A.result (y ++ r) = (A.result (p.2 ++ r)).map fun ts ↦ p.1 ++ ts := by
  induction f generalizing y with
  | zero =>
    have hy : y = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hy
    simp [drain, viable_nil]
  | succ f ih =>
    rw [drain]
    by_cases hv : A.viable y = true
    · simp [hv]
    · have hv' : A.viable y = false := by simpa using hv
      have hne : y ≠ [] := by
        rintro rfl
        simp [viable_nil] at hv'
      simp only [hv', Bool.false_eq_true, ↓reduceIte]
      cases hl : A.longest y with
      | none =>
        intro r
        refine result_of_no_match (by simp [hne]) fun n t hm ↦ ?_
        exact longest_eq_none.1 hl n t ((match_append_of_not_viable hv' r).1 hm)
      | some p =>
        obtain ⟨t, n⟩ := p
        have hlm := longest_eq_some.1 hl
        have hpos := hlm.1.pos
        have hle := hlm.1.le_length
        have key : ∀ r, A.result (y ++ r) =
          (A.result (y.drop n ++ r)).map fun ts ↦ (t, n) :: ts := by
          intro r
          rw [result_of_longestMatch (longestMatch_append_of_not_viable hv' r hlm),
            List.drop_append_of_le_length hle]
        have := ih (y.drop n) (by rw [List.length_drop]; omega)
        simp only
        cases hd : A.drain f (y.drop n) with
        | none =>
          rw [hd] at this
          intro r
          rw [key, this r]
          rfl
        | some p' =>
          rw [hd] at this
          refine ⟨this.1, fun r ↦ ?_⟩
          rw [key, this.2 r, Option.map_map]
          rfl

/-- When the drain succeeds, on every continuation `r` the scanner emits the committed tokens and
continues as on the buffer followed by `r`, whether or not the scan of `y r` fails later. -/
theorem drain_tok {f : ℕ} {y : List α} {p : List (τ × ℕ) × List α} (hd : A.drain f y = some p)
    (r : List α) : A.tok (y ++ r) = p.1 ++ A.tok (p.2 ++ r) := by
  induction f generalizing y p with
  | zero =>
    rw [drain] at hd
    split at hd
    · cases hd
      rfl
    · cases hd
  | succ f ih =>
    rw [drain] at hd
    by_cases hv : A.viable y = true
    · simp only [hv, ↓reduceIte, Option.some.injEq] at hd
      subst hd
      rfl
    · have hv' : A.viable y = false := by simpa using hv
      simp only [hv', Bool.false_eq_true, ↓reduceIte] at hd
      cases hl : A.longest y with
      | none => simp [hl] at hd
      | some q =>
        obtain ⟨t, n⟩ := q
        rw [hl] at hd
        obtain ⟨p', hd', rfl⟩ := Option.map_eq_some_iff.1 hd
        have hlm := longest_eq_some.1 hl
        rw [tok_of_longestMatch (longestMatch_append_of_not_viable hv' r hlm),
          List.drop_append_of_le_length hlm.1.le_length, ih hd']
        rfl

/-- From a viable buffer `x`, the scanner `B` on `r` returns what the scanner returns on `x r`. -/
theorem runB_eq (x r : List α) (hx : A.viable x = true) : A.runB x r = A.result (x ++ r) := by
  induction r generalizing x with
  | nil =>
    rw [runB, List.append_nil]
    exact flush_eq _ _ (Nat.le_refl _)
  | cons a r ih =>
    rw [runB]
    by_cases hv : A.viable (x ++ [a]) = true
    · simp only [hv, ↓reduceIte]
      rw [ih _ hv, List.append_assoc]
      rfl
    · simp only [hv]
      have := drain_spec (A := A) (x.length + 1) (x ++ [a]) (by simp)
      cases hd : A.drain (x.length + 1) (x ++ [a]) with
      | none =>
        rw [hd] at this
        have h := this r
        rw [List.append_assoc] at h
        exact h.symm
      | some p =>
        rw [hd] at this
        have h := this.2 r
        rw [List.append_assoc] at h
        rw [Option.bind_some, ih _ this.1]
        exact h.symm

/-- The scanner `B` emits the scanner's tokens and ends outside failure exactly when the input is
completely tokenizable. -/
theorem scanB_eq (w : List α) : A.scanB w = if A.Complete w then some (A.tok w) else none :=
  runB_eq [] w viable_nil

end Automaton

/-! ### Listed vocabularies -/

section Trie

universe u w

variable {α : Type u} {τ : Type w} [DecidableEq α]

open Automaton

/-- The token automaton of a listed vocabulary: its states are words, a transition appends a symbol
while the result is a prefix of some listed word, and a state accepts with the kind of the first
entry that lists it, an earlier entry taking priority over a later equal word. -/
def trie (V : List (List α × τ)) : Automaton α (List α) τ where
  init := []
  step x a := if V.any (fun p ↦ (x ++ [a]).isPrefixOf p.1) then some (x ++ [a]) else none
  accept x := (V.find? fun p ↦ p.1 == x).map fun p ↦ p.2

variable {V : List (List α × τ)}

/-- Every run of the automaton of a listed vocabulary from the state `x` on `y` that is defined ends
in `x ++ y`. -/
theorem trie_run {x y q : List α} (h : (trie V).run x y = some q) : q = x ++ y := by
  induction y generalizing x with
  | nil => simpa using (Option.some.inj h).symm
  | cons a y ih =>
    obtain ⟨r, hr, hry⟩ := (trie V).run_cons_eq_some.1 h
    have hra : r = x ++ [a] := by
      simp only [trie] at hr
      split at hr
      · exact (Option.some.inj hr).symm
      · cases hr
    rw [ih hry, hra, List.append_assoc]
    rfl

/-- When `x ++ y` is a prefix of a listed word, the run of the automaton of the vocabulary from the
state `x` on `y` ends in `x ++ y`. -/
theorem trie_run_of_prefix {p : List α × τ} (hp : p ∈ V) (y x : List α) (h : x ++ y <+: p.1) :
    (trie V).run x y = some (x ++ y) := by
  induction y generalizing x with
  | nil => simp
  | cons a y ih =>
    have hpre : x ++ [a] <+: p.1 :=
      (List.prefix_append (x ++ [a]) y).trans (by rwa [List.append_assoc])
    have hany : V.any (fun p ↦ (x ++ [a]).isPrefixOf p.1) = true :=
      List.any_eq_true.2 ⟨p, hp, List.isPrefixOf_iff_prefix.2 hpre⟩
    have hstep : (trie V).step x a = some (x ++ [a]) := by simp [trie, hany]
    rw [run_cons, hstep, Option.bind_some,
      ih (x ++ [a]) (by rwa [List.append_assoc]), List.append_assoc]
    rfl

/-- The buffers of the scanner `B` on a listed vocabulary are the prefixes of its words. -/
theorem trie_viable {y : List α} (hy : y ≠ []) : (trie V).viable y = true ↔ ∃ p ∈ V, y <+: p.1 := by
  constructor
  · intro h
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 h
    rcases List.eq_nil_or_concat y with rfl | ⟨y', a, rfl⟩
    · exact absurd rfl hy
    · rw [List.concat_eq_append] at hq ⊢
      obtain ⟨r, hr, hra⟩ := (trie V).run_append_eq_some.1 hq
      have hr' : r = y' := trie_run hr
      subst hr'
      obtain ⟨s, hs, _⟩ := (trie V).run_cons_eq_some.1 hra
      simp only [trie] at hs
      split at hs
      · next hany =>
        obtain ⟨p, hp, hpre⟩ := List.any_eq_true.1 hany
        exact ⟨p, hp, List.isPrefixOf_iff_prefix.1 hpre⟩
      · cases hs
  · rintro ⟨p, hp, hpre⟩
    have := trie_run_of_prefix hp y [] (by simpa using hpre)
    simp only [List.nil_append] at this
    have hv : (trie V).viable y = ((trie V).run [] y).isSome := rfl
    rw [hv, this]
    rfl

/-- The tokens of a listed vocabulary are its words: a prefix of the input is accepted with kind `t`
exactly when the first entry that lists it has kind `t`. -/
theorem trie_match {y : List α} {n : ℕ} {t : τ} :
    (trie V).Match y n t ↔
      0 < n ∧ n ≤ y.length ∧ ∃ p, V.find? (fun p ↦ p.1 == y.take n) = some p ∧ p.2 = t := by
  constructor
  · rintro ⟨hn, hle, qa, hrun, hacc⟩
    have hqa : qa = y.take n := by simpa [trie] using trie_run hrun
    subst hqa
    simp only [trie, Option.map_eq_some_iff] at hacc
    exact ⟨hn, hle, hacc⟩
  · rintro ⟨hn, hle, p, hfind, hpt⟩
    have hp : p ∈ V := List.mem_of_find?_eq_some hfind
    have hword : p.1 = y.take n := by simpa using List.find?_some hfind
    refine ⟨hn, hle, y.take n, ?_, ?_⟩
    · have := trie_run_of_prefix hp (y.take n) [] (by simp [hword])
      simpa [trie] using this
    · simp only [trie, Option.map_eq_some_iff]
      exact ⟨p, hfind, hpt⟩

end Trie

namespace Examples

open Automaton Ltr Kind

/-- The vocabulary `a`, `ab`, `b`, of one kind. -/
def abWords : List (List Ltr × Kind) := [([a], D), ([a, b], D), ([b], D)]

/-- The scanner `B` on the vocabulary `a`, `ab`, `b`: it agrees with the scanner on a completely
tokenizable input, holds `a` in its buffer until the next symbol decides between `a` and `ab`, and
fails on an input the scanner does not tokenize completely. -/
theorem trie_scans :
    (trie abWords).tok [a, b, a] = [(D, 2), (D, 1)] ∧
      (trie abWords).scanB [a, b, a] = some [(D, 2), (D, 1)] ∧
      (trie abWords).runB [] [a] = some [(D, 1)] ∧
        (trie abWords).drain 2 [a, a] = some ([(D, 1)], [a]) ∧
      (trie abWords).scanB [a, c] = none := by
  decide

end Examples

end SplitPoints
