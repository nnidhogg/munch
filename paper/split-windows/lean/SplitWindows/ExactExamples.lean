module

public import SplitWindows.Exact
public import SplitWindows.Examples

/-!
# The examples of Section 9.2

The examples of Section 9.2. The sets `{a, ab}` and `ab*` satisfy the hypotheses of Corollary 6
without being prefix codes. Over `{a, ab, bb}` every word of `X*` has one factorization, by a
general lemma on suffix codes, yet the scan fails on `abb` and the model refuses the witnessed
window `ab`. Over `{a, ab, b}` the word `ab` has two factorizations.
-/

@[expose] public section

namespace SplitPoints

namespace Automaton

universe u v w

variable {α : Type u} {σ : Type v} {τ : Type w} (A : Automaton α σ τ)

/-- A suffix code: no word of `X` is a proper suffix of another. -/
def SuffixCode : Prop := ∀ f g : List α, A.Word f → A.Word g → f <:+ g → f = g

variable {A}

/-- A non-empty word of `X*` begins with a word of `X`. -/
theorem InStar.exists_word_prefix {x : List α} (h : A.InStar x) (hx : x ≠ []) :
    ∃ f r, A.Word f ∧ x = f ++ r := by
  obtain ⟨fs, hfs, rfl⟩ := h
  cases fs with
  | nil => exact absurd rfl hx
  | cons f fs => exact ⟨f, fs.flatten, hfs f (List.mem_cons_self ..), rfl⟩

/-- Over a suffix code every word of `X*` has exactly one factorization: two factorizations of a
word end with the same factor, so the word is factored uniquely from its right end. -/
theorem SuffixCode.uniqueFactorization (h : A.SuffixCode) : A.UniqueFactorization := by
  intro fs
  induction fs using List.reverseRecOn with
  | nil =>
    intro fs' _ hfs' hflat
    cases fs' with
    | nil => rfl
    | cons g fs' =>
      rw [List.flatten_nil, List.flatten_cons] at hflat
      exact absurd (List.append_eq_nil_iff.1 hflat.symm).1 (hfs' g (List.mem_cons_self ..)).1
  | append_singleton fs f ih =>
    intro fs' hfs hfs' hflat
    have hf : A.Word f := hfs f (by simp)
    rw [List.flatten_append, List.flatten_singleton] at hflat
    have hne : fs' ≠ [] := by
      rintro rfl
      exact hf.1 (List.append_eq_nil_iff.1 hflat).2
    obtain ⟨fs'', g, rfl⟩ : ∃ fs'' g, fs' = fs'' ++ [g] :=
      ⟨fs'.dropLast, fs'.getLast hne, (List.dropLast_append_getLast hne).symm⟩
    have hg : A.Word g := hfs' g (by simp)
    rw [List.flatten_append, List.flatten_singleton] at hflat
    have hfg : f = g := by
      rcases List.append_eq_append_iff.1 hflat with ⟨c, -, hc⟩ | ⟨c, -, hc⟩
      · exact (h g f hg hf ⟨c, hc.symm⟩).symm
      · exact h f g hf hg ⟨c, hc.symm⟩
    subst hfg
    rw [ih fs'' (fun g hg ↦ hfs g (List.mem_append_left _ hg))
      (fun g hg ↦ hfs' g (List.mem_append_left _ hg))
      (List.append_cancel_right hflat)]

/-- A literal set none of whose words is a proper suffix of another is a suffix code. -/
theorem trie_suffixCode [DecidableEq α] {L : List (List α)}
    (h : ∀ f ∈ L, ∀ g ∈ L, f <:+ g → f = g) :
    (trie L).SuffixCode :=
  fun f g hf hg hs ↦ h f (trie_word.1 hf).2 g (trie_word.1 hg).2 hs

end Automaton

end SplitPoints

namespace SplitWindows

namespace Examples

open SplitPoints SplitPoints.Automaton

open Sym

/-! ### `{a, ab}`: the hypotheses of Corollary 6 without a prefix code -/

/-- The token set `{a, ab}`. -/
abbrev exactOne : Automaton Sym (List Sym) (List Sym) := trie [[a], [a, b]]

/-- Condition (3) of Theorem 9 over `{a, ab}`: a word of `X` followed by a non-empty `r` is in `X`
only for `r = b`, and no word of `X*` begins with `b`. -/
theorem exactOne_noOverlap : exactOne.NoOverlap := by
  intro u r z hu hr hur hstar
  obtain ⟨f, t, hf, hft⟩ := hstar.exists_word_prefix (by simp [hr])
  have hu' := (trie_word.1 hu).2
  have hur' := (trie_word.1 hur).2
  have hf' := (trie_word.1 hf).2
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hu' hur' hf'
  have hrb : r = [b] := by
    rcases hu' with rfl | rfl <;> rcases hur' with h | h <;>
      simp only [List.cons_append, List.nil_append, List.cons.injEq,
        true_and, reduceCtorEq, and_false] at h
    · exact absurd h hr
    · exact h
    · exact absurd h hr
  subst hrb
  rcases hf' with rfl | rfl <;> simp at hft

/-- Over `{a, ab}` every word of `X*` has exactly one factorization and is completely tokenizable:
the hypotheses of Corollary 6. -/
theorem exactOne_hypotheses : exactOne.UniqueFactorization ∧ exactOne.StarComplete :=
  scanExact_iff_unique.1 (scanExact_iff_noOverlap.2 exactOne_noOverlap)

/-- `{a, ab}` is not a prefix code: `a` is a proper prefix of `ab`. -/
theorem exactOne_not_prefixCode : ¬ exactOne.PrefixCode :=
  fun h ↦ absurd (h [a] [a, b] (by decide) (by decide) (by decide)) (by decide)

/-! ### `ab*`: the same over an infinite token language -/

/-- The states of the automaton of `ab*`. -/
inductive Q2
  | q0 | q1
  deriving DecidableEq

/-- The automaton of `ab*`: `q₀` moves to the accepting `q₁` on `a`, and `q₁` loops on `b`. -/
def abStar : Automaton Sym Q2 ℕ where
  init := .q0
  step
    | .q0, a => some .q1
    | .q1, b => some .q1
    | _, _ => none
  accept
    | .q1 => some 1
    | _ => none

/-- A defined run of the automaton of `ab*` from `q₁` ends in `q₁` and reads only `b`. -/
theorem abStar_run_q1 {u : List Sym} {q : Q2} (h : abStar.run .q1 u = some q) :
    q = .q1 ∧ ∀ s ∈ u, s = b := by
  induction u with
  | nil => exact ⟨(Option.some.inj h).symm, by simp⟩
  | cons s u ih =>
    obtain ⟨r, hr, hru⟩ := abStar.run_cons_eq_some.1 h
    cases s <;> cases hr
    obtain ⟨hq, hall⟩ := ih hru
    exact ⟨hq, by simpa using hall⟩

/-- The run of the automaton of `ab*` from `q₁` over `n` copies of `b` ends in `q₁`. -/
theorem abStar_run_replicate (n : ℕ) : abStar.run .q1 (List.replicate n b) = some .q1 := by
  induction n with
  | zero => rfl
  | succ n ih => exact abStar.run_cons_eq_some.2 ⟨.q1, rfl, ih⟩

/-- The token language of the automaton is `ab*`. -/
theorem abStar_word {f : List Sym} : abStar.Word f ↔ ∃ n, f = a :: List.replicate n b := by
  constructor
  · rintro ⟨hf, q, hq, -⟩
    cases f with
    | nil => exact absurd rfl hf
    | cons s t =>
      obtain ⟨r, hr, hrt⟩ := abStar.run_cons_eq_some.1 hq
      cases s <;> cases hr
      exact ⟨t.length, congrArg _ (List.eq_replicate_iff.2 ⟨rfl, (abStar_run_q1 hrt).2⟩)⟩
  · rintro ⟨n, rfl⟩
    exact ⟨List.cons_ne_nil _ _, .q1,
      abStar.run_cons_eq_some.2 ⟨.q1, rfl, abStar_run_replicate n⟩, 1, rfl⟩

/-- Condition (3) of Theorem 9 over `ab*`: a word of `X` followed by a non-empty `r` is in `X` only
if `r` is a run of `b`, and no word of `X*` begins with `b`. -/
theorem abStar_noOverlap : abStar.NoOverlap := by
  intro u r z hu hr hur hstar
  obtain ⟨f, t, hf, hft⟩ := hstar.exists_word_prefix (by simp [hr])
  obtain ⟨n, rfl⟩ := abStar_word.1 hu
  obtain ⟨m, hm⟩ := abStar_word.1 hur
  obtain ⟨k, rfl⟩ := abStar_word.1 hf
  cases r with
  | nil => exact hr rfl
  | cons s r =>
    have hs : s ∈ List.replicate m b := by
      rw [← (List.cons.inj hm).2]
      simp
    rw [List.eq_of_mem_replicate hs] at hft
    exact absurd (List.cons.inj hft).1 (by decide)

/-- Over `ab*` every word of `X*` has exactly one factorization and is completely tokenizable: the
hypotheses of Corollary 6. -/
theorem abStar_hypotheses : abStar.UniqueFactorization ∧ abStar.StarComplete :=
  scanExact_iff_unique.1 (scanExact_iff_noOverlap.2 abStar_noOverlap)

/-- `ab*` is not a prefix code: `a` is a proper prefix of `ab`. -/
theorem abStar_not_prefixCode : ¬ abStar.PrefixCode :=
  fun h ↦ absurd
    (h [a] [a, b] (abStar_word.2 ⟨0, rfl⟩) (abStar_word.2 ⟨1, rfl⟩) (by decide)) (by decide)

/-! ### `{a, ab, bb}`: unique factorization alone is not enough -/

/-- The token set `{a, ab, bb}`. -/
abbrev suffixOne : Automaton Sym (List Sym) (List Sym) := trie [[a], [a, b], [b, b]]

/-- `{a, ab, bb}` is a suffix code: the reversed set `{a, ba, bb}` is a prefix code. -/
theorem suffixOne_suffixCode : suffixOne.SuffixCode := trie_suffixCode (by decide)

/-- Over `{a, ab, bb}` every word of `X*` has exactly one factorization. -/
theorem suffixOne_unique : suffixOne.UniqueFactorization := suffixOne_suffixCode.uniqueFactorization

/-- `abb` is `a`, `bb`, two words of the token language, a factorization that covers the last byte
of the window `ab` at the head of the word with a factor beginning at offset 1 of the window, and
the scan does not take it: `abb` is in `X*` and is not completely tokenizable. -/
theorem suffixOne_factorization :
    suffixOne.Factors [[a], [b, b]] ∧ [[a], [b, b]].flatten = [] ++ [a, b] ++ [b] ∧
      FactorAt [[a], [b, b]] 1 1 ∧ ¬ suffixOne.Complete ([] ++ [a, b] ++ [b]) :=
  ⟨(by decide : ∀ f ∈ [[a], [b, b]], suffixOne.Word f), rfl,
    ⟨[[a]], [b, b], [], rfl, rfl, by decide, by decide⟩,
    by decide⟩

/-- The second hypothesis of Corollary 6 fails over `{a, ab, bb}`. -/
theorem suffixOne_not_starComplete : ¬ suffixOne.StarComplete :=
  fun h ↦ suffixOne_factorization.2.2.2
    (h _ ⟨_, suffixOne_factorization.1, suffixOne_factorization.2.1⟩)

/-- `(ab, 0)` is a certified split window. The model certifies the window `a` at origin 0, so a
token begins at every occurrence of `a`, and `ab` is a match there, so the token covers the `b`. -/
theorem suffixOne_certifiedWindow : suffixOne.CertifiedWindow [a, b] 0 := by
  have h1 : suffixOne.CertifiedWindow [a] 0 := ModelCertifies.certifiedWindow (by decide)
  refine ⟨by decide, fun u v hx ↦ ?_⟩
  have e : u ++ [a, b] ++ v = u ++ [a] ++ ([b] ++ v) := by simp
  have hb : suffixOne.Boundary (u ++ [a, b] ++ v) u.length := by
    have hc := h1.2 u ([b] ++ v) (e ▸ hx)
    rw [← e] at hc
    exact hc.boundary
  exact trie_covers_of_boundary (w := [a, b]) (r := v) _ hb (by decide)
    (drop_occurrence u _ v (c := 0) (by decide))
    (by simp) (by simp)

/-- The window `ab` is witnessed: the input `ab` is completely tokenizable. -/
theorem suffixOne_witnessed : suffixOne.Witnessed [a, b] 0 :=
  ⟨suffixOne_certifiedWindow, [], [], by decide⟩

/-- The model refuses the window `ab` at every origin: its cloud holds the pair of the factor `ab`
at origin 0 and the pair of the factor `bb` of `a`, `bb` at origin 1. -/
theorem suffixOne_refused : ¬ ∃ o, suffixOne.ModelCertifies [a, b] o :=
  not_modelCertifies_of_mem (p := ([a, b], some 0)) (p' := ([b], some 1))
    (by decide) (by decide) (by decide)

/-! ### `{a, ab, b}`, example one: the other hypothesis fails -/

/-- Over `{a, ab, b}` the word `ab` has two factorizations, `ab` and `a`, `b`. -/
theorem strictOne_not_unique : ¬ strictOne.UniqueFactorization :=
  fun h ↦ absurd (h [[a, b]] [[a], [b]] (by decide : ∀ f ∈ [[a, b]], strictOne.Word f)
    (by decide : ∀ f ∈ [[a], [b]], strictOne.Word f) rfl) (by decide)

end Examples

end SplitWindows
