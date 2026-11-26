module

public import SplitPoints.Automaton

/-!
# Matches and the longest match

Longest match, stated declaratively (Section 3): a match is a positive-length accepting prefix, and
the longest match is the greatest one.
-/

@[expose] public section

namespace SplitPoints

namespace Automaton

universe u v w

variable {α : Type u} {σ : Type v} {τ : Type w} (A : Automaton α σ τ)

/-- From state `q`, the first `n` symbols of `w` lead to a state accepting `t`, with `n` positive.
-/
def MatchFrom (q : σ) (w : List α) (n : ℕ) (t : τ) : Prop :=
  0 < n ∧ n ≤ w.length ∧ ∃ qa, A.run q (w.take n) = some qa ∧ A.accept qa = some t

/-- An eligible accepting position of the scan of `w`: a positive-length prefix accepted as token
`t`. -/
def Match (w : List α) (n : ℕ) (t : τ) : Prop := A.MatchFrom A.init w n t

/-- The token the scanner emits at the start of `w`: the last accepting position reached. -/
def LongestMatch (w : List α) (n : ℕ) (t : τ) : Prop :=
  A.Match w n t ∧ ∀ m t', A.Match w m t' → m ≤ n

variable {A}

/-- No match starts on the empty word. -/
theorem matchFrom_nil {q : σ} {n : ℕ} {t : τ} : ¬ A.MatchFrom q [] n t := by
  rintro ⟨h0, hn, _⟩
  simp at hn
  omega

/-- From `q`, a match of length `n` and kind `t` on `a :: u` is a transition on `a` into some `q'`
where either `n = 1` and `q'` accepts `t`, or `n = m + 1` and a match of length `m` and kind `t`
starts from `q'` on `u`. -/
theorem matchFrom_cons {q : σ} {a : α} {u : List α} {n : ℕ} {t : τ} :
    A.MatchFrom q (a :: u) n t ↔
      ∃ q', A.step q a = some q' ∧
        ((n = 1 ∧ A.accept q' = some t) ∨ ∃ m, n = m + 1 ∧ A.MatchFrom q' u m t) := by
  constructor
  · rintro ⟨h0, hn, qa, hrun, hacc⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [List.take_succ_cons] at hrun
    obtain ⟨q', hq', hrun'⟩ := A.run_cons_eq_some.1 hrun
    refine ⟨q', hq', ?_⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · left
      simp only [List.take_zero, run_nil, Option.some.injEq] at hrun'
      subst hrun'
      exact ⟨rfl, hacc⟩
    · right
      exact ⟨m, rfl, hm, by simpa using hn, qa, hrun', hacc⟩
  · rintro ⟨q', hq', ⟨rfl, hacc⟩ | ⟨m, rfl, hm, hlen, qa, hrun, hacc⟩⟩
    · exact ⟨Nat.one_pos, by simp, q', by simp [run_cons, hq'], hacc⟩
    · refine ⟨Nat.succ_pos m, by simpa using hlen, qa, ?_, hacc⟩
      rw [List.take_succ_cons]
      exact A.run_cons_eq_some.2 ⟨q', hq', hrun⟩

/-- A match has positive length. -/
theorem Match.pos {w : List α} {n : ℕ} {t : τ} (h : A.Match w n t) : 0 < n := h.1

/-- A match is no longer than the word it starts. -/
theorem Match.le_length {w : List α} {n : ℕ} {t : τ} (h : A.Match w n t) : n ≤ w.length := h.2.1

theorem match_nil {n : ℕ} {t : τ} : ¬ A.Match [] n t := matchFrom_nil

/-- A match in a prefix is a match in the whole input. -/
theorem Match.of_prefix {v w : List α} {n : ℕ} {t : τ} (hv : v <+: w) (h : A.Match v n t) :
    A.Match w n t := by
  obtain ⟨s, rfl⟩ := hv
  obtain ⟨h0, hn, qa, hrun, hacc⟩ := h
  exact ⟨h0, by simp; omega, qa, by rwa [List.take_append_of_le_length hn], hacc⟩

/-- A match of the whole input that ends inside a prefix is a match of the prefix. -/
theorem Match.to_prefix {v w : List α} {n : ℕ} {t : τ} (hv : v <+: w) (hn : n ≤ v.length)
    (h : A.Match w n t) : A.Match v n t := by
  obtain ⟨s, rfl⟩ := hv
  obtain ⟨h0, _, qa, hrun, hacc⟩ := h
  exact ⟨h0, hn, qa, by rwa [List.take_append_of_le_length hn] at hrun, hacc⟩

/-- Truncation removes only lookahead that failed: the longest match survives in every prefix that
contains it. -/
theorem LongestMatch.to_prefix {v w : List α} {n : ℕ} {t : τ} (hv : v <+: w) (hn : n ≤ v.length)
    (h : A.LongestMatch w n t) : A.LongestMatch v n t :=
  ⟨h.1.to_prefix hv hn, fun m t' hm ↦ h.2 m t' (hm.of_prefix hv)⟩

/-- The longest match at the start of a word is unique in its length and its kind. -/
theorem LongestMatch.unique {w : List α} {n n' : ℕ} {t t' : τ} (h : A.LongestMatch w n t)
    (h' : A.LongestMatch w n' t') : n = n' ∧ t = t' := by
  have hn : n = n' := Nat.le_antisymm (h'.2 n t h.1) (h.2 n' t' h'.1)
  subst hn
  obtain ⟨_, _, qa, hrun, hacc⟩ := h.1
  obtain ⟨_, _, qa', hrun', hacc'⟩ := h'.1
  rw [hrun] at hrun'
  cases hrun'
  rw [hacc] at hacc'
  exact ⟨rfl, Option.some.inj hacc'⟩

end Automaton

end SplitPoints
