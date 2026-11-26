module

public import SplitPoints.Examples

/-!
# The remarks on minimization

The remarks on minimization in Section 4.1: the equivalence a scanner's minimizer uses treats a
missing transition as distinct from one into a state that cannot accept, and is finer than
Myhill-Nerode equivalence, under which every state with an empty right language is equivalent.
-/

@[expose] public section

namespace SplitPoints

namespace Automaton

universe u v w

variable {α : Type u} {σ : Type v} {τ : Type w} (A : Automaton α σ τ)

/-- The right language of `q`, with its tokens: `δ*(q, v)` is defined and accepts `t`. -/
def Accepts (q : σ) (v : List α) (t : τ) : Prop := ∃ q', A.run q v = some q' ∧ A.accept q' = some t

/-- Myhill-Nerode equivalence: the same right language. -/
def NerodeEq (p q : σ) : Prop := ∀ v t, A.Accepts p v t ↔ A.Accepts q v t

/-- The scanner's equivalence: on every word the two runs are both defined or both undefined, and
where defined they agree on acceptance. A missing transition differs from one into a state that
cannot accept. -/
def ScanEq (p q : σ) : Prop := ∀ v, (A.run p v).map A.accept = (A.run q v).map A.accept

/-- The right language of `q` is empty. -/
def EmptyRight (q : σ) : Prop := ∀ v t, ¬ A.Accepts q v t

/-- How far a scan from `q` reads into `w` before a missing transition or the end of `w` stops it.
-/
def reads : σ → List α → ℕ
  | _, [] => 0
  | q, a :: u =>
    match A.step q a with
    | none => 0
    | some r => reads r u + 1

variable {A}

/-- The right language of `q` is empty exactly when `q` is not co-accessible. -/
theorem emptyRight_iff_not_coAcc {q : σ} : A.EmptyRight q ↔ ¬ A.CoAcc q := by
  constructor
  · rintro h ⟨v, q', hv, t, ht⟩
    exact h v t ⟨q', hv, ht⟩
  · rintro h v t ⟨q', hv, ht⟩
    exact h ⟨v, q', hv, t, ht⟩

/-- The scanner's equivalence is at least as fine as Myhill-Nerode equivalence. -/
theorem ScanEq.nerodeEq {p q : σ} (h : A.ScanEq p q) : A.NerodeEq p q := by
  intro v t
  have hv := h v
  constructor
  · rintro ⟨p', hp', ht⟩
    rw [hp'] at hv
    cases hq : A.run q v with
    | none => simp [hq] at hv
    | some q' =>
      rw [hq] at hv
      exact ⟨q', hq, by simpa [ht] using hv.symm⟩
  · rintro ⟨q', hq', ht⟩
    rw [hq'] at hv
    cases hp : A.run p v with
    | none => simp [hp] at hv
    | some p' =>
      rw [hp] at hv
      exact ⟨p', hp, by simpa [ht] using hv⟩

/-- Under Myhill-Nerode equivalence every two states with an empty right language are equivalent. -/
theorem EmptyRight.nerodeEq {p q : σ} (hp : A.EmptyRight p) (hq : A.EmptyRight q) :
    A.NerodeEq p q :=
  fun v t ↦ ⟨fun h ↦ absurd h (hp v t), fun h ↦ absurd h (hq v t)⟩

/-- On a symbol, two states equivalent for the scanner both lack a transition or both have one, into
states that are again equivalent for the scanner. -/
theorem ScanEq.step {p q : σ} (h : A.ScanEq p q) (a : α) :
    (A.step p a = none ∧ A.step q a = none) ∨ ∃ p' q', A.step p a = some p' ∧ A.step q a = some q' ∧
      A.ScanEq p' q' := by
  have h1 := h [a]
  cases hp : A.step p a with
  | none =>
    cases hq : A.step q a with
    | none => exact Or.inl ⟨rfl, rfl⟩
    | some q' => simp [run_cons, hp, hq] at h1
  | some p' =>
    cases hq : A.step q a with
    | none => simp [run_cons, hp, hq] at h1
    | some q' =>
      refine Or.inr ⟨p', q', rfl, rfl, fun v ↦ ?_⟩
      have := h (a :: v)
      simpa [run_cons, hp, hq] using this

/-- Equivalent states of the scanner read equally far into every input. -/
theorem ScanEq.reads_eq {p q : σ} (h : A.ScanEq p q) (w : List α) : A.reads p w = A.reads q w := by
  induction w generalizing p q with
  | nil => rfl
  | cons a u ih =>
    rcases h.step a with ⟨hp, hq⟩ | ⟨p', q', hp, hq, h'⟩
    · simp [reads, hp, hq]
    · simp [reads, hp, hq, ih h']

end Automaton

namespace Examples

open Automaton Sym

/-- In the automaton of `ab·∅` beside `b`, the states `q₁` and `q₂` have an empty right language and
so are Myhill-Nerode equivalent. -/
theorem emptyChain_nerode :
    emptyChain.EmptyRight .q1 ∧ emptyChain.EmptyRight .q2 ∧ emptyChain.NerodeEq .q1 .q2 :=
  have h1 := emptyRight_iff_not_coAcc.2 emptyChain_dead.2.2.1
  have h2 := emptyRight_iff_not_coAcc.2 emptyChain_dead.2.2.2
  ⟨h1, h2, h1.nerodeEq h2⟩

/-- No two distinct states of that automaton are equivalent for the scanner, so its minimizer
removes none of them. -/
theorem emptyChain_scan_minimal : ∀ p q, emptyChain.ScanEq p q → p = q := by
  rintro ⟨⟩ ⟨⟩ h <;> first
    | rfl
    | exact absurd (h []) (by decide)
    | exact absurd (h [a]) (by decide)
    | exact absurd (h [b]) (by decide)

/-- The two states differ in how far a scan reads before failing: from `q₂` the scan of `b` reads
one symbol, from `q₁` none. -/
theorem emptyChain_reads : emptyChain.reads .q2 [b] = 1 ∧ emptyChain.reads .q1 [b] = 0 := by
  decide

end Examples

end SplitPoints
