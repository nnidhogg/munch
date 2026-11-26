module

public import SplitWindows.Tokens

/-!
# Certified split windows and witnessed windows

Definitions 1 and 2 of Section 2: the certified split window and the witnessed window.
-/

@[expose] public section

namespace SplitPoints

namespace Automaton

universe u v w

variable {α : Type u} {σ : Type v} {τ : Type w} (A : Automaton α σ τ)

/-- Definition 1: `(W, o)` is a certified split window when `o` is an offset of `W` and, in every
completely tokenizable input `u W v`, the token that contains the last byte of the occurrence begins
`o` bytes into it. An occurrence at offset `t` is written `x = u W v` with `|u| = t`. -/
def CertifiedWindow (W : List α) (o : ℕ) : Prop :=
  o < W.length ∧
    ∀ u v : List α, A.Complete (u ++ W ++ v) →
      A.Covers (u ++ W ++ v) (u.length + o) (u.length + W.length - 1)

/-- `W` occurs in some completely tokenizable input. -/
def Occurs (W : List α) : Prop := ∃ u v : List α, A.Complete (u ++ W ++ v)

/-- Definition 2: a certified split window is witnessed when some completely tokenizable input
contains it. -/
def Witnessed (W : List α) (o : ℕ) : Prop := A.CertifiedWindow W o ∧ A.Occurs W

end Automaton

end SplitPoints
