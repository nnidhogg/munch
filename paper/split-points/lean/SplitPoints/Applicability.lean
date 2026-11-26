module

public import SplitPoints.ModuloExamples

/-!
# The certificate as a rule on tokens

Section 7: the certificate read as a statement about tokens (a symbol is certified exactly when no
token contains it at a noninitial position, which is the rule behind line-based splitting and behind
framing at the producer), what discarding does not recover, and the severed block comment.
-/

@[expose] public section

namespace SplitPoints

namespace Automaton

universe u v w

variable {α : Type u} {σ : Type v} {τ : Type w} {A : Automaton α σ τ} {I : τ → Prop}

/-- A symbol is certified exactly when no accepted word contains it at a noninitial position. -/
theorem certified_iff_noninitial {b : α} :
    A.Certified b ↔ ∀ u v qa, u ≠ [] → A.run A.init (u ++ b :: v) = some qa → ¬ A.Accepting qa := by
  constructor
  · intro hb u v qa hu hrun hacc
    exact hb.not_inside hu hrun hacc
  · intro h
    have key : ∀ q, A.Live q → A.LiveDefined q b → ∀ u, A.run A.init u = some q → u = [] := by
      intro q _ ⟨q', hstep, hq'⟩ u hu
      by_contra hne
      obtain ⟨v, qa, hv, hacc⟩ := hq'.2
      exact h u v qa hne (A.run_append_eq_some.2 ⟨q, hu, A.run_cons_eq_some.2 ⟨q', hstep, hv⟩⟩) hacc
    refine ⟨fun q hq hd ↦ ?_, fun hd ⟨u, hu, hrun⟩ ↦ hu (key A.init hd.live_init hd u hrun.run)⟩
    obtain ⟨u, hu⟩ := hq.1
    have := key q hq hd u hu
    subst this
    exact (Option.some.inj hu).symm

/-- A scan begun in any live state emits no token that crosses the cut before a certified symbol: an
accepting run from a live state consumes a certified symbol only as its first symbol, and then only
from the initial state. -/
theorem Certified.not_inside_from {b : α} (hb : A.Certified b) {q : σ} (hq : A.Live q)
    {u v : List α} {qa : σ} (h : A.run q (u ++ b :: v) = some qa) (ha : A.Accepting qa) :
    u = [] ∧ q = A.init := by
  obtain ⟨x, hx⟩ := hq.1
  have hrun : A.run A.init ((x ++ u) ++ b :: v) = some qa := by
    rw [List.append_assoc]
    exact A.run_append_eq_some.2 ⟨q, hx, h⟩
  have hu : u = [] := by
    by_contra hne
    exact hb.not_inside (by simp [hne]) hrun ha
  subst hu
  obtain ⟨p, hp, hv⟩ := A.run_cons_eq_some.1 h
  exact ⟨rfl, hb.1 q hq ⟨p, hp, hq.1.step hp, CoAcc.of_run hv ha.coAcc⟩⟩

/-- A symbol the coalesced test admits is consumed live, away from the initial state, only by states
that accept a discarded token. -/
theorem CertifiedCo.accept_of_ne_init [DecidablePred I] {b : α} (h : A.CertifiedCo I b) {q : σ}
    (hq : A.Live q) (hd : A.LiveDefined q b) (hne : q ≠ A.init) :
    ∃ t, A.accept q = some t ∧ I t := by
  rcases h q hq hd with ⟨h0, _⟩ | ⟨h1, _⟩
  · exact absurd h0 hne
  · exact h1

/-- A symbol certified modulo `I` is consumed live, away from the initial state, only by states from
which no kept token is reachable. -/
theorem CertifiedMod.tokens_of_ne_init {b : α} (h : A.CertifiedMod I b) {q : σ} (hq : A.Live q)
    (hd : A.LiveDefined q b) (hne : q ≠ A.init) : ∀ t, A.Tokens q t → I t := by
  rcases h q hq hd with ⟨h0, _⟩ | ⟨_, _, h3⟩
  · exact absurd h0 hne
  · exact h3

end Automaton

namespace Examples

open Automaton

/-- The symbols of the block-comment example: slash, star, a letter and newline. -/
inductive Bs
  | slash | star | x | nl
  deriving DecidableEq

/-- The states of the automaton of operators, identifiers, whitespace and block comments. -/
inductive Pb
  | q0 | slash | star | id | ws | body | bodyStar | closed
  deriving DecidableEq

/-- The automaton of the operators `/` and `*` and the identifiers, of kind `K`, and of newline runs
and block comments `/* … */`, of kind `D`. -/
def blockComment : Automaton Bs Pb Kind where
  init := .q0
  step
    | .q0, .slash => some .slash
    | .q0, .star => some .star
    | .q0, .x => some .id
    | .q0, .nl => some .ws
    | .id, .x => some .id
    | .ws, .nl => some .ws
    | .slash, .star => some .body
    | .body, .star => some .bodyStar
    | .body, _ => some .body
    | .bodyStar, .slash => some .closed
    | .bodyStar, .star => some .bodyStar
    | .bodyStar, _ => some .body
    | _, _ => none
  accept
    | .slash => some .K
    | .star => some .K
    | .id => some .K
    | .ws => some .D
    | .closed => some .D
    | _ => none

/-- A comment severed at a newline leaves `/*a` and `b*/`, and both halves tokenize completely: the
operators `/` and `*` and an identifier on each side, six kept tokens in place of one discarded
comment. So newline is not safe modulo the discarded kinds, and no local test admits it. -/
theorem blockComment_cut :
    blockComment.tok [.slash, .star, .x, .nl, .x, .star, .slash] = [(.D, 7)] ∧
      blockComment.tok [.slash, .star, .x] = [(.K, 1), (.K, 1), (.K, 1)] ∧
      blockComment.tok [.nl, .x, .star, .slash] = [(.D, 1), (.K, 1), (.K, 1), (.K, 1)] ∧
      ¬ blockComment.SafeMod Disc .nl ∧ ¬ blockComment.CertifiedCo Disc .nl ∧
      ¬ blockComment.CertifiedMod Disc .nl := by
  have hns : ¬ blockComment.SafeMod Disc .nl := by
    intro h
    have := (h [.slash, .star, .x, .nl, .x, .star, .slash] (by decide) 3
      (by decide) (by decide) rfl).2.2
    revert this
    decide
  exact ⟨by decide, by decide, by decide, hns, fun h ↦ hns h.safeMod, fun h ↦ hns h.safeMod⟩

end Examples

end SplitPoints
