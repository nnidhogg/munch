module

public import Mathlib.Data.Fintype.Basic
public import SplitPoints.Check

/-!
# The UTF-8 instance

The instance of Definition 2 given in Section 4: the token set whose tokens are the encoding forms
of UTF-8, one token per form, transcribed range for range from RFC 3629, Section 4.
-/

@[expose] public section

namespace SplitPoints

namespace Examples

open Automaton

/-- The byte alphabet `{0, …, 255}`. -/
abbrev Byte := Fin 256

/-- `lo ≤ x ≤ hi`. -/
def inRange (lo hi : ℕ) (x : Byte) : Bool := decide (lo ≤ x.val) && decide (x.val ≤ hi)

/-- A continuation byte, `0x80` to `0xBF`. -/
def isTail (x : Byte) : Bool := inRange 0x80 0xBF x

/-- A byte that begins a form: `0x00` to `0x7F`, `0xC2` to `0xDF`, `0xE0` to `0xEF`, `0xF0` to
`0xF4`. -/
def isLead (x : Byte) : Bool :=
  inRange 0x00 0x7F x || inRange 0xC2 0xDF x || inRange 0xE0 0xEF x || inRange 0xF0 0xF4 x

/-- The states: the initial state, one accepting state per form length, and one state per pending
remainder of a form. -/
inductive Utf8State
  | q0 | a1 | a2 | a3 | a4 | c2 | e0 | ed | c3a | c3b | f0 | f4 | c4a | c4b | c4c
  deriving DecidableEq

/-- The states of the UTF-8 automaton form a finite type. -/
instance : Fintype Utf8State :=
  ⟨{.q0, .a1, .a2, .a3, .a4, .c2, .e0, .ed, .c3a, .c3b, .f0, .f4, .c4a, .c4b,
    .c4c}, by rintro ⟨⟩ <;> decide⟩

/-- The automaton of the UTF-8 encoding forms. The token of a form is its length in bytes. -/
def utf8 : Automaton Byte Utf8State ℕ where
  init := .q0
  step
    | .q0, x =>
      if inRange 0x00 0x7F x then some .a1
      else if inRange 0xC2 0xDF x then some .c2
      else if inRange 0xE0 0xE0 x then some .e0
      else if inRange 0xE1 0xEC x then some .c3a
      else if inRange 0xED 0xED x then some .ed
      else if inRange 0xEE 0xEF x then some .c3a
      else if inRange 0xF0 0xF0 x then some .f0
      else if inRange 0xF1 0xF3 x then some .c4a
      else if inRange 0xF4 0xF4 x then some .f4
      else none
    | .c2, x => if isTail x then some .a2 else none
    | .e0, x => if inRange 0xA0 0xBF x then some .c3b else none
    | .ed, x => if inRange 0x80 0x9F x then some .c3b else none
    | .c3a, x => if isTail x then some .c3b else none
    | .c3b, x => if isTail x then some .a3 else none
    | .f0, x => if inRange 0x90 0xBF x then some .c4b else none
    | .f4, x => if inRange 0x80 0x8F x then some .c4b else none
    | .c4a, x => if isTail x then some .c4b else none
    | .c4b, x => if isTail x then some .c4c else none
    | .c4c, x => if isTail x then some .a4 else none
    | _, _ => none
  accept
    | .a1 => some 1
    | .a2 => some 2
    | .a3 => some 3
    | .a4 => some 4
    | _ => none

/-- Every state is in `Q⁺`. -/
theorem utf8_live : ∀ q, utf8.Live q := by
  rintro ⟨⟩
  exacts [live_of_runs [] [0x00] (by decide) (by decide),
    live_of_runs [0x00] [] (by decide) (by decide),
    live_of_runs [0xC2, 0x80] [] (by decide) (by decide),
    live_of_runs [0xE1, 0x80, 0x80] [] (by decide) (by decide),
    live_of_runs [0xF1, 0x80, 0x80, 0x80] [] (by decide) (by decide),
    live_of_runs [0xC2] [0x80] (by decide) (by decide),
    live_of_runs [0xE0] [0xA0, 0x80] (by decide) (by decide),
    live_of_runs [0xED] [0x80, 0x80] (by decide) (by decide),
    live_of_runs [0xE1] [0x80, 0x80] (by decide) (by decide),
    live_of_runs [0xE1, 0x80] [0x80] (by decide) (by decide),
    live_of_runs [0xF0] [0x90, 0x80, 0x80] (by decide) (by decide),
    live_of_runs [0xF4] [0x80, 0x80, 0x80] (by decide) (by decide),
    live_of_runs [0xF1] [0x80, 0x80, 0x80] (by decide) (by decide),
    live_of_runs [0xF1, 0x80] [0x80, 0x80] (by decide) (by decide),
    live_of_runs [0xF1, 0x80, 0x80] [0x80] (by decide) (by decide)]

set_option maxRecDepth 100000

/-- No transition returns to the initial state. -/
theorem utf8_no_return : ∀ (x : Byte) (q : Utf8State), utf8.step q x ≠ some utf8.init := by
  decide

/-- Only the initial state consumes a byte that begins a form, and it does. -/
theorem utf8_lead_step : ∀ x : Byte, isLead x = true →
    (utf8.step utf8.init x).isSome = true ∧ ∀ q, (utf8.step q x).isSome = true → q = utf8.init := by
  decide

/-- A continuation byte is consumed by the noninitial state after a two-byte lead. -/
theorem utf8_tail_step : ∀ x : Byte, isTail x = true → utf8.step .c2 x = some .a2 := by
  decide

/-- A byte that neither begins a form nor continues one is consumed by no state. -/
theorem utf8_absent_step :
    ∀ x : Byte, isLead x = false → isTail x = false → ∀ q, utf8.step q x = none := by
  decide

/-- The absent bytes are `0xC0`, `0xC1` and `0xF5` to `0xFF`. -/
theorem utf8_absent_iff : ∀ x : Byte,
    (isLead x = false ∧ isTail x = false) ↔ (x.val = 0xC0 ∨ x.val = 0xC1 ∨ 0xF5 ≤ x.val) := by
  decide

/-- A byte begins a form exactly when it lies in `0x00` to `0x7F`, `0xC2` to `0xDF`, `0xE0` to
`0xEF` or `0xF0` to `0xF4`. -/
theorem isLead_iff : ∀ x : Byte, isLead x = true ↔
    (x.val ≤ 0x7F ∨ (0xC2 ≤ x.val ∧ x.val ≤ 0xDF) ∨ (0xE0 ≤ x.val ∧ x.val ≤ 0xEF) ∨
      (0xF0 ≤ x.val ∧ x.val ≤ 0xF4)) := by
  decide

/-- A byte is a continuation byte exactly when it lies in `0x80` to `0xBF`. -/
theorem isTail_iff : ∀ x : Byte, isTail x = true ↔ (0x80 ≤ x.val ∧ x.val ≤ 0xBF) := by
  decide

/-- Every byte that begins a form is certified and useful. -/
theorem utf8_lead {x : Byte} (h : isLead x = true) :
    utf8.Certified x ∧ utf8.LiveDefined utf8.init x := by
  obtain ⟨h0, h1⟩ := utf8_lead_step x h
  obtain ⟨q', hq'⟩ := Option.isSome_iff_exists.1 h0
  exact ⟨certified_of_bound (L := fun _ ↦ True) (fun _ _ ↦ trivial)
    (fun q q' _ hs _ ↦ h1 q (by rw [hs]; rfl))
      (Or.inr fun q a _ ↦ utf8_no_return a q), q', hq', utf8_live q'⟩

/-- No continuation byte is certified. -/
theorem utf8_tail {x : Byte} (h : isTail x = true) : ¬ utf8.Certified x := fun hc ↦
  absurd (hc.1 .c2 (utf8_live _) ⟨.a2, utf8_tail_step x h, utf8_live _⟩) (by decide)

/-- The bytes no form contains are certified vacuously. -/
theorem utf8_absent {x : Byte} (hl : isLead x = false) (ht : isTail x = false) : utf8.Vacuous x :=
  vacuous_of_bound (L := fun _ ↦ True) (fun _ _ ↦ trivial) fun q q' _ hs ↦ by
    rw [utf8_absent_step x hl ht q] at hs
    cases hs

/-- The scan of the five bytes encoding U+00E9 and U+20AC: a two-byte form and a three-byte form. -/
theorem utf8_scan : utf8.tok [0xC3, 0xA9, 0xE2, 0x82, 0xAC] = [(2, 2), (3, 3)] := by
  decide

end Examples

end SplitPoints
