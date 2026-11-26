module

public import Mathlib.Basic.Finite.Sigma
public import Mathlib.SetTheory.Cardinal.Finite
public import SplitWindows.Examples
public import SplitWindows.Profile
public import SplitWindows.Semantics

/-!
# Constructions on token automata

Two constructions on token automata, with everything that transfers through them.

Restriction: an automaton is cut down to a set of states that holds the initial state and is closed
under the transition function. Runs, scans, liveness and every notion built from them are unchanged.

Coding: each symbol of an automaton is written as a codeword of a prefix code over another alphabet,
and every state reads the codewords of its symbols through a trie of fresh states that do not
accept. The code is a decoding map from codewords to symbols, so that a symbol may have several
codewords. The accepted words of the coded automaton are the codings of the accepted words, the
completely tokenizable inputs are the codings of the completely tokenizable inputs, and the tokens
of a coding are the codings of the tokens.
-/

@[expose] public section

namespace SplitPoints

namespace Automaton

universe u v w

/-! ### Restriction to a closed set of states -/

section Restrict

variable {α : Type u} {σ : Type v} {τ : Type w} (A : Automaton α σ τ)

/-- The automaton `A` on the states that satisfy `S`, a predicate that holds at the initial state
and is closed under the transition function. -/
def restrict (S : σ → Prop) (hinit : S A.init)
    (hstep : ∀ q a q', S q → A.step q a = some q' → S q') :
    Automaton α {q // S q} τ where
  step q a := (A.step q.1 a).pmap Subtype.mk fun q' h ↦ hstep q.1 a q' q.2 h
  init := ⟨A.init, hinit⟩
  accept q := A.accept q.1

variable {A} {S : σ → Prop} {hinit : S A.init} {hstep : ∀ q a q', S q → A.step q a = some q' → S q'}

/-- The restriction steps from `q` to `q'` on `a` exactly when the automaton steps between their
states on `a`. -/
theorem restrict_step {q q' : {q // S q}} {a : α} :
    (A.restrict S hinit hstep).step q a = some q' ↔ A.step q.1 a = some q'.1 := by
  change (A.step q.1 a).pmap Subtype.mk _ = some q' ↔ _
  rw [Option.pmap_eq_some_iff]
  constructor
  · rintro ⟨r, -, hr, rfl⟩
    exact hr
  · intro h
    exact ⟨q'.1, q'.2, h, rfl⟩

/-- The initial state of the restriction is `q₀`. -/
@[simp] theorem restrict_init : ((A.restrict S hinit hstep).init : σ) = A.init := rfl

/-- A state of the restriction accepts as its state does in the automaton. -/
@[simp] theorem restrict_accept (q : {q // S q}) :
    (A.restrict S hinit hstep).accept q = A.accept q.1 := rfl

/-- A run of the restriction is the run of the automaton. -/
theorem restrict_run {q q' : {q // S q}} {u : List α} :
    (A.restrict S hinit hstep).run q u = some q' ↔ A.run q.1 u = some q'.1 := by
  induction u generalizing q with
  | nil =>
    rw [run_nil, run_nil, Option.some.injEq, Option.some.injEq]
    exact ⟨fun h ↦ h ▸ rfl, Subtype.ext⟩
  | cons a u ih =>
    rw [run_cons_eq_some, run_cons_eq_some]
    constructor
    · rintro ⟨r, hr, hru⟩
      exact ⟨r.1, restrict_step.1 hr, ih.1 hru⟩
    · rintro ⟨r, hr, hru⟩
      exact ⟨⟨r, hstep q.1 a r q.2 hr⟩, restrict_step.2 hr, ih.2 hru⟩

/-- A run of the automaton from a state of the restriction stays in the restriction. -/
theorem restrict_run_exists {q : {q // S q}} {u : List α} {r : σ} (h : A.run q.1 u = some r) :
    ∃ q' : {q // S q}, q'.1 = r ∧ (A.restrict S hinit hstep).run q u = some q' := by
  induction u generalizing q with
  | nil =>
    rw [run_nil, Option.some.injEq] at h
    exact ⟨q, h, rfl⟩
  | cons a u ih =>
    obtain ⟨p, hp, hpu⟩ := A.run_cons_eq_some.1 h
    obtain ⟨q', hq', hrun⟩ := ih (q := ⟨p, hstep q.1 a p q.2 hp⟩) hpu
    exact ⟨q', hq', (A.restrict S hinit hstep).run_cons_eq_some.2 ⟨_, restrict_step.2 hp, hrun⟩⟩

/-- A state of the restriction is accepting exactly when its state is accepting in the automaton. -/
@[simp] theorem restrict_accepting {q : {q // S q}} :
    (A.restrict S hinit hstep).Accepting q ↔ A.Accepting q.1 :=
  Iff.rfl

/-- From a state of the restriction, the first `n` symbols of `x` lead to a state accepting `t`
exactly when they do so from its state in the automaton. -/
theorem restrict_matchFrom {q : {q // S q}} {x : List α} {n : ℕ} {t : τ} :
    (A.restrict S hinit hstep).MatchFrom q x n t ↔ A.MatchFrom q.1 x n t := by
  constructor
  · rintro ⟨h0, hn, qa, hrun, hacc⟩
    exact ⟨h0, hn, qa.1, restrict_run.1 hrun, hacc⟩
  · rintro ⟨h0, hn, qa, hrun, hacc⟩
    obtain ⟨q', rfl, hq'⟩ := restrict_run_exists (hinit := hinit) (hstep := hstep) hrun
    exact ⟨h0, hn, q', hq', hacc⟩

/-- The restriction has an eligible accepting position `n` with token `t` in the scan of `x` exactly
when the automaton has. -/
theorem restrict_match {x : List α} {n : ℕ} {t : τ} :
    (A.restrict S hinit hstep).Match x n t ↔ A.Match x n t :=
  restrict_matchFrom

/-- The restriction emits the token `t` of length `n` at the start of `x` exactly when the automaton
does. -/
theorem restrict_longestMatch {x : List α} {n : ℕ} {t : τ} :
    (A.restrict S hinit hstep).LongestMatch x n t ↔ A.LongestMatch x n t := by
  simp only [LongestMatch, restrict_match]

/-- The scan of the restriction is the scan of the automaton, on every input. -/
@[simp] theorem restrict_tok (x : List α) : (A.restrict S hinit hstep).tok x = A.tok x := by
  induction x using tok_induction (A := A) with
  | halt x hno htok =>
    rw [htok]
    exact tok_of_no_match fun n t h ↦ hno n t (restrict_match.1 h)
  | emit x n t hl htok ih => rw [htok, tok_of_longestMatch (restrict_longestMatch.2 hl), ih]

/-- The cumulative sums of the emitted lengths of the restriction are those of the automaton. -/
@[simp] theorem restrict_offs (x : List α) (k : ℕ) :
    (A.restrict S hinit hstep).offs x k = A.offs x k := by
  rw [offs, offs, restrict_tok]

/-- The final committed offset of the restriction on `x` is that of the automaton. -/
@[simp] theorem restrict_con (x : List α) : (A.restrict S hinit hstep).con x = A.con x := by
  rw [con, con, restrict_tok]

/-- The token boundaries of `x` under the restriction are those under the automaton. -/
@[simp] theorem restrict_boundary {x : List α} {i : ℕ} :
    (A.restrict S hinit hstep).Boundary x i ↔ A.Boundary x i := by
  simp only [Boundary, restrict_offs]

/-- An input is completely tokenizable by the restriction exactly when it is by the automaton. -/
@[simp] theorem restrict_complete {x : List α} :
    (A.restrict S hinit hstep).Complete x ↔ A.Complete x := by
  simp only [Complete, restrict_con]

/-- The token of the scan of `x` that contains offset `p` begins at `s` under the restriction
exactly when it does under the automaton. -/
@[simp] theorem restrict_covers {x : List α} {s p : ℕ} :
    (A.restrict S hinit hstep).Covers x s p ↔ A.Covers x s p := by
  simp only [Covers, restrict_offs]

/-- The restriction has the token language of the automaton. -/
@[simp] theorem restrict_word {f : List α} : (A.restrict S hinit hstep).Word f ↔ A.Word f := by
  constructor
  · rintro ⟨hf, q, hq, hacc⟩
    exact ⟨hf, q.1, restrict_run.1 hq, hacc⟩
  · rintro ⟨hf, q, hq, hacc⟩
    obtain ⟨q', rfl, hq'⟩ :=
      restrict_run_exists (q := ⟨A.init, hinit⟩) (hinit := hinit) (hstep := hstep) hq
    exact ⟨hf, q', hq', hacc⟩

/-- A state of the restriction is reachable exactly when its state is reachable in the automaton. -/
theorem restrict_reachable {q : {q // S q}} :
    (A.restrict S hinit hstep).Reachable q ↔ A.Reachable q.1 := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, restrict_run.1 hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, restrict_run.2 hx⟩

/-- A state of the restriction is co-accessible exactly when its state is co-accessible in the
automaton. -/
theorem restrict_coAcc {q : {q // S q}} : (A.restrict S hinit hstep).CoAcc q ↔ A.CoAcc q.1 := by
  constructor
  · rintro ⟨x, q', hx, hacc⟩
    exact ⟨x, q'.1, restrict_run.1 hx, hacc⟩
  · rintro ⟨x, r, hx, hacc⟩
    obtain ⟨q', rfl, hq'⟩ := restrict_run_exists (hinit := hinit) (hstep := hstep) hx
    exact ⟨x, q', hq', hacc⟩

/-- A state of the restriction is live exactly when it is live in the automaton. -/
theorem restrict_live {q : {q // S q}} : (A.restrict S hinit hstep).Live q ↔ A.Live q.1 := by
  simp only [Live, restrict_reachable, restrict_coAcc]

/-- The restriction has a live run from `q` over `x` to `q'` exactly when the automaton has one
between their states. -/
theorem restrict_liveRun {q q' : {q // S q}} {x : List α} :
    (A.restrict S hinit hstep).LiveRun q x q' ↔ A.LiveRun q.1 x q'.1 := by
  induction x generalizing q with
  | nil => exact ⟨fun h ↦ congrArg Subtype.val h, Subtype.ext⟩
  | cons a x ih =>
    constructor
    · rintro ⟨r, hr, hlive, hrun⟩
      exact ⟨r.1, restrict_step.1 hr, restrict_live.1 hlive, ih.1 hrun⟩
    · rintro ⟨r, hr, hlive, hrun⟩
      exact ⟨⟨r, hstep q.1 a r q.2 hr⟩, restrict_step.2 hr, restrict_live.2 hlive, ih.2 hrun⟩

/-- `q₀` is re-entrant in the restriction exactly when it is re-entrant in the automaton. -/
@[simp] theorem restrict_reEntrant : (A.restrict S hinit hstep).ReEntrant ↔ A.ReEntrant := by
  constructor
  · rintro ⟨x, hx, hrun⟩
    exact ⟨x, hx, restrict_liveRun.1 hrun⟩
  · rintro ⟨x, hx, hrun⟩
    exact ⟨x, hx, restrict_liveRun.2 hrun⟩

/-- A window occurs in a completely tokenizable input of the restriction exactly when it occurs in
one of the automaton. -/
@[simp] theorem restrict_occurs {W : List α} :
    (A.restrict S hinit hstep).Occurs W ↔ A.Occurs W := by
  simp only [Occurs, restrict_complete]

/-- `(W, o)` is a certified split window of the restriction exactly when it is one of the
automaton. -/
@[simp] theorem restrict_certifiedWindow {W : List α} {o : ℕ} :
    (A.restrict S hinit hstep).CertifiedWindow W o ↔ A.CertifiedWindow W o := by
  simp only [CertifiedWindow, restrict_complete, restrict_covers]

/-- `(W, o)` is a witnessed certified split window of the restriction exactly when it is one of the
automaton. -/
@[simp] theorem restrict_witnessed {W : List α} {o : ℕ} :
    (A.restrict S hinit hstep).Witnessed W o ↔ A.Witnessed W o := by
  simp only [Witnessed, restrict_certifiedWindow, restrict_occurs]

/-- Gap `g` of `W` is forced under the restriction exactly when it is forced under the automaton. -/
@[simp] theorem restrict_forced {W : List α} {g : ℕ} :
    (A.restrict S hinit hstep).Forced W g ↔ A.Forced W g := by
  simp only [Forced, restrict_complete, restrict_boundary]

/-- Gap `g` of `W` is crossed under the restriction exactly when it is crossed under the
automaton. -/
@[simp] theorem restrict_crossed {W : List α} {g : ℕ} :
    (A.restrict S hinit hstep).Crossed W g ↔ A.Crossed W g := by
  simp only [Crossed, restrict_complete, restrict_boundary]

/-- Gap `g` of `W` is open under the restriction exactly when it is open under the automaton. -/
@[simp] theorem restrict_open {W : List α} {g : ℕ} :
    (A.restrict S hinit hstep).Open W g ↔ A.Open W g := by
  simp only [Open, restrict_complete, restrict_boundary]

/-- The model issues the same certificates for the restriction, which has the same token language.
-/
theorem restrict_modelCertifies {W : List α} {o : ℕ} :
    (A.restrict S hinit hstep).ModelCertifies W o ↔ A.ModelCertifies W o :=
  modelCertifies_congr fun _ ↦ restrict_word

end Restrict

end Automaton

/-! ### Prefix codes as decoding maps -/

section Code

universe u v

variable {β : Type u} {Γ : Type v}

/-- A decoding map from codewords to symbols is a prefix code when no codeword is empty and no
codeword is a proper prefix of another. A symbol may have several codewords. -/
structure IsCode (dec : List β → Option Γ) : Prop where
  /-- The empty word is not a codeword. -/
  ne_nil : dec [] = none
  /-- A codeword that is a prefix of a codeword is that codeword. -/
  eq_of_prefix : ∀ {k k' : List β} {g g' : Γ}, dec k = some g → dec k' = some g' → k <+: k' → k = k'

/-- `x` is a coding of `y`: a concatenation of codewords that decode, in order, to the symbols of
`y`. -/
inductive Coded (dec : List β → Option Γ) : List β → List Γ → Prop
  | nil : Coded dec [] []
  | cons {k x : List β} {g : Γ} {y : List Γ} : dec k = some g →
    Coded dec x y → Coded dec (k ++ x) (g :: y)

/-- The length of the first codeword of `p ++ x`, the part `p` already read: the bytes of `x` up to
the first one at which the bytes read so far decode. -/
def codeLenAux (dec : List β → Option Γ) : List β → List β → ℕ
  | _, [] => 0
  | p, c :: s =>
    match dec (p ++ [c]) with
    | some _ => 1
    | none => codeLenAux dec (p ++ [c]) s + 1

/-- The length of the first codeword of `x`. -/
def codeLen (dec : List β → Option Γ) (x : List β) : ℕ := codeLenAux dec [] x

/-- The position map: the offset in `x` of the end of its first `j` codewords, which for a coding
`x` of `y` is the offset of symbol boundary `j` of `y`. -/
def codePos (dec : List β → Option Γ) : List β → ℕ → ℕ
  | _, 0 => 0
  | x, j + 1 => codeLen dec x + codePos dec (x.drop (codeLen dec x)) j

/-- The scan of a coding, read off the scan of the coded word: every token keeps its kind, and its
length becomes the length of the coding of its symbols. -/
def codeToks {τ : Type*} (dec : List β → Option Γ) : List β → List (τ × ℕ) → List (τ × ℕ)
  | _, [] => []
  | x, (t, m) :: ts => (t, codePos dec x m) :: codeToks dec (x.drop (codePos dec x m)) ts

variable {dec : List β → Option Γ}

/-- Under a prefix code every codeword is non-empty. -/
theorem IsCode.ne_nil_of_dec (hc : IsCode dec) {k : List β} {g : Γ} (hk : dec k = some g) :
    k ≠ [] := by
  rintro rfl
  rw [hc.ne_nil] at hk
  cases hk

/-- Two codewords that begin the same word are equal. -/
theorem IsCode.eq_of_append_eq (hc : IsCode dec) {k k' r r' : List β} {g g' : Γ}
    (hk : dec k = some g) (hk' : dec k' = some g') (h : k ++ r = k' ++ r') :
    k = k' ∧ r = r' := by
  have hkk : k = k' := by
    rcases List.append_eq_append_iff.1 h with ⟨c, rfl, -⟩ | ⟨c, rfl, -⟩
    · exact hc.eq_of_prefix hk hk' (List.prefix_append k c)
    · exact (hc.eq_of_prefix hk' hk (List.prefix_append k' c)).symm
  subst hkk
  exact ⟨rfl, List.append_cancel_left h⟩

/-- A word is a coding of the empty word exactly when it is empty. -/
@[simp] theorem coded_nil_right {x : List β} : Coded dec x [] ↔ x = [] := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact .nil

/-- `x` is a coding of `g :: y` exactly when it is a codeword `k` of `g` followed by a coding `x'`
of `y`. -/
theorem coded_cons {x : List β} {g : Γ} {y : List Γ} :
    Coded dec x (g :: y) ↔ ∃ k x', dec k = some g ∧ Coded dec x' y ∧ x = k ++ x' := by
  constructor
  · intro h
    cases h with
    | cons hk h => exact ⟨_, _, hk, h, rfl⟩
  · rintro ⟨k, x', hk, h, rfl⟩
    exact .cons hk h

/-- Codings concatenate: a coding of `y₁` followed by a coding of `y₂` is a coding of `y₁ ++ y₂`. -/
theorem Coded.append {x₁ x₂ : List β} {y₁ y₂ : List Γ} (h₁ : Coded dec x₁ y₁)
    (h₂ : Coded dec x₂ y₂) :
    Coded dec (x₁ ++ x₂) (y₁ ++ y₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons hk _ ih =>
    rw [List.append_assoc, List.cons_append]
    exact .cons hk ih

/-- A codeword of `g` is a coding of `[g]`. -/
theorem Coded.single {k : List β} {g : Γ} (hk : dec k = some g) : Coded dec k [g] := by
  have := Coded.cons hk (Coded.nil (dec := dec))
  rwa [List.append_nil] at this

/-- A coding of `y` followed by a codeword of `g` is a coding of `y ++ [g]`. -/
theorem Coded.snoc {x k : List β} {g : Γ} {y : List Γ} (h : Coded dec x y) (hk : dec k = some g) :
    Coded dec (x ++ k) (y ++ [g]) :=
  h.append (.single hk)

/-- A coding of a concatenation splits into codings of the two parts. -/
theorem Coded.split {x : List β} {y₁ y₂ : List Γ} (h : Coded dec x (y₁ ++ y₂)) :
    ∃ x₁ x₂, x = x₁ ++ x₂ ∧ Coded dec x₁ y₁ ∧ Coded dec x₂ y₂ := by
  induction y₁ generalizing x with
  | nil => exact ⟨[], x, rfl, .nil, h⟩
  | cons g y₁ ih =>
    obtain ⟨k, x', hk, h', rfl⟩ := coded_cons.1 h
    obtain ⟨x₁, x₂, rfl, h₁, h₂⟩ := ih h'
    exact ⟨k ++ x₁, x₂, (List.append_assoc _ _ _).symm, .cons hk h₁, h₂⟩

/-- Only the empty word codes the empty word. -/
theorem Coded.eq_nil_iff (hc : IsCode dec) {x : List β} {y : List Γ} (h : Coded dec x y) :
    x = [] ↔ y = [] := by
  cases h with
  | nil => exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  | cons hk _ =>
    refine ⟨fun e ↦ ?_, fun e ↦ by cases e⟩
    exact absurd (List.append_eq_nil_iff.1 e).1 (hc.ne_nil_of_dec hk)

/-- A coding that begins with a coding of `y₁` codes a word that begins with `y₁`, and what follows
codes the rest. -/
theorem Coded.cancel_left (hc : IsCode dec) {x₁ x₂ : List β} {y₁ y : List Γ} (h₁ : Coded dec x₁ y₁)
    (h : Coded dec (x₁ ++ x₂) y) : ∃ y₂, y = y₁ ++ y₂ ∧ Coded dec x₂ y₂ := by
  induction h₁ generalizing y with
  | nil => exact ⟨y, rfl, h⟩
  | @cons k x g y₁ hk _ ih =>
    cases y with
    | nil =>
      rw [coded_nil_right, List.append_assoc] at h
      exact absurd (List.append_eq_nil_iff.1 h).1 (hc.ne_nil_of_dec hk)
    | cons g' y =>
      obtain ⟨k', x', hk', h', e⟩ := coded_cons.1 h
      rw [List.append_assoc] at e
      obtain ⟨rfl, rfl⟩ := hc.eq_of_append_eq hk hk' e
      rw [hk] at hk'
      cases hk'
      obtain ⟨y₂, rfl, h₂⟩ := ih h'
      exact ⟨y₂, rfl, h₂⟩

/-- Decoding is unique. -/
theorem Coded.unique (hc : IsCode dec) {x : List β} {y y' : List Γ} (h : Coded dec x y)
    (h' : Coded dec x y') :
    y = y' := by
  rw [← List.append_nil x] at h'
  obtain ⟨y₂, rfl, h₂⟩ := h.cancel_left hc h'
  rw [(h₂.eq_nil_iff hc).1 rfl, List.append_nil]

/-! ### The position map -/

/-- Under a prefix code, when `p ++ s` is a codeword and `s` is non-empty, the first codeword of
`p ++ s ++ r`, with `p` already read, ends after the `|s|` bytes of `s`. -/
theorem codeLenAux_append (hc : IsCode dec) {p s : List β} {g : Γ} (hk : dec (p ++ s) = some g)
    (hs : s ≠ []) (r : List β) :
    codeLenAux dec p (s ++ r) = s.length := by
  induction s generalizing p with
  | nil => exact absurd rfl hs
  | cons c s ih =>
    rw [List.cons_append, codeLenAux]
    by_cases hs' : s = []
    · subst hs'
      rw [hk]
      rfl
    · have hnone : dec (p ++ [c]) = none := by
        cases h : dec (p ++ [c]) with
        | none => rfl
        | some g' =>
          have e := hc.eq_of_prefix h hk ⟨s, by simp⟩
          have := congrArg List.length e
          simp only [List.length_append, List.length_cons, List.length_nil] at this
          exact absurd (List.length_eq_zero_iff.1 (by omega)) hs'
      rw [hnone]
      simp only
      rw [ih (p := p ++ [c])
        (by rwa [List.append_assoc, List.singleton_append]) hs', List.length_cons]

/-- Under a prefix code, the first codeword of `k ++ r`, for a codeword `k`, has length `|k|`. -/
theorem codeLen_append (hc : IsCode dec) {k : List β} {g : Γ} (hk : dec k = some g) (r : List β) :
    codeLen dec (k ++ r) = k.length :=
  codeLenAux_append hc (p := []) hk (hc.ne_nil_of_dec hk) r

/-- The end of the first zero codewords is offset `0`. -/
@[simp] theorem codePos_zero (x : List β) : codePos dec x 0 = 0 := rfl

/-- The end of the first `j + 1` codewords of `x` is the length of its first codeword plus the end
of the first `j` codewords after it. -/
theorem codePos_succ (x : List β) (j : ℕ) :
    codePos dec x (j + 1) = codeLen dec x + codePos dec (x.drop (codeLen dec x)) j := rfl

/-- Under a prefix code, the end of the first `j + 1` codewords of `k ++ x`, for a codeword `k`, is
`|k|` plus the end of the first `j` codewords of `x`. -/
theorem codePos_succ_append (hc : IsCode dec) {k : List β} {g : Γ} (hk : dec k = some g)
    (x : List β) (j : ℕ) :
    codePos dec (k ++ x) (j + 1) = k.length + codePos dec x j := by
  rw [codePos_succ, codeLen_append hc hk, List.drop_left]

/-- On the empty word the position map is `0` everywhere. -/
@[simp] theorem codePos_nil (j : ℕ) : codePos dec [] j = 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [codePos_succ, List.drop_nil, ih]
    rfl

/-- The position map is additive: the end of `i + j` codewords is the end of `j` codewords after the
first `i`. -/
theorem codePos_add (x : List β) (i j : ℕ) :
    codePos dec x (i + j) = codePos dec x i + codePos dec (x.drop (codePos dec x i)) j := by
  induction i generalizing x with
  | zero => simp
  | succ i ih =>
    rw [Nat.add_right_comm, codePos_succ, codePos_succ, ih, List.drop_drop, Nat.add_assoc]

/-- The cut points of a coding: a coding of `y₁` followed by anything ends at symbol boundary
`|y₁|`. -/
theorem Coded.codePos_length (hc : IsCode dec) {x₁ : List β} {y₁ : List Γ} (h₁ : Coded dec x₁ y₁)
    (x₂ : List β) :
    codePos dec (x₁ ++ x₂) y₁.length = x₁.length := by
  induction h₁ with
  | nil => rfl
  | cons hk _ ih =>
    rw [List.append_assoc, List.length_cons, codePos_succ_append hc hk, ih, List.length_append]

/-- For a coding `x` of `y` under a prefix code, the end of the first `|y|` codewords is the end of
`x`. -/
theorem Coded.codePos_eq_length (hc : IsCode dec) {x : List β} {y : List Γ} (h : Coded dec x y) :
    codePos dec x y.length = x.length := by
  have := h.codePos_length hc []
  rwa [List.append_nil] at this

/-- The position map cuts a coding of `y` into a coding of the first `j` symbols and a coding of the
rest. -/
theorem Coded.take_drop (hc : IsCode dec) {x : List β} {y : List Γ} (h : Coded dec x y) {j : ℕ}
    (hj : j ≤ y.length) :
    Coded dec (x.take (codePos dec x j)) (y.take j) ∧
      Coded dec (x.drop (codePos dec x j)) (y.drop j) := by
  rw [← List.take_append_drop j y] at h
  obtain ⟨x₁, x₂, rfl, h₁, h₂⟩ := h.split
  have hp := h₁.codePos_length hc x₂
  rw [List.length_take, Nat.min_eq_left hj] at hp
  rw [hp, List.take_left, List.drop_left]
  exact ⟨h₁, h₂⟩

/-- For a coding `x` of `y` under a prefix code, the end of the first `j` codewords is the end of
`x` for every `j ≥ |y|`. -/
theorem Coded.codePos_of_le (hc : IsCode dec) {x : List β} {y : List Γ} (h : Coded dec x y) {j : ℕ}
    (hj : y.length ≤ j) : codePos dec x j = x.length := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [codePos_add, h.codePos_eq_length hc, List.drop_length, codePos_nil, Nat.add_zero]

/-- The position map is strictly increasing on the symbol boundaries of the coded word. -/
theorem Coded.codePos_lt (hc : IsCode dec) {x : List β} {y : List Γ} (h : Coded dec x y) {i j : ℕ}
    (hij : i < j) (hj : j ≤ y.length) :
    codePos dec x i < codePos dec x j := by
  obtain ⟨d, rfl⟩ : ∃ d, j = i + (d + 1) := ⟨j - i - 1, by omega⟩
  have h₂ := (h.take_drop hc (j := i) (by omega)).2
  obtain ⟨g, y', hy'⟩ : ∃ g y', y.drop i = g :: y' := by
    cases e : y.drop i with
    | nil =>
      have := congrArg List.length e
      rw [List.length_drop, List.length_nil] at this
      omega
    | cons g y' => exact ⟨g, y', rfl⟩
  rw [hy'] at h₂
  obtain ⟨k, x', hk, -, e⟩ := coded_cons.1 h₂
  have := List.length_pos_of_ne_nil (hc.ne_nil_of_dec hk)
  rw [codePos_add, e, codePos_succ_append hc hk]
  omega

/-- For a coding `x` of `y` under a prefix code, the position map is monotone on the symbol
boundaries up to `|y|`. -/
theorem Coded.codePos_mono (hc : IsCode dec) {x : List β} {y : List Γ} (h : Coded dec x y) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ y.length) :
    codePos dec x i ≤ codePos dec x j := by
  rcases Nat.eq_or_lt_of_le hij with rfl | hlt
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (h.codePos_lt hc hlt hj)

/-- For a coding `x` of `y` under a prefix code and symbol boundaries `i, j ≤ |y|`, the position of
`i` is below the position of `j` exactly when `i < j`. -/
theorem Coded.codePos_lt_iff (hc : IsCode dec) {x : List β} {y : List Γ} (h : Coded dec x y)
    {i j : ℕ} (hi : i ≤ y.length) (hj : j ≤ y.length) :
    codePos dec x i < codePos dec x j ↔ i < j := by
  refine ⟨fun hlt ↦ ?_, fun hlt ↦ h.codePos_lt hc hlt hj⟩
  by_contra hge
  have := h.codePos_mono hc (Nat.le_of_not_lt hge) hi
  omega

/-- For a coding `x` of `y` under a prefix code and symbol boundaries `i, j ≤ |y|`, the position of
`i` is at most the position of `j` exactly when `i ≤ j`. -/
theorem Coded.codePos_le_iff (hc : IsCode dec) {x : List β} {y : List Γ} (h : Coded dec x y)
    {i j : ℕ} (hi : i ≤ y.length) (hj : j ≤ y.length) :
    codePos dec x i ≤ codePos dec x j ↔ i ≤ j := by
  rw [← Nat.not_lt, h.codePos_lt_iff hc hj hi, Nat.not_lt]

/-- For a coding `x` of `y` under a prefix code and symbol boundaries `i, j ≤ |y|`, the positions of
`i` and `j` are equal exactly when `i = j`. -/
theorem Coded.codePos_inj (hc : IsCode dec) {x : List β} {y : List Γ} (h : Coded dec x y) {i j : ℕ}
    (hi : i ≤ y.length) (hj : j ≤ y.length) : codePos dec x i = codePos dec x j ↔ i = j := by
  refine ⟨fun e ↦ ?_, fun e ↦ e ▸ rfl⟩
  exact Nat.le_antisymm ((h.codePos_le_iff hc hi hj).1 (Nat.le_of_eq e))
    ((h.codePos_le_iff hc hj hi).1 (Nat.le_of_eq e.symm))

/-- For a coding `x` of `y` under a prefix code, every position lies within `x`. -/
theorem Coded.codePos_le_length (hc : IsCode dec) {x : List β} {y : List Γ} (h : Coded dec x y)
    (j : ℕ) :
    codePos dec x j ≤ x.length := by
  rcases Nat.le_total j y.length with hj | hj
  · rw [← h.codePos_eq_length hc]
    exact h.codePos_mono hc hj (Nat.le_refl _)
  · rw [h.codePos_of_le hc hj]

/-- The position map of a coding does not depend on what follows the coding. -/
theorem Coded.codePos_append (hc : IsCode dec) {x : List β} {y : List Γ} (h : Coded dec x y) {j : ℕ}
    (hj : j ≤ y.length) (r : List β) : codePos dec (x ++ r) j = codePos dec x j := by
  have h₁ := (h.take_drop hc hj).1
  have hp := h₁.codePos_length hc (x.drop (codePos dec x j) ++ r)
  rw [← List.append_assoc, List.take_append_drop, List.length_take,
    Nat.min_eq_left hj, List.length_take,
    Nat.min_eq_left (h.codePos_le_length hc j)] at hp
  exact hp

/-- The cut points are unique: two ways to cut a word into a coding of `j` symbols and a coding of
the rest agree. -/
theorem Coded.cut_unique (hc : IsCode dec) {x₁ x₂ x₁' x₂' : List β} {y₁ y₂ y₁' y₂' : List Γ}
    (h₁ : Coded dec x₁ y₁) (h₂ : Coded dec x₂ y₂) (h₁' : Coded dec x₁' y₁')
    (h₂' : Coded dec x₂' y₂') (hx : x₁ ++ x₂ = x₁' ++ x₂') (hlen : y₁.length = y₁'.length) :
    x₁ = x₁' ∧ x₂ = x₂' ∧ y₁ = y₁' ∧ y₂ = y₂' := by
  have e := h₁.codePos_length hc x₂
  rw [hx, hlen, h₁'.codePos_length hc x₂'] at e
  obtain ⟨rfl, rfl⟩ := List.append_inj hx e.symm
  exact ⟨rfl, rfl, h₁.unique hc h₁', h₂.unique hc h₂'⟩

/-! ### The scan of a coding, as a list -/

/-- The scan read off a coding has as many tokens as the scan it is read from. -/
theorem codeToks_length {τ : Type*} (x : List β) (ts : List (τ × ℕ)) :
    (codeToks dec x ts).length = ts.length := by
  induction ts generalizing x with
  | nil => rfl
  | cons p ts ih => simp only [codeToks, List.length_cons, ih]

/-- The scan read off a coding has the token kinds of the scan it is read from, in order. -/
theorem codeToks_kinds {τ : Type*} (x : List β) (ts : List (τ × ℕ)) :
    (codeToks dec x ts).map Prod.fst = ts.map Prod.fst := by
  induction ts generalizing x with
  | nil => rfl
  | cons p ts ih => simp only [codeToks, List.map_cons, ih]

/-- The cumulative lengths of the scan of a coding are the positions of the cumulative lengths. -/
theorem lens_take_codeToks {τ : Type*} (x : List β) (ts : List (τ × ℕ)) (k : ℕ) :
    lens ((codeToks dec x ts).take k) = codePos dec x (lens (ts.take k)) := by
  induction ts generalizing x k with
  | nil => simp [codeToks]
  | cons p ts ih =>
    cases k with
    | zero => simp
    | succ k => simp only [codeToks, List.take_succ_cons, lens_cons, ih, codePos_add]

end Code

namespace Automaton

/-! ### The coded automaton -/

section CodedAutomaton

universe u v w x

variable {β : Type u} {Γ : Type v} {σ : Type w} {τ : Type x}
  (A : Automaton Γ σ τ) (dec : List β → Option Γ)

/-- `p` is a prefix of a codeword of a symbol that `q` reads. -/
def ReadsPrefix (q : σ) (p : List β) : Prop :=
  ∃ k g q', dec k = some g ∧ A.step q g = some q' ∧ p <+: k

/-- `p` is a state of the trie under `q` other than `q` itself: a non-empty proper prefix of a
codeword of a symbol that `q` reads. -/
def Inner (q : σ) (p : List β) : Prop :=
  p ≠ [] ∧ ∃ k g q', dec k = some g ∧ A.step q g = some q' ∧ p <+: k ∧ p ≠ k

open Classical in
/-- The coded automaton. The state `(q, p)` is the state `q` after the bytes `p` of a codeword:
`(q, [])` is `q` itself and accepts as `q` does, and no other state accepts. A byte that completes a
codeword of the symbol `g` leads to `(δ(q, g), [])`; a byte that does not, and after which the bytes
read are still a prefix of a codeword of a symbol that `q` reads, extends `p`; no other transition
is defined. -/
noncomputable def coded : Automaton β (σ × List β) τ where
  step s c :=
    match dec (s.2 ++ [c]) with
    | some g => (A.step s.1 g).map fun q' ↦ (q', [])
    | none => if A.ReadsPrefix dec s.1 (s.2 ++ [c]) then some (s.1, s.2 ++ [c]) else none
  init := (A.init, [])
  accept s :=
    match s.2 with
    | [] => A.accept s.1
    | _ :: _ => none

variable {A dec}

/-- The initial state of the coded automaton is `(q₀, [])`. -/
@[simp] theorem coded_init : (A.coded dec).init = (A.init, []) := rfl

/-- The state `(q, [])` of the coded automaton accepts as `q` does. -/
@[simp] theorem coded_accept_nil (q : σ) : (A.coded dec).accept (q, []) = A.accept q := rfl

/-- The state `(q, c :: p)` of the coded automaton accepts nothing. -/
@[simp] theorem coded_accept_cons (q : σ) (c : β) (p : List β) :
    (A.coded dec).accept (q, c :: p) = none := rfl

/-- Only the states `(q, [])` accept, and they accept as `q` does. -/
theorem coded_accepting {q : σ} {p : List β} :
    (A.coded dec).Accepting (q, p) ↔ p = [] ∧ A.Accepting q := by
  cases p with
  | nil => exact ⟨fun h ↦ ⟨rfl, h⟩, fun h ↦ h.2⟩
  | cons c p =>
    refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun h ↦ by cases h.1⟩
    rw [coded_accept_cons] at ht
    cases ht

/-- When `p ++ [c]` decodes to `g`, the byte `c` leads from `(q, p)` to `(δ(q, g), [])`, and nowhere
when `δ(q, g)` is undefined. -/
theorem coded_step_of_dec {q : σ} {p : List β} {c : β} {g : Γ} (h : dec (p ++ [c]) = some g) :
    (A.coded dec).step (q, p) c = (A.step q g).map fun q' ↦ (q', []) := by
  change (match dec (p ++ [c]) with
    | some g => (A.step q g).map fun q' ↦ (q', [])
    | none => _) = _
  rw [h]

/-- When `p ++ [c]` is not a codeword but is a prefix of a codeword of a symbol that `q` reads, the
byte `c` leads from `(q, p)` to `(q, p ++ [c])`. -/
theorem coded_step_of_reads {q : σ} {p : List β} {c : β} (h : dec (p ++ [c]) = none)
    (hr : A.ReadsPrefix dec q (p ++ [c])) : (A.coded dec).step (q, p) c = some (q, p ++ [c]) := by
  change (match dec (p ++ [c]) with
    | some g => (A.step q g).map fun q' ↦ (q', [])
    | none => _) = _
  rw [h]
  exact ite_eq_left hr

/-- When `p ++ [c]` is neither a codeword nor a prefix of a codeword of a symbol that `q` reads, no
transition on `c` leaves `(q, p)`. -/
theorem coded_step_of_not_reads {q : σ} {p : List β} {c : β} (h : dec (p ++ [c]) = none)
    (hr : ¬ A.ReadsPrefix dec q (p ++ [c])) : (A.coded dec).step (q, p) c = none := by
  change (match dec (p ++ [c]) with
    | some g => (A.step q g).map fun q' ↦ (q', [])
    | none => _) = _
  rw [h]
  exact ite_eq_right hr

/-- The transitions of the coded automaton. -/
theorem coded_step_eq_some {q q' : σ} {p p' : List β} {c : β} :
    (A.coded dec).step (q, p) c = some (q', p') ↔
      (∃ g, dec (p ++ [c]) = some g ∧ A.step q g = some q' ∧ p' = []) ∨
        (dec (p ++ [c]) = none ∧ A.ReadsPrefix dec q (p ++ [c]) ∧ q' = q ∧ p' = p ++ [c]) := by
  cases h : dec (p ++ [c]) with
  | some g =>
    rw [coded_step_of_dec h]
    constructor
    · intro e
      obtain ⟨r, hr, e'⟩ := Option.map_eq_some_iff.1 e
      cases e'
      exact Or.inl ⟨g, rfl, hr, rfl⟩
    · rintro (⟨g', e, hr, rfl⟩ | ⟨e, -⟩)
      · cases e
        rw [hr]
        rfl
      · cases e
  | none =>
    by_cases hr : A.ReadsPrefix dec q (p ++ [c])
    · rw [coded_step_of_reads h hr]
      constructor
      · intro e
        cases e
        exact Or.inr ⟨rfl, hr, rfl, rfl⟩
      · rintro (⟨g', e, -⟩ | ⟨-, -, rfl, rfl⟩)
        · cases e
        · rfl
    · rw [coded_step_of_not_reads h hr]
      constructor
      · intro e
        cases e
      · rintro (⟨g', e, -⟩ | ⟨-, hr', -⟩)
        · cases e
        · exact absurd hr' hr

/-! ### Runs of the coded automaton -/

/-- Inside a codeword of a symbol that `q` reads, short of its end, the run extends the prefix read.
-/
theorem coded_run_inner (hc : IsCode dec) {q r : σ} {k p s : List β} {g : Γ} (hk : dec k = some g)
    (hq : A.step q g = some r) (hp : p ++ s <+: k) (hne : p ++ s ≠ k) :
    (A.coded dec).run (q, p) s = some (q, p ++ s) := by
  induction s generalizing p with
  | nil => rw [List.append_nil, run_nil]
  | cons c s ih =>
    have e : p ++ c :: s = (p ++ [c]) ++ s := by rw [List.append_assoc, List.singleton_append]
    rw [e] at hp hne ⊢
    have hpre : p ++ [c] <+: k := List.IsPrefix.trans (List.prefix_append _ _) hp
    have hnone : dec (p ++ [c]) = none := by
      cases h : dec (p ++ [c]) with
      | none => rfl
      | some g' =>
        have e' := hc.eq_of_prefix h hk hpre
        have hlen := hp.length_le
        rw [← e', List.length_append] at hlen
        have hs : s = [] := List.length_eq_zero_iff.1 (by omega)
        rw [hs, List.append_nil] at hne
        exact absurd e' hne
    exact (A.coded dec).run_cons_eq_some.2
      ⟨_, coded_step_of_reads hnone ⟨k, g, r, hk, hq, hpre⟩, ih hp hne⟩

/-- The bytes that complete a codeword of the symbol `g` lead to `δ(q, g)`, or nowhere when `q` does
not read `g`. -/
theorem coded_run_codeword (hc : IsCode dec) {q : σ} {p s : List β} {g : Γ}
    (hk : dec (p ++ s) = some g) (hs : s ≠ []) :
    (A.coded dec).run (q, p) s = (A.step q g).map fun q' ↦ (q', []) := by
  induction s generalizing p with
  | nil => exact absurd rfl hs
  | cons c s ih =>
    by_cases hs' : s = []
    · subst hs'
      rw [run_cons, coded_step_of_dec hk]
      cases A.step q g <;> rfl
    · have e : p ++ c :: s = (p ++ [c]) ++ s := by rw [List.append_assoc, List.singleton_append]
      rw [e] at hk
      have hnone : dec (p ++ [c]) = none := by
        cases h : dec (p ++ [c]) with
        | none => rfl
        | some g' =>
          have e' := hc.eq_of_prefix h hk (List.prefix_append _ _)
          exact absurd (List.self_eq_append_right.1 e') hs'
      by_cases hr : A.ReadsPrefix dec q (p ++ [c])
      · rw [run_cons, coded_step_of_reads hnone hr]
        exact ih hk hs'
      · rw [run_cons, coded_step_of_not_reads hnone hr]
        cases h : A.step q g with
        | none => rfl
        | some r => exact absurd ⟨_, g, r, hk, h, List.prefix_append _ _⟩ hr

/-- The run on a coding is the coding of the run. -/
theorem coded_run_coded (hc : IsCode dec) {x : List β} {y : List Γ} (h : Coded dec x y) (q : σ) :
    (A.coded dec).run (q, []) x = (A.run q y).map fun q' ↦ (q', []) := by
  induction h generalizing q with
  | nil => rfl
  | @cons k x g y hk _ ih =>
    rw [run_append, coded_run_codeword hc (p := []) hk (hc.ne_nil_of_dec hk), run_cons]
    cases A.step q g with
    | none => rfl
    | some r => exact ih r

/-- Every run of the coded automaton from a state `(q, [])`: the input is a coding followed by the
bytes `p'`, the run of the automaton on the coded word ends in `q'`, and `p'` is empty or a state of
the trie under `q'`. The description of the runs needs no hypothesis on the code. -/
theorem coded_run_of_eq_some {q q' : σ} {p' x : List β}
    (h : (A.coded dec).run (q, []) x = some (q', p')) :
    ∃ x₁ y, x = x₁ ++ p' ∧ Coded dec x₁ y ∧ A.run q y = some q' ∧
      (p' = [] ∨ A.Inner dec q' p') := by
  induction x using List.reverseRecOn generalizing q' p' with
  | nil =>
    cases h
    exact ⟨[], [], rfl, .nil, rfl, Or.inl rfl⟩
  | append_singleton x c ih =>
    obtain ⟨⟨r, p⟩, hx, hstep⟩ := (A.coded dec).run_append_eq_some.1 h
    obtain ⟨t, ht, ht'⟩ := (A.coded dec).run_cons_eq_some.1 hstep
    cases ht'
    obtain ⟨x₁, y, rfl, hcoded, hrun, -⟩ := ih hx
    rcases coded_step_eq_some.1 ht with ⟨g, hdec, hg, rfl⟩ |
      ⟨hnone, ⟨k, g, r', hk, hg, hpre⟩, rfl, rfl⟩
    · refine ⟨x₁ ++ (p ++ [c]), y ++ [g], by simp, hcoded.snoc hdec, ?_, Or.inl rfl⟩
      exact A.run_append_eq_some.2 ⟨r, hrun, A.run_cons_eq_some.2 ⟨q', hg, rfl⟩⟩
    · refine ⟨x₁, y, by simp, hcoded, hrun, Or.inr ⟨by simp, k, g, r', hk, hg, hpre, fun e ↦ ?_⟩⟩
      rw [e, hk] at hnone
      cases hnone

/-- The runs of the coded automaton from a state `(q, [])`, those that end inside a codeword
included. -/
theorem coded_run_eq_some (hc : IsCode dec) {q q' : σ} {p' x : List β} :
    (A.coded dec).run (q, []) x = some (q', p') ↔
      ∃ x₁ y, x = x₁ ++ p' ∧ Coded dec x₁ y ∧ A.run q y = some q' ∧
        (p' = [] ∨ A.Inner dec q' p') := by
  refine ⟨coded_run_of_eq_some, ?_⟩
  rintro ⟨x₁, y, rfl, hcoded, hrun, hp'⟩
  refine (A.coded dec).run_append_eq_some.2
    ⟨(q', []), by rw [coded_run_coded hc hcoded, hrun]; rfl, ?_⟩
  rcases hp' with rfl | ⟨-, k, g, r, hk, hg, hpre, hne⟩
  · rfl
  · exact coded_run_inner hc (p := []) hk hg hpre hne

/-- The runs between states of the automaton are the codings of its runs. -/
theorem coded_run_nil_eq_some (hc : IsCode dec) {q q' : σ} {x : List β} :
    (A.coded dec).run (q, []) x = some (q', []) ↔ ∃ y, Coded dec x y ∧ A.run q y = some q' := by
  constructor
  · intro h
    obtain ⟨x₁, y, rfl, hcoded, hrun, -⟩ := coded_run_of_eq_some h
    exact ⟨y, by rwa [List.append_nil], hrun⟩
  · rintro ⟨y, hcoded, hrun⟩
    rw [coded_run_coded hc hcoded, hrun]
    rfl

/-- A run that leaves a trie state for a state of the automaton first completes a codeword. -/
theorem coded_run_exit {q q'' : σ} {p v : List β} (hp : p ≠ [])
    (h : (A.coded dec).run (q, p) v = some (q'', [])) :
    ∃ s v' g r, v = s ++ v' ∧ s ≠ [] ∧ dec (p ++ s) = some g ∧ A.step q g = some r ∧
      (A.coded dec).run (r, []) v' = some (q'', []) := by
  induction v generalizing p with
  | nil =>
    cases h
    exact absurd rfl hp
  | cons c v ih =>
    obtain ⟨⟨r, p'⟩, hstep, hrun⟩ := (A.coded dec).run_cons_eq_some.1 h
    rcases coded_step_eq_some.1 hstep with ⟨g, hdec, hg, rfl⟩ | ⟨-, -, rfl, rfl⟩
    · exact ⟨[c], v, g, r, rfl, by simp, hdec, hg, hrun⟩
    · obtain ⟨s, v', g, r', rfl, -, hdec, hg, hrun'⟩ := ih (by simp) hrun
      exact ⟨c :: s, v', g, r', rfl, by simp,
        by rwa [List.append_assoc, List.singleton_append] at hdec, hg, hrun'⟩

/-! ### Accepted words -/

/-- The accepted words of the coded automaton are the codings of the accepted words. -/
theorem coded_word (hc : IsCode dec) {x : List β} :
    (A.coded dec).Word x ↔ ∃ y, Coded dec x y ∧ A.Word y := by
  constructor
  · rintro ⟨hx, ⟨q, p⟩, hrun, hacc⟩
    obtain ⟨rfl, hacc'⟩ := coded_accepting.1 hacc
    obtain ⟨y, hcoded, hrun'⟩ := (coded_run_nil_eq_some hc).1 hrun
    exact ⟨y, hcoded, fun hy ↦ hx ((hcoded.eq_nil_iff hc).2 hy), q, hrun', hacc'⟩
  · rintro ⟨y, hcoded, hy, q, hrun, hacc⟩
    exact ⟨fun hx ↦
      hy ((hcoded.eq_nil_iff hc).1 hx), (q, []), (coded_run_nil_eq_some hc).2 ⟨y, hcoded, hrun⟩,
      coded_accepting.2 ⟨rfl, hacc⟩⟩

/-! ### Scans of codings -/

/-- The matches of a coding are the codings of the matches. -/
theorem _root_.SplitPoints.Coded.match_iff (hc : IsCode dec) {x : List β} {y : List Γ}
    (h : Coded dec x y) {n : ℕ} {t : τ} :
    (A.coded dec).Match x n t ↔ ∃ m, A.Match y m t ∧ codePos dec x m = n := by
  constructor
  · rintro ⟨h0, hn, ⟨q, p⟩, hrun, hacc⟩
    obtain ⟨rfl, -⟩ := coded_accepting.1 ⟨t, hacc⟩
    obtain ⟨y', hy', hrun'⟩ := (coded_run_nil_eq_some hc).1 hrun
    have h' := h
    rw [← List.take_append_drop n x] at h'
    obtain ⟨y₂, rfl, -⟩ := hy'.cancel_left hc h'
    have hpos := hy'.codePos_length hc (x.drop n)
    rw [List.take_append_drop, List.length_take, Nat.min_eq_left hn] at hpos
    have hne : y' ≠ [] := fun e ↦ by
      have := congrArg List.length ((hy'.eq_nil_iff hc).2 e)
      rw [List.length_take, Nat.min_eq_left hn, List.length_nil] at this
      omega
    exact ⟨y'.length,
      ⟨List.length_pos_of_ne_nil hne, by simp, q, by rwa [List.take_left], hacc⟩, hpos⟩
  · rintro ⟨m, ⟨h0, hm, qa, hrun, hacc⟩, rfl⟩
    have h₁ := (h.take_drop hc hm).1
    refine ⟨h.codePos_lt hc h0 hm, h.codePos_le_length hc m, (qa, []), ?_, hacc⟩
    rw [coded_init, coded_run_coded hc h₁, hrun]
    rfl

/-- The longest match of a coding is the coding of the longest match. -/
theorem _root_.SplitPoints.Coded.longestMatch (hc : IsCode dec) {x : List β} {y : List Γ}
    (h : Coded dec x y) {m : ℕ} {t : τ} (hl : A.LongestMatch y m t) :
    (A.coded dec).LongestMatch x (codePos dec x m) t := by
  refine ⟨(h.match_iff hc).2 ⟨m, hl.1, rfl⟩, fun n t' hn ↦ ?_⟩
  obtain ⟨m', hm', rfl⟩ := (h.match_iff hc).1 hn
  exact h.codePos_mono hc (hl.2 m' t' hm') hl.1.le_length

/-- The tokens of a coding are the codings of the tokens: the scan of a coding of `y` is the scan of
`y` with the length of every token replaced by the length of the coding of its symbols. -/
theorem _root_.SplitPoints.Coded.tok (hc : IsCode dec) {x : List β} {y : List Γ}
    (h : Coded dec x y) :
    (A.coded dec).tok x = codeToks dec x (A.tok y) := by
  induction y using tok_induction (A := A) generalizing x with
  | halt y hno htok =>
    rw [htok]
    refine tok_of_no_match fun n t hm ↦ ?_
    obtain ⟨m, hm', -⟩ := (h.match_iff hc).1 hm
    exact hno m t hm'
  | emit y m t hl htok ih =>
    rw [htok, tok_of_longestMatch (h.longestMatch hc hl), codeToks,
      ih (h.take_drop hc hl.1.le_length).2]

/-- The tokens of a coding have the kinds of the tokens of the coded word, in order. -/
theorem _root_.SplitPoints.Coded.tok_kinds (hc : IsCode dec) {x : List β} {y : List Γ}
    (h : Coded dec x y) :
    ((A.coded dec).tok x).map Prod.fst = (A.tok y).map Prod.fst := by
  rw [h.tok hc, codeToks_kinds]

/-- The token boundaries of a coding are the positions of the token boundaries of the coded word,
one by one. -/
theorem _root_.SplitPoints.Coded.offs (hc : IsCode dec) {x : List β} {y : List Γ}
    (h : Coded dec x y) (k : ℕ) :
    (A.coded dec).offs x k = codePos dec x (A.offs y k) := by
  rw [Automaton.offs, h.tok hc, lens_take_codeToks, Automaton.offs]

/-- For a coding `x` of `y` under a prefix code, the final committed offset of the coded automaton
on `x` is the position of the final committed offset on `y`. -/
theorem _root_.SplitPoints.Coded.con (hc : IsCode dec) {x : List β} {y : List Γ}
    (h : Coded dec x y) :
    (A.coded dec).con x = codePos dec x (A.con y) := by
  rw [← offs_length, ← offs_length, h.offs hc, h.tok hc, codeToks_length]

/-- A coding is completely tokenizable exactly when the coded word is. -/
theorem _root_.SplitPoints.Coded.complete_iff (hc : IsCode dec) {x : List β} {y : List Γ}
    (h : Coded dec x y) :
    (A.coded dec).Complete x ↔ A.Complete y := by
  rw [Complete, Complete, h.con hc, ← h.codePos_eq_length hc]
  exact h.codePos_inj hc (con_le_length y) (Nat.le_refl _)

/-- A concatenation of codings of words is a coding. -/
theorem exists_coded_flatten {fs : List (List β)} (h : ∀ f ∈ fs, ∃ y, Coded dec f y) :
    ∃ y, Coded dec fs.flatten y := by
  induction fs with
  | nil => exact ⟨[], .nil⟩
  | cons f fs ih =>
    obtain ⟨y, hy⟩ := h f List.mem_cons_self
    obtain ⟨y', hy'⟩ := ih fun f' hf' ↦ h f' (List.mem_cons_of_mem f hf')
    exact ⟨y ++ y', hy.append hy'⟩

/-- Every completely tokenizable input of the coded automaton is a coding of a completely
tokenizable input. -/
theorem coded_complete (hc : IsCode dec) {x : List β} :
    (A.coded dec).Complete x ↔ ∃ y, Coded dec x y ∧ A.Complete y := by
  constructor
  · intro hx
    obtain ⟨fs, hfs, rfl, -⟩ := hx.exists_factorization
    obtain ⟨y, hy⟩ := exists_coded_flatten fun f hf ↦ by
      obtain ⟨y, hy, -⟩ := (coded_word hc).1 (hfs f hf)
      exact ⟨y, hy⟩
    exact ⟨y, hy, (hy.complete_iff hc).1 hx⟩
  · rintro ⟨y, hy, hcomp⟩
    exact (hy.complete_iff hc).2 hcomp

/-- A symbol boundary of a coding is a token boundary exactly when it is one in the coded word. -/
theorem _root_.SplitPoints.Coded.boundary_iff (hc : IsCode dec) {x : List β} {y : List Γ}
    (h : Coded dec x y) {j : ℕ} (hj : j ≤ y.length) :
    (A.coded dec).Boundary x (codePos dec x j) ↔ A.Boundary y j := by
  constructor
  · rintro ⟨k, hk⟩
    rw [h.offs hc] at hk
    exact ⟨k, (h.codePos_inj hc (Nat.le_trans (offs_le_con y k) (con_le_length y)) hj).1 hk⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, h.offs hc k⟩

/-- Every token boundary of a coding is the position of a token boundary of the coded word. -/
theorem _root_.SplitPoints.Coded.exists_of_boundary (hc : IsCode dec) {x : List β} {y : List Γ}
    (h : Coded dec x y) {i : ℕ} (hi : (A.coded dec).Boundary x i) :
    ∃ j, A.Boundary y j ∧ codePos dec x j = i := by
  obtain ⟨k, rfl⟩ := hi
  exact ⟨A.offs y k, ⟨k, rfl⟩, (h.offs hc k).symm⟩

/-- The token of a coding that covers a byte of the codeword of symbol `p` is the coding of the
token that covers symbol `p`. -/
theorem _root_.SplitPoints.Coded.exists_of_covers (hc : IsCode dec) {x : List β} {y : List Γ}
    (h : Coded dec x y) {s' i p : ℕ} (hp : p < y.length) (hi : codePos dec x p ≤ i)
    (hi' : i < codePos dec x (p + 1)) (hcov : (A.coded dec).Covers x s' i) :
    ∃ s, A.Covers y s p ∧ codePos dec x s = s' := by
  obtain ⟨k, rfl, hle, hlt⟩ := hcov
  rw [h.offs hc] at hle hlt
  have hk : ∀ k, A.offs y k ≤ y.length := fun k ↦ Nat.le_trans (offs_le_con y k) (con_le_length y)
  refine ⟨A.offs y k, ⟨k, rfl, ?_, ?_⟩, (h.offs hc k).symm⟩
  · exact Nat.le_of_lt_succ ((h.codePos_lt_iff hc (hk k) hp).1 (Nat.lt_of_le_of_lt hle hi'))
  · exact (h.codePos_lt_iff hc (Nat.le_of_lt hp) (hk _)).1 (Nat.lt_of_le_of_lt hi hlt)

/-- Covering tokens correspond: the token of a coding that covers a byte of the codeword of symbol
`p` begins at the position of `s` exactly when the token that covers symbol `p` begins at `s`. -/
theorem _root_.SplitPoints.Coded.covers_iff (hc : IsCode dec) {x : List β} {y : List Γ}
    (h : Coded dec x y) {s p i : ℕ} (hsp : s ≤ p) (hp : p < y.length) (hi : codePos dec x p ≤ i)
    (hi' : i < codePos dec x (p + 1)) :
    (A.coded dec).Covers x (codePos dec x s) i ↔ A.Covers y s p := by
  constructor
  · intro hcov
    obtain ⟨s₀, hs₀, e⟩ := h.exists_of_covers hc hp hi hi' hcov
    have := (h.codePos_inj hc (Nat.le_trans hs₀.le (Nat.le_of_lt hp))
      (Nat.le_trans hsp (Nat.le_of_lt hp))).1 e
    exact this ▸ hs₀
  · rintro ⟨k, rfl, -, hlt⟩
    have hk : A.offs y (k + 1) ≤ y.length := Nat.le_trans (offs_le_con y _) (con_le_length y)
    refine ⟨k, h.offs hc k, Nat.le_trans (h.codePos_mono hc hsp (Nat.le_of_lt hp)) hi, ?_⟩
    rw [h.offs hc]
    exact Nat.lt_of_lt_of_le hi' (h.codePos_mono hc hlt hk)

/-! ### Reachable and live states -/

/-- A reachable state of the coded automaton lies over a reachable state, in its trie. -/
theorem Reachable.of_coded {q : σ} {p : List β} (h : (A.coded dec).Reachable (q, p)) :
    A.Reachable q ∧ (p = [] ∨ A.Inner dec q p) := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨x₁, y, -, -, hrun, hp⟩ := coded_run_of_eq_some hx
  exact ⟨⟨y, hrun⟩, hp⟩

/-- A run all of whose symbols have codewords has a coding. -/
theorem exists_coded_of_run (hcov : ∀ q g q', A.step q g = some q' → ∃ k, dec k = some g) {q q' : σ}
    {y : List Γ} (h : A.run q y = some q') : ∃ x, Coded dec x y := by
  induction y generalizing q with
  | nil => exact ⟨[], .nil⟩
  | cons g y ih =>
    obtain ⟨r, hr, hry⟩ := A.run_cons_eq_some.1 h
    obtain ⟨k, hk⟩ := hcov q g r hr
    obtain ⟨x, hx⟩ := ih hry
    exact ⟨k ++ x, .cons hk hx⟩

/-- When every symbol on a transition has a codeword, the reachable states of the coded automaton
are the tries under the reachable states. -/
theorem coded_reachable (hc : IsCode dec)
    (hcov : ∀ q g q', A.step q g = some q' → ∃ k, dec k = some g) {q : σ} {p : List β} :
    (A.coded dec).Reachable (q, p) ↔ A.Reachable q ∧ (p = [] ∨ A.Inner dec q p) := by
  refine ⟨Reachable.of_coded, ?_⟩
  rintro ⟨⟨y, hy⟩, hp⟩
  obtain ⟨x, hx⟩ := exists_coded_of_run hcov hy
  exact ⟨x ++ p, (coded_run_eq_some hc).2 ⟨x, y, rfl, hx, hy, hp⟩⟩

/-- When every symbol on a transition has a codeword, `(q, [])` is reachable in the coded automaton
exactly when `q` is reachable. -/
theorem coded_reachable_nil (hc : IsCode dec)
    (hcov : ∀ q g q', A.step q g = some q' → ∃ k, dec k = some g) {q : σ} :
    (A.coded dec).Reachable (q, []) ↔ A.Reachable q := by
  rw [coded_reachable hc hcov]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, Or.inl rfl⟩⟩

/-- When every symbol on a transition has a codeword, `(q, [])` is co-accessible in the coded
automaton exactly when `q` is co-accessible. -/
theorem coded_coAcc_nil (hc : IsCode dec)
    (hcov : ∀ q g q', A.step q g = some q' → ∃ k, dec k = some g) {q : σ} :
    (A.coded dec).CoAcc (q, []) ↔ A.CoAcc q := by
  constructor
  · rintro ⟨v, ⟨q', p'⟩, hrun, hacc⟩
    obtain ⟨rfl, hacc'⟩ := coded_accepting.1 hacc
    obtain ⟨y, -, hy⟩ := (coded_run_nil_eq_some hc).1 hrun
    exact ⟨y, q', hy, hacc'⟩
  · rintro ⟨y, q', hy, hacc⟩
    obtain ⟨x, hx⟩ := exists_coded_of_run hcov hy
    exact ⟨x, (q', []), (coded_run_nil_eq_some hc).2 ⟨y, hx, hy⟩, coded_accepting.2 ⟨rfl, hacc⟩⟩

/-- The state `(q, [])` is live exactly when `q` is. -/
theorem coded_live_nil (hc : IsCode dec)
    (hcov : ∀ q g q', A.step q g = some q' → ∃ k, dec k = some g) {q : σ} :
    (A.coded dec).Live (q, []) ↔ A.Live q := by
  rw [Live, Live, coded_reachable_nil hc hcov, coded_coAcc_nil hc hcov]

/-- A trie state under `q` is live exactly when `q` is reachable and the state is a proper prefix of
a codeword of a symbol that leads from `q` to a live state. -/
theorem coded_live_inner (hc : IsCode dec)
    (hcov : ∀ q g q', A.step q g = some q' → ∃ k, dec k = some g) {q : σ} {p : List β}
    (hp : p ≠ []) :
    (A.coded dec).Live (q, p) ↔
      A.Reachable q ∧ ∃ k g q', dec k = some g ∧ A.step q g = some q' ∧
        p <+: k ∧ p ≠ k ∧ A.Live q' := by
  constructor
  · rintro ⟨hreach, v, ⟨q'', p''⟩, hrun, hacc⟩
    obtain ⟨rfl, hacc'⟩ := coded_accepting.1 hacc
    obtain ⟨s, v', g, r, rfl, hs, hdec, hg, hrun'⟩ := coded_run_exit hp hrun
    obtain ⟨y, -, hy⟩ := (coded_run_nil_eq_some hc).1 hrun'
    have hq := (Reachable.of_coded hreach).1
    exact ⟨hq, p ++ s, g, r, hdec, hg, List.prefix_append _ _, fun e ↦
      hs (List.self_eq_append_right.1 e),
      hq.step hg, y, q'', hy, hacc'⟩
  · rintro ⟨hq, k, g, q', hk, hg, hpre, hne, hlive⟩
    refine ⟨(coded_reachable hc hcov).2 ⟨hq, Or.inr ⟨hp, k, g, q', hk, hg, hpre, hne⟩⟩, ?_⟩
    obtain ⟨s, rfl⟩ := hpre
    have hs : s ≠ [] := fun e ↦ hne (by rw [e, List.append_nil])
    have hrun : (A.coded dec).run (q, p) s = some (q', []) := by
      rw [coded_run_codeword hc hk hs, hg]
      rfl
    exact CoAcc.of_run hrun ((coded_coAcc_nil hc hcov).2 hlive.2)

/-- When every state is live, every state of every trie is live. -/
theorem coded_live_of_inner (hc : IsCode dec)
    (hcov : ∀ q g q', A.step q g = some q' → ∃ k, dec k = some g) (hlive : ∀ q, A.Live q) {q : σ}
    {p : List β} (h : p = [] ∨ A.Inner dec q p) :
    (A.coded dec).Live (q, p) := by
  rcases h with rfl | ⟨hp, k, g, q', hk, hg, hpre, hne⟩
  · exact (coded_live_nil hc hcov).2 (hlive q)
  · exact (coded_live_inner hc hcov hp).2 ⟨(hlive q).1, k, g, q', hk, hg, hpre, hne, hlive q'⟩

/-- The start state of the coded automaton accepts exactly when the start state does. -/
theorem coded_accepting_init : (A.coded dec).Accepting (A.coded dec).init ↔ A.Accepting A.init :=
  coded_accepting.trans ⟨fun h ↦ h.2, fun h ↦ ⟨rfl, h⟩⟩

/-- The start state of the coded automaton is re-entrant exactly when the start state is. -/
theorem coded_reEntrant (hc : IsCode dec)
    (hcov : ∀ q g q', A.step q g = some q' → ∃ k, dec k = some g) :
    (A.coded dec).ReEntrant ↔ A.ReEntrant := by
  rw [reEntrant_iff_incoming, reEntrant_iff_incoming]
  constructor
  · rintro ⟨⟨q, p⟩, c, hlive, hstep, hinit⟩
    have hinit' : A.Live A.init := (coded_live_nil hc hcov).1 hinit
    rcases coded_step_eq_some.1 hstep with ⟨g, -, hg, -⟩ | ⟨-, -, -, e⟩
    · exact ⟨q, g, ⟨(Reachable.of_coded hlive.1).1, CoAcc.of_step hg hinit'.2⟩, hg, hinit'⟩
    · exact absurd e.symm (by simp)
  · rintro ⟨q, g, hlive, hg, hinit⟩
    obtain ⟨k, hk⟩ := hcov q g _ hg
    obtain ⟨p, c, rfl⟩ : ∃ p c, k = p ++ [c] :=
      ⟨_, _, (List.dropLast_concat_getLast (hc.ne_nil_of_dec hk)).symm⟩
    have hinit' : (A.coded dec).Live (A.init, []) := (coded_live_nil hc hcov).2 hinit
    refine ⟨(q, p), c, ?_, by rw [coded_step_of_dec hk, hg]; rfl, hinit'⟩
    by_cases hp : p = []
    · rw [hp]
      exact (coded_live_nil hc hcov).2 hlive
    · exact (coded_live_inner hc hcov hp).2
        ⟨hlive.1, p ++ [c], g, A.init, hk, hg, List.prefix_append _ _, fun e ↦ by simp at e, hinit⟩

/-! ### The states that are used: a trie under every state -/

variable (A dec) in
/-- The states of the coded automaton that are used: the states `(q, [])` and, under every `q`, the
states of its trie. -/
def Used (s : σ × List β) : Prop := s.2 = [] ∨ A.Inner dec s.1 s.2

/-- The initial state of the coded automaton is used. -/
theorem used_init : A.Used dec (A.coded dec).init := Or.inl rfl

/-- Every transition of the coded automaton leads to a used state. -/
theorem used_step {s s' : σ × List β} {c : β} (h : (A.coded dec).step s c = some s') :
    A.Used dec s' := by
  obtain ⟨q, p⟩ := s
  obtain ⟨q', p'⟩ := s'
  rcases coded_step_eq_some.1 h with ⟨g, -, -, rfl⟩ | ⟨hnone, ⟨k, g, r, hk, hg, hpre⟩, rfl, rfl⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨by simp, k, g, r, hk, hg, hpre, fun (e : p ++ [c] = k) ↦ ?_⟩
    rw [e, hk] at hnone
    cases hnone

variable (A dec) in
/-- The coded automaton on its used states: the states of the automaton with a trie of fresh states
under every state, and nothing else. -/
noncomputable def codedTrie : Automaton β {s // A.Used dec s} τ :=
  (A.coded dec).restrict (A.Used dec) used_init fun _ _ _ _ h ↦ used_step h

/-- The used states are the states of the automaton and, apart from them, the states of the tries.
-/
def usedEquiv : {s // A.Used dec s} ≃ σ ⊕ {s : σ × List β // A.Inner dec s.1 s.2} where
  toFun
    | ⟨(q, []), _⟩ => .inl q
    | ⟨(q, c :: p), h⟩ => .inr ⟨(q, c :: p), h.resolve_left (List.cons_ne_nil c p)⟩
  invFun
    | .inl q => ⟨(q, []), Or.inl rfl⟩
    | .inr s => ⟨s.1, Or.inr s.2⟩
  left_inv := by
    rintro ⟨⟨q, _ | ⟨c, p⟩⟩, h⟩ <;> rfl
  right_inv := by
    rintro (q | ⟨⟨q, _ | ⟨c, p⟩⟩, h⟩)
    · rfl
    · exact absurd rfl h.1
    · rfl

/-- The trie states, sorted by the state they lie under. -/
def innerEquiv : {s : σ × List β // A.Inner dec s.1 s.2} ≃ Σ q, {p // A.Inner dec q p} where
  toFun s := ⟨s.1.1, s.1.2, s.2⟩
  invFun t := ⟨(t.1, t.2.1), t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The number of used states: the states of the automaton and the states of the tries. -/
theorem card_used [Finite σ] [Finite {s : σ × List β // A.Inner dec s.1 s.2}] :
    Nat.card {s // A.Used dec s} =
      Nat.card σ + Nat.card {s : σ × List β // A.Inner dec s.1 s.2} := by
  rw [Nat.card_congr usedEquiv, Nat.card_sum]

/-- The number of used states, state by state: under every state, the non-empty proper prefixes of
the codewords of the symbols it reads. -/
theorem card_used_sum [Fintype σ] [∀ q, Finite {p // A.Inner dec q p}] :
    Nat.card {s // A.Used dec s} = Nat.card σ + ∑ q, Nat.card {p // A.Inner dec q p} := by
  have : Finite {s : σ × List β // A.Inner dec s.1 s.2} := Finite.of_equiv _ innerEquiv.symm
  rw [card_used, Nat.card_congr innerEquiv, Nat.card_sigma]

/-! ### The coded automaton on its used states -/

/-- The coded automaton on its used states has the scan of the coded automaton, on every input. -/
@[simp] theorem codedTrie_tok (x : List β) : (A.codedTrie dec).tok x = (A.coded dec).tok x :=
  restrict_tok x

/-- The coded automaton on its used states has the token language of the coded automaton. -/
@[simp] theorem codedTrie_word {x : List β} : (A.codedTrie dec).Word x ↔ (A.coded dec).Word x :=
  restrict_word

/-- An input is completely tokenizable by the coded automaton on its used states exactly when it is
by the coded automaton. -/
@[simp] theorem codedTrie_complete {x : List β} :
    (A.codedTrie dec).Complete x ↔ (A.coded dec).Complete x :=
  restrict_complete

/-- The token boundaries of `x` under the coded automaton on its used states are those under the
coded automaton. -/
@[simp] theorem codedTrie_boundary {x : List β} {i : ℕ} :
    (A.codedTrie dec).Boundary x i ↔ (A.coded dec).Boundary x i :=
  restrict_boundary

/-- The token of the scan of `x` that contains offset `p` begins at `s` under the coded automaton on
its used states exactly when it does under the coded automaton. -/
@[simp] theorem codedTrie_covers {x : List β} {s p : ℕ} :
    (A.codedTrie dec).Covers x s p ↔ (A.coded dec).Covers x s p :=
  restrict_covers

/-- A used state is accepting in the coded automaton on its used states exactly when it is accepting
in the coded automaton. -/
theorem codedTrie_accepting {s : {s // A.Used dec s}} :
    (A.codedTrie dec).Accepting s ↔ (A.coded dec).Accepting s.1 :=
  restrict_accepting

/-- A used state is live in the coded automaton on its used states exactly when it is live in the
coded automaton. -/
theorem codedTrie_live {s : {s // A.Used dec s}} :
    (A.codedTrie dec).Live s ↔ (A.coded dec).Live s.1 :=
  restrict_live

/-- The initial state is re-entrant in the coded automaton on its used states exactly when it is in
the coded automaton. -/
@[simp] theorem codedTrie_reEntrant : (A.codedTrie dec).ReEntrant ↔ (A.coded dec).ReEntrant :=
  restrict_reEntrant

/-- A window occurs in a completely tokenizable input of the coded automaton on its used states
exactly when it occurs in one of the coded automaton. -/
@[simp] theorem codedTrie_occurs {W : List β} :
    (A.codedTrie dec).Occurs W ↔ (A.coded dec).Occurs W :=
  restrict_occurs

/-- `(W, o)` is a certified split window of the coded automaton on its used states exactly when it
is one of the coded automaton. -/
@[simp] theorem codedTrie_certifiedWindow {W : List β} {o : ℕ} :
    (A.codedTrie dec).CertifiedWindow W o ↔ (A.coded dec).CertifiedWindow W o :=
  restrict_certifiedWindow

/-- `(W, o)` is a witnessed certified split window of the coded automaton on its used states exactly
when it is one of the coded automaton. -/
@[simp] theorem codedTrie_witnessed {W : List β} {o : ℕ} :
    (A.codedTrie dec).Witnessed W o ↔ (A.coded dec).Witnessed W o :=
  restrict_witnessed

/-- Gap `g` of `W` is forced under the coded automaton on its used states exactly when it is forced
under the coded automaton. -/
@[simp] theorem codedTrie_forced {W : List β} {g : ℕ} :
    (A.codedTrie dec).Forced W g ↔ (A.coded dec).Forced W g :=
  restrict_forced

/-- Gap `g` of `W` is crossed under the coded automaton on its used states exactly when it is
crossed under the coded automaton. -/
@[simp] theorem codedTrie_crossed {W : List β} {g : ℕ} :
    (A.codedTrie dec).Crossed W g ↔ (A.coded dec).Crossed W g :=
  restrict_crossed

/-- Gap `g` of `W` is open under the coded automaton on its used states exactly when it is open
under the coded automaton. -/
@[simp] theorem codedTrie_open {W : List β} {g : ℕ} :
    (A.codedTrie dec).Open W g ↔ (A.coded dec).Open W g :=
  restrict_open

/-- The model certifies `W` at origin `o` for the coded automaton on its used states exactly when it
does for the coded automaton. -/
theorem codedTrie_modelCertifies {W : List β} {o : ℕ} :
    (A.codedTrie dec).ModelCertifies W o ↔ (A.coded dec).ModelCertifies W o :=
  restrict_modelCertifies

/-- When every state is live, so is every state of the automaton with a trie under every state. -/
theorem codedTrie_live_all (hc : IsCode dec)
    (hcov : ∀ q g q', A.step q g = some q' → ∃ k, dec k = some g) (hlive : ∀ q, A.Live q)
    (s : {s // A.Used dec s}) :
    (A.codedTrie dec).Live s :=
  codedTrie_live.2 (coded_live_of_inner hc hcov hlive s.2)

/-! ### Occurrences of a coded window -/

/-- The position of a symbol boundary of the window at an occurrence. -/
theorem _root_.SplitPoints.Coded.codePos_occurrence (hc : IsCode dec) {uc Wc : List β}
    {u W : List Γ} (hu : Coded dec uc u) (hW : Coded dec Wc W) (vc : List β) {j : ℕ}
    (hj : j ≤ W.length) :
    codePos dec (uc ++ Wc ++ vc) (u.length + j) = uc.length + codePos dec Wc j := by
  rw [codePos_add, List.append_assoc, hu.codePos_length hc, List.drop_left, hW.codePos_append hc hj]

/-- An occurrence of a coded window is completely tokenizable exactly when the coded occurrence is.
-/
theorem coded_complete_occurrence (hc : IsCode dec) {uc Wc vc : List β} {u W v : List Γ}
    (hu : Coded dec uc u) (hW : Coded dec Wc W) (hv : Coded dec vc v) :
    (A.coded dec).Complete (uc ++ Wc ++ vc) ↔ A.Complete (u ++ W ++ v) :=
  ((hu.append hW).append hv).complete_iff hc

/-- A symbol boundary of the window is a token boundary at an occurrence exactly when it is one at
the coded occurrence. -/
theorem coded_boundary_occurrence (hc : IsCode dec) {uc Wc vc : List β} {u W v : List Γ}
    (hu : Coded dec uc u) (hW : Coded dec Wc W) (hv : Coded dec vc v) {g : ℕ} (hg : g ≤ W.length) :
    (A.coded dec).Boundary (uc ++ Wc ++ vc) (uc.length + codePos dec Wc g) ↔
      A.Boundary (u ++ W ++ v) (u.length + g) := by
  rw [← hu.codePos_occurrence hc hW vc hg]
  exact ((hu.append hW).append hv).boundary_iff hc (by simp only [List.length_append]; omega)

/-- Covering tokens at an occurrence: the token that covers a byte of the codeword of symbol `p` of
the window begins at the position of symbol `s` exactly when the token that covers symbol `p` begins
at symbol `s`. -/
theorem coded_covers_occurrence (hc : IsCode dec) {uc Wc vc : List β} {u W v : List Γ}
    (hu : Coded dec uc u) (hW : Coded dec Wc W) (hv : Coded dec vc v) {s p i : ℕ} (hsp : s ≤ p)
    (hp : p < W.length) (hi : codePos dec Wc p ≤ i) (hi' : i < codePos dec Wc (p + 1)) :
    (A.coded dec).Covers (uc ++ Wc ++ vc) (uc.length + codePos dec Wc s) (uc.length + i) ↔
      A.Covers (u ++ W ++ v) (u.length + s) (u.length + p) := by
  rw [← hu.codePos_occurrence hc hW vc (j := s) (by omega)]
  refine ((hu.append hW).append hv).covers_iff hc (by omega)
    (by simp only [List.length_append]; omega) ?_ ?_
  · rw [hu.codePos_occurrence hc hW vc (j := p) (by omega)]
    omega
  · rw [Nat.add_assoc, hu.codePos_occurrence hc hW vc (j := p + 1) (by omega)]
    omega

/-- The covering token of the last byte of a coded window, in the form of a certified split window:
it begins at the position of symbol `o` exactly when the token that covers the last symbol of the
window begins at symbol `o`. -/
theorem coded_covers_last (hc : IsCode dec) {uc Wc vc : List β} {u W v : List Γ}
    (hu : Coded dec uc u) (hW : Coded dec Wc W) (hv : Coded dec vc v) {o : ℕ} (ho : o < W.length) :
    (A.coded dec).Covers (uc ++ Wc ++ vc)
      (uc.length + codePos dec Wc o) (uc.length + Wc.length - 1) ↔
      A.Covers (u ++ W ++ v) (u.length + o) (u.length + W.length - 1) := by
  have h1 := hW.codePos_lt hc (i := W.length - 1) (j := W.length) (by omega) (Nat.le_refl _)
  have h2 := hW.codePos_eq_length hc
  have e1 : uc.length + Wc.length - 1 = uc.length + (Wc.length - 1) := by omega
  have e2 : u.length + W.length - 1 = u.length + (W.length - 1) := by omega
  rw [e1, e2]
  refine coded_covers_occurrence hc hu hW hv (by omega) (by omega) (by omega) ?_
  rw [Nat.sub_add_cancel (by omega)]
  omega

variable (A dec) in
/-- Every occurrence of `Wc` in a completely tokenizable input of the coded automaton begins at a
codeword boundary: what precedes it is a coding. -/
def CodeAligned (Wc : List β) : Prop :=
  ∀ uc vc : List β, (A.coded dec).Complete (uc ++ Wc ++ vc) → ∃ u, Coded dec uc u

/-- An aligned occurrence of a coded window in a completely tokenizable input is the coding of an
occurrence of the window in a completely tokenizable input. -/
theorem CodeAligned.exists (hc : IsCode dec) {Wc : List β} {W : List Γ} (hW : Coded dec Wc W)
    (hal : A.CodeAligned dec Wc) {uc vc : List β} (hx : (A.coded dec).Complete (uc ++ Wc ++ vc)) :
    ∃ u v, Coded dec uc u ∧ Coded dec vc v ∧ A.Complete (u ++ W ++ v) := by
  obtain ⟨u, hu⟩ := hal uc vc hx
  obtain ⟨y, hy, hcomp⟩ := (coded_complete hc).1 hx
  rw [List.append_assoc] at hy
  obtain ⟨y₂, rfl, hy₂⟩ := hu.cancel_left hc hy
  obtain ⟨v, rfl, hv⟩ := hW.cancel_left hc hy₂
  exact ⟨u, v, hu, hv, by rwa [List.append_assoc]⟩

/-- When every word of `fs` has a coding, so has their concatenation. -/
theorem exists_coded_of_flatten {fs : List (List Γ)} (h : ∀ f ∈ fs, ∃ x, Coded dec x f) :
    ∃ x, Coded dec x fs.flatten := by
  induction fs with
  | nil => exact ⟨[], .nil⟩
  | cons f fs ih =>
    obtain ⟨x, hx⟩ := h f List.mem_cons_self
    obtain ⟨x', hx'⟩ := ih fun f' hf' ↦ h f' (List.mem_cons_of_mem f hf')
    exact ⟨x ++ x', hx.append hx'⟩

/-- When every symbol on a transition has a codeword, every completely tokenizable input has a
coding. -/
theorem exists_coded_of_complete (hcov : ∀ q g q', A.step q g = some q' → ∃ k, dec k = some g)
    {y : List Γ} (hy : A.Complete y) :
    ∃ x, Coded dec x y := by
  obtain ⟨fs, hfs, rfl, -⟩ := hy.exists_factorization
  exact exists_coded_of_flatten fun f hf ↦ by
    obtain ⟨-, q, hq, -⟩ := hfs f hf
    exact exists_coded_of_run hcov hq

/-- Under a prefix code with a codeword for every symbol on a transition, a coding `Wc` of `W` and a
completely tokenizable input `u W v` give codings `uc` of `u` and `vc` of `v` with `uc Wc vc`
completely tokenizable by the coded automaton. -/
theorem exists_coded_occurrence (hc : IsCode dec)
    (hcov : ∀ q g q', A.step q g = some q' → ∃ k, dec k = some g) {Wc : List β} {u W v : List Γ}
    (hW : Coded dec Wc W) (hy : A.Complete (u ++ W ++ v)) :
    ∃ uc vc, Coded dec uc u ∧ Coded dec vc v ∧ (A.coded dec).Complete (uc ++ Wc ++ vc) := by
  obtain ⟨x, hx⟩ := exists_coded_of_complete hcov hy
  obtain ⟨x₁, vc, -, hx₁, hv⟩ := hx.split
  obtain ⟨uc, -, -, hu, -⟩ := hx₁.split
  exact ⟨uc, vc, hu, hv, (coded_complete_occurrence hc hu hW hv).2 hy⟩

/-- A coded window with aligned occurrences occurs in a completely tokenizable input exactly when
the window does. -/
theorem occurs_coded (hc : IsCode dec) (hcov : ∀ q g q', A.step q g = some q' → ∃ k, dec k = some g)
    {Wc : List β} {W : List Γ} (hW : Coded dec Wc W) (hal : A.CodeAligned dec Wc) :
    (A.coded dec).Occurs Wc ↔ A.Occurs W := by
  constructor
  · rintro ⟨uc, vc, hx⟩
    obtain ⟨u, v, -, -, hy⟩ := hal.exists hc hW hx
    exact ⟨u, v, hy⟩
  · rintro ⟨u, v, hy⟩
    obtain ⟨uc, vc, -, -, hx⟩ := exists_coded_occurrence hc hcov hW hy
    exact ⟨uc, vc, hx⟩

/-- A coded window with aligned occurrences is a certified split window at the position of symbol
`o` exactly when the window is one at `o`. -/
theorem certifiedWindow_coded (hc : IsCode dec)
    (hcov : ∀ q g q', A.step q g = some q' → ∃ k, dec k = some g) {Wc : List β} {W : List Γ}
    (hW : Coded dec Wc W) (hal : A.CodeAligned dec Wc) {o : ℕ} :
    (A.coded dec).CertifiedWindow Wc (codePos dec Wc o) ↔ A.CertifiedWindow W o := by
  constructor
  · rintro ⟨hlt, hall⟩
    have ho : o < W.length := by
      by_contra hge
      rw [hW.codePos_of_le hc (Nat.le_of_not_lt hge)] at hlt
      exact Nat.lt_irrefl _ hlt
    refine ⟨ho, fun u v hy ↦ ?_⟩
    obtain ⟨uc, vc, hu, hv, hx⟩ := exists_coded_occurrence hc hcov hW hy
    exact (coded_covers_last hc hu hW hv ho).1 (hall uc vc hx)
  · rintro ⟨ho, hall⟩
    refine ⟨?_, fun uc vc hx ↦ ?_⟩
    · rw [← hW.codePos_eq_length hc]
      exact hW.codePos_lt hc ho (Nat.le_refl _)
    · obtain ⟨u, v, hu, hv, hy⟩ := hal.exists hc hW hx
      exact (coded_covers_last hc hu hW hv ho).2 (hall u v hy)

/-- A coded window with aligned occurrences is witnessed at the position of symbol `o` exactly when
the window is witnessed at `o`. -/
theorem witnessed_coded (hc : IsCode dec)
    (hcov : ∀ q g q', A.step q g = some q' → ∃ k, dec k = some g) {Wc : List β} {W : List Γ}
    (hW : Coded dec Wc W) (hal : A.CodeAligned dec Wc) {o : ℕ} :
    (A.coded dec).Witnessed Wc (codePos dec Wc o) ↔ A.Witnessed W o := by
  rw [Witnessed, Witnessed, certifiedWindow_coded hc hcov hW hal, occurs_coded hc hcov hW hal]

/-- The gap of a coded window with aligned occurrences at the position of gap `g` is forced exactly
when gap `g` of the window is. -/
theorem forced_coded (hc : IsCode dec) (hcov : ∀ q g q', A.step q g = some q' → ∃ k, dec k = some g)
    {Wc : List β} {W : List Γ} (hW : Coded dec Wc W) (hal : A.CodeAligned dec Wc) {g : ℕ}
    (hg : g ≤ W.length) :
    (A.coded dec).Forced Wc (codePos dec Wc g) ↔ A.Forced W g := by
  constructor
  · intro hf u v hy
    obtain ⟨uc, vc, hu, hv, hx⟩ := exists_coded_occurrence hc hcov hW hy
    exact (coded_boundary_occurrence hc hu hW hv hg).1 (hf uc vc hx)
  · intro hf uc vc hx
    obtain ⟨u, v, hu, hv, hy⟩ := hal.exists hc hW hx
    exact (coded_boundary_occurrence hc hu hW hv hg).2 (hf u v hy)

/-- The same for crossed gaps. -/
theorem crossed_coded (hc : IsCode dec)
    (hcov : ∀ q g q', A.step q g = some q' → ∃ k, dec k = some g) {Wc : List β} {W : List Γ}
    (hW : Coded dec Wc W) (hal : A.CodeAligned dec Wc) {g : ℕ} (hg : g ≤ W.length) :
    (A.coded dec).Crossed Wc (codePos dec Wc g) ↔ A.Crossed W g := by
  constructor
  · intro hf u v hy hb
    obtain ⟨uc, vc, hu, hv, hx⟩ := exists_coded_occurrence hc hcov hW hy
    exact hf uc vc hx ((coded_boundary_occurrence hc hu hW hv hg).2 hb)
  · intro hf uc vc hx hb
    obtain ⟨u, v, hu, hv, hy⟩ := hal.exists hc hW hx
    exact hf u v hy ((coded_boundary_occurrence hc hu hW hv hg).1 hb)

/-- The same for open gaps. -/
theorem open_coded (hc : IsCode dec) (hcov : ∀ q g q', A.step q g = some q' → ∃ k, dec k = some g)
    {Wc : List β} {W : List Γ} (hW : Coded dec Wc W) (hal : A.CodeAligned dec Wc) {g : ℕ}
    (hg : g ≤ W.length) :
    (A.coded dec).Open Wc (codePos dec Wc g) ↔ A.Open W g := by
  constructor
  · rintro ⟨⟨uc, vc, hx, hb⟩, uc', vc', hx', hb'⟩
    obtain ⟨u, v, hu, hv, hy⟩ := hal.exists hc hW hx
    obtain ⟨u', v', hu', hv', hy'⟩ := hal.exists hc hW hx'
    exact ⟨⟨u, v, hy, (coded_boundary_occurrence hc hu hW hv hg).1 hb⟩, u', v', hy',
      fun hb'' ↦ hb' ((coded_boundary_occurrence hc hu' hW hv' hg).2 hb'')⟩
  · rintro ⟨⟨u, v, hy, hb⟩, u', v', hy', hb'⟩
    obtain ⟨uc, vc, hu, hv, hx⟩ := exists_coded_occurrence hc hcov hW hy
    obtain ⟨uc', vc', hu', hv', hx'⟩ := exists_coded_occurrence hc hcov hW hy'
    exact ⟨⟨uc, vc, hx, (coded_boundary_occurrence hc hu hW hv hg).2 hb⟩, uc', vc', hx',
      fun hb'' ↦ hb' ((coded_boundary_occurrence hc hu' hW hv' hg).1 hb'')⟩

end CodedAutomaton

end Automaton

/-! ### Codes given by an encoding of the symbols -/

section Encoding

universe u v

variable {β : Type u} {Γ : Type v} {enc : Γ → List β}

open Classical in
/-- The decoding map of an encoding `enc` of the symbols: the codeword `enc g` decodes to `g`. -/
noncomputable def decOfEnc (enc : Γ → List β) (k : List β) : Option Γ :=
  if h : ∃ g, enc g = k then some h.choose else none

/-- The coding of a word under an encoding of the symbols. -/
def encode (enc : Γ → List β) (y : List Γ) : List β := y.flatMap enc

/-- The coding of the empty word is empty. -/
@[simp] theorem encode_nil : encode enc [] = [] := rfl

/-- The coding of `g :: y` is `enc g` followed by the coding of `y`. -/
@[simp] theorem encode_cons (g : Γ) (y : List Γ) : encode enc (g :: y) = enc g ++ encode enc y :=
  List.flatMap_cons

/-- The coding of a concatenation is the concatenation of the codings. -/
@[simp] theorem encode_append (y y' : List Γ) :
    encode enc (y ++ y') = encode enc y ++ encode enc y' :=
  List.flatMap_append

/-- Under an injective encoding, `k` decodes to `g` exactly when `enc g = k`. -/
theorem decOfEnc_eq_some (hinj : Function.Injective enc) {k : List β} {g : Γ} :
    decOfEnc enc k = some g ↔ enc g = k := by
  unfold decOfEnc
  constructor
  · intro h
    split at h
    · rename_i hex
      cases h
      exact hex.choose_spec
    · cases h
  · intro h
    have hex : ∃ g, enc g = k := ⟨g, h⟩
    rw [dite_eq_left hex]
    exact congrArg some (hinj (hex.choose_spec.trans h.symm))

/-- An encoding with non-empty values none of which is a prefix of another gives a prefix code. -/
theorem isCode_decOfEnc (hne : ∀ g, enc g ≠ []) (hpf : ∀ g g', enc g <+: enc g' → g = g') :
    IsCode (decOfEnc enc) := by
  have hinj : Function.Injective enc := fun g g' e ↦ hpf g g' (e ▸ List.prefix_refl _)
  constructor
  · cases h : decOfEnc enc [] with
    | none => rfl
    | some g => exact absurd ((decOfEnc_eq_some hinj).1 h) (hne g)
  · intro k k' g g' hk hk' hpre
    rw [← (decOfEnc_eq_some hinj).1 hk, ← (decOfEnc_eq_some hinj).1 hk'] at hpre ⊢
    rw [hpf g g' hpre]

/-- Under an encoding of the symbols a word has one coding. -/
theorem coded_decOfEnc (hinj : Function.Injective enc) {x : List β} {y : List Γ} :
    Coded (decOfEnc enc) x y ↔ x = encode enc y := by
  constructor
  · intro h
    induction h with
    | nil => rfl
    | cons hk _ ih => rw [encode_cons, (decOfEnc_eq_some hinj).1 hk, ih]
  · rintro rfl
    induction y with
    | nil => exact .nil
    | cons g y ih => exact .cons ((decOfEnc_eq_some hinj).2 rfl) ih

/-- Under an encoding of the symbols, the position of symbol boundary `j` is the length of the
coding of the first `j` symbols. -/
theorem codePos_encode (hne : ∀ g, enc g ≠ []) (hpf : ∀ g g', enc g <+: enc g' → g = g')
    {y : List Γ} {j : ℕ} (hj : j ≤ y.length) :
    codePos (decOfEnc enc) (encode enc y) j = (encode enc (y.take j)).length := by
  have hinj : Function.Injective enc := fun g g' e ↦ hpf g g' (e ▸ List.prefix_refl _)
  have hc := isCode_decOfEnc hne hpf
  have h : Coded (decOfEnc enc) (encode enc y) y := (coded_decOfEnc hinj).2 rfl
  have h₁ := (coded_decOfEnc hinj).1 (h.take_drop hc hj).1
  rw [← h₁, List.length_take, Nat.min_eq_left (h.codePos_le_length hc j)]

end Encoding

end SplitPoints

/-! ### A small instance -/

namespace SplitWindows

namespace CodingExample

open SplitPoints SplitPoints.Automaton

/-- The automaton of `a b*` over the symbols `a`, which is `false`, and `b`, which is `true`: the
root `false` and one accepting state `true`. -/
def abStar : Automaton Bool Bool Unit where
  step
    | false, false => some true
    | true, true => some true
    | _, _ => none
  init := false
  accept q := if q then some () else none

/-- The code that writes `a` as `1` and `b` as `01`, with `true` for the byte `1`, as a decoding
map. -/
def dec : List Bool → Option Bool
  | [true] => some false
  | [false, true] => some true
  | _ => none

/-- The same code as an encoding of the symbols. -/
def enc : Bool → List Bool
  | false => [true]
  | true => [false, true]

/-- A word decodes to `g` exactly when it is `1` and `g` is `a`, or it is `01` and `g` is `b`. -/
theorem dec_eq_some {k : List Bool} {g : Bool} :
    dec k = some g ↔ (k = [true] ∧ g = false) ∨ (k = [false, true] ∧ g = true) := by
  rcases k with _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨c, l⟩⟩⟩ <;> cases g <;> simp [dec]

/-- The code that writes `a` as `1` and `b` as `01` is a prefix code. -/
theorem isCode_dec : IsCode dec := by
  refine ⟨rfl, fun {k k' g g'} hk hk' hpre ↦ ?_⟩
  rcases dec_eq_some.1 hk with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
    rcases dec_eq_some.1 hk' with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · rfl
  · exact absurd hpre (by decide)
  · exact absurd hpre (by decide)
  · rfl

/-- A map that decodes the empty word is not a prefix code. -/
theorem not_isCode_const : ¬ IsCode fun _ : List Bool ↦ some false := fun h ↦ nomatch h.ne_nil

/-- The general lemma for encodings applies to the same code. -/
theorem isCode_decOfEnc_enc : IsCode (decOfEnc enc) := isCode_decOfEnc (by decide) (by decide)

/-- Every symbol on a transition of the automaton of `a b*` has a codeword. -/
theorem dec_covers (q g q' : Bool) (_ : abStar.step q g = some q') : ∃ k, dec k = some g := by
  cases g
  · exact ⟨[true], rfl⟩
  · exact ⟨[false, true], rfl⟩

/-- `1 01 1` is a coding of `a b a`. -/
theorem coded_aba : Coded dec [true, false, true, true] [false, true, false] :=
  .cons (k := [true]) rfl (.cons (k := [false, true]) rfl (.cons (k := [true]) rfl .nil))

/-- The coding `1 01` of the word `a b` is accepted. -/
theorem word_101 : (abStar.coded dec).Word [true, false, true] :=
  (coded_word isCode_dec).2
    ⟨[false, true], .cons (k := [true]) rfl (.cons (k := [false, true]) rfl .nil),
    by simp, true, rfl, (), rfl⟩

/-- The coding `1 1` of the word `a a`, which is not accepted, is not accepted. -/
theorem not_word_11 : ¬ (abStar.coded dec).Word [true, true] := by
  intro h
  obtain ⟨y, hy, -, q, hq, -⟩ := (coded_word isCode_dec).1 h
  have h' : Coded dec [true, true] [false, false] :=
    .cons (k := [true]) rfl (.cons (k := [true]) rfl .nil)
  rw [hy.unique isCode_dec h'] at hq
  cases hq

/-- The scan of the coding `1 01 1` of `a b a`: the codings `1 01` and `1` of the tokens `a b` and
`a`. -/
theorem tok_1011 : (abStar.coded dec).tok [true, false, true, true] = [((), 3), ((), 1)] := by
  rw [coded_aba.tok isCode_dec]
  decide

/-- Both states of the automaton of `a b*` are live. -/
theorem live_all (q : Bool) : abStar.Live q := by
  cases q
  · exact ⟨⟨[], rfl⟩, [false], true, rfl, (), rfl⟩
  · exact ⟨⟨[false], rfl⟩, [], true, rfl, (), rfl⟩

/-- The one trie state: under the accepting state, after the first byte of the codeword of `b`. -/
theorem inner_iff {q : Bool} {p : List Bool} : abStar.Inner dec q p ↔ q = true ∧ p = [false] := by
  constructor
  · rintro ⟨hp, k, g, q', hk, hg, hpre, hne⟩
    rcases dec_eq_some.1 hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases p with _ | ⟨a, p⟩
      · exact absurd rfl hp
      · obtain ⟨rfl, hp'⟩ := List.cons_prefix_cons.1 hpre
        rw [List.prefix_nil.1 hp'] at hne
        exact absurd rfl hne
    · cases q
      · cases hg
      · rcases p with _ | ⟨a, _ | ⟨b, p⟩⟩
        · exact absurd rfl hp
        · obtain ⟨rfl, -⟩ := List.cons_prefix_cons.1 hpre
          exact ⟨rfl, rfl⟩
        · obtain ⟨rfl, hp'⟩ := List.cons_prefix_cons.1 hpre
          obtain ⟨rfl, hp''⟩ := List.cons_prefix_cons.1 hp'
          rw [List.prefix_nil.1 hp''] at hne
          exact absurd rfl hne
  · rintro ⟨rfl, rfl⟩
    exact ⟨by simp, [false, true], true, true, rfl, rfl, by decide, by decide⟩

/-- The trie states of the instance. -/
def innerUnit : {s : Bool × List Bool // abStar.Inner dec s.1 s.2} ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨(true, [false]), inner_iff.2 ⟨rfl, rfl⟩⟩
  left_inv := by
    rintro ⟨⟨q, p⟩, h⟩
    obtain ⟨rfl, rfl⟩ := inner_iff.1 h
    rfl
  right_inv _ := rfl

/-- The coded automaton has three states: the two states of the automaton and one trie state. -/
theorem card_states : Nat.card {s // abStar.Used dec s} = 3 := by
  have : Finite {s : Bool × List Bool // abStar.Inner dec s.1 s.2} :=
    Finite.of_equiv _ innerUnit.symm
  rw [card_used, Nat.card_congr innerUnit, Nat.card_unique (α := Unit),
    Nat.card_eq_fintype_card, Fintype.card_bool]

/-- All three states are live. -/
theorem live_states (s : {s // abStar.Used dec s}) : (abStar.codedTrie dec).Live s :=
  codedTrie_live_all isCode_dec dec_covers live_all s

/-- The byte `0` is not a coding: it is a proper prefix of a codeword. -/
theorem not_coded_0 {y : List Bool} : ¬ Coded dec [false] y := by
  intro h
  cases y with
  | nil => simp at h
  | cons g y =>
    obtain ⟨k, x', hk, -, e⟩ := coded_cons.1 h
    rcases dec_eq_some.1 hk with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp at e

/-- In a coding the byte `0` only begins a codeword, so what precedes it is a coding. -/
theorem coded_before_0 {uc r y : List Bool} (h : Coded dec (uc ++ false :: r) y) :
    ∃ u, Coded dec uc u := by
  induction y generalizing uc with
  | nil => simp at h
  | cons g y ih =>
    obtain ⟨k, x', hk, h', e⟩ := coded_cons.1 h
    rcases uc with _ | ⟨a, uc⟩
    · exact ⟨[], .nil⟩
    · rcases dec_eq_some.1 hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        obtain ⟨u, hu⟩ := ih h'
        exact ⟨false :: u, .cons (k := [true]) rfl hu⟩
      · rcases uc with _ | ⟨b, uc⟩
        · simp at e
        · simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
          obtain ⟨rfl, rfl, rfl⟩ := e
          obtain ⟨u, hu⟩ := ih h'
          exact ⟨true :: u, .cons (k := [false, true]) rfl hu⟩

/-- The occurrences of the codeword `01` of `b` are aligned. -/
theorem aligned_01 : abStar.CodeAligned dec [false, true] := by
  intro uc vc hx
  obtain ⟨y, hy, -⟩ := (coded_complete isCode_dec).1 hx
  rw [List.append_assoc] at hy
  exact coded_before_0 (r := true :: vc) hy

/-- The occurrences of the codeword `1` of `a` are not: in the coding `1 01` of `a b` the last byte
is one. -/
theorem not_aligned_1 : ¬ abStar.CodeAligned dec [true] := by
  intro h
  have hx : (abStar.coded dec).Complete ([true, false] ++ [true] ++ []) :=
    (coded_complete isCode_dec).2
      ⟨[false, true], .cons (k := [true]) rfl (.cons (k := [false, true]) rfl .nil), by decide⟩
  obtain ⟨u, hu⟩ := h [true, false] [] hx
  have h1 : Coded dec [true] [false] := .single rfl
  obtain ⟨y₂, -, hy₂⟩ := h1.cancel_left isCode_dec (x₂ := [false]) hu
  exact not_coded_0 hy₂

/-- The window `b` is not certified, since in `a b` the token that covers it begins before it, and
so its coding `01` is not certified either: the transfer of certified windows, on an aligned window.
-/
theorem not_certifiedWindow_01 : ¬ (abStar.coded dec).CertifiedWindow [false, true] 0 := by
  intro h
  have h' : abStar.CertifiedWindow [true] 0 :=
    (certifiedWindow_coded isCode_dec dec_covers
      (.single (k := [false, true]) rfl) aligned_01 (o := 0)).1 h
  exact absurd (h'.2 [false] [] (by decide)) (by decide)

end CodingExample

end SplitWindows
