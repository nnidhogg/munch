module

public import SplitWindows.Factorization

/-!
# Lemma 1, the positive-width equivalent

Lemma 1 of Section 2 (Positive-width equivalent): the automaton with a fresh start state that
carries the outgoing transitions of `q₀` and does not accept. Its scan is the scan of the original
automaton, it accepts the nonempty words the original accepts, and no transition enters its start.
-/

@[expose] public section

namespace SplitPoints

namespace Automaton

universe u v w

variable {α : Type u} {σ : Type v} {τ : Type w} (A : Automaton α σ τ)

/-- The automaton `A'` of Lemma 1. The fresh start is `none`: it carries the outgoing transitions of
`q₀` and does not accept. The state `some q` behaves as `q`, and `q₀` itself is retained as
`some q₀`. -/
def unroll : Automaton α (Option σ) τ where
  init := none
  step q a := (A.step (q.getD A.init) a).map some
  accept q := q.bind A.accept

variable {A}

/-- From a retained state the two automata run alike. -/
theorem unroll_run_some (q : σ) (u : List α) : A.unroll.run (some q) u = (A.run q u).map some := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih =>
    rw [run_cons, run_cons]
    change ((A.step q a).map some).bind _ = _
    cases A.step q a with
    | none => rfl
    | some r => exact ih r

/-- After one byte the run from the fresh start is the run from `q₀`. -/
theorem unroll_run_init_cons (a : α) (u : List α) :
    A.unroll.run A.unroll.init (a :: u) = (A.run A.init (a :: u)).map some := by
  rw [run_cons, run_cons]
  change ((A.step A.init a).map some).bind _ = _
  cases A.step A.init a with
  | none => rfl
  | some r => exact unroll_run_some r u

/-- An optional state `o` of `A`, read in `A'` through `some`, is a state that accepts `t` there
exactly when `o` is a state of `A` that accepts `t`. -/
theorem unroll_accept_of_map {o : Option σ} {t : τ} :
    (∃ qa, o.map some = some qa ∧ A.unroll.accept qa = some t) ↔
      ∃ qa, o = some qa ∧ A.accept qa = some t := by
  cases o with
  | none => simp
  | some q =>
    constructor
    · rintro ⟨qa, hqa, hacc⟩
      cases hqa
      exact ⟨q, rfl, hacc⟩
    · rintro ⟨qa, hqa, hacc⟩
      cases hqa
      exact ⟨some q, rfl, hacc⟩

/-- The two automata have the same matches: a match has positive length, so it never asks whether
the start accepts. -/
theorem unroll_match {w : List α} {n : ℕ} {t : τ} : A.unroll.Match w n t ↔ A.Match w n t := by
  cases n with
  | zero => exact ⟨fun h ↦ absurd h.1 (Nat.lt_irrefl 0), fun h ↦ absurd h.1 (Nat.lt_irrefl 0)⟩
  | succ m =>
    cases w with
    | nil => exact ⟨fun h ↦ absurd h matchFrom_nil, fun h ↦ absurd h matchFrom_nil⟩
    | cons a u =>
      unfold Match MatchFrom
      rw [List.take_succ_cons, unroll_run_init_cons, unroll_accept_of_map]

/-- The two automata have the same longest matches. -/
theorem unroll_longestMatch {w : List α} {n : ℕ} {t : τ} :
    A.unroll.LongestMatch w n t ↔ A.LongestMatch w n t := by
  unfold LongestMatch
  simp only [unroll_match]

/-- Lemma 1, first claim: the maximal-munch scans of `A` and `A'` agree on every input. -/
theorem unroll_tok (w : List α) : A.unroll.tok w = A.tok w := by
  induction w using tok_induction (A := A) with
  | halt w hno htok =>
    rw [htok]
    exact tok_of_no_match fun n t h ↦ hno n t (unroll_match.1 h)
  | emit w n t hl htok ih => rw [htok, tok_of_longestMatch (unroll_longestMatch.2 hl), ih]

/-- Lemma 1, second claim: `A'` accepts from its start, as token `t`, exactly the nonempty words `A`
accepts from `q₀` as token `t`. -/
theorem unroll_accepts {f : List α} {t : τ} :
    (∃ q, A.unroll.run A.unroll.init f = some q ∧ A.unroll.accept q = some t) ↔
      f ≠ [] ∧ ∃ q, A.run A.init f = some q ∧ A.accept q = some t := by
  cases f with
  | nil =>
    constructor
    · rintro ⟨q, hq, hacc⟩
      cases hq
      cases hacc
    · rintro ⟨h, -⟩
      exact absurd rfl h
  | cons a u =>
    rw [unroll_run_init_cons, unroll_accept_of_map]
    exact ⟨fun h ↦ ⟨List.cons_ne_nil a u, h⟩, fun h ↦ h.2⟩

/-- Lemma 1, third claim: no transition of `A'` enters the fresh start. -/
theorem unroll_step_ne_init (q : Option σ) (a : α) : A.unroll.step q a ≠ some A.unroll.init := by
  change (A.step (q.getD A.init) a).map some ≠ some none
  cases A.step (q.getD A.init) a with
  | none => nofun
  | some r => nofun

/-- The fresh start does not accept. -/
theorem unroll_accept_init : A.unroll.accept A.unroll.init = none := rfl

/-- The fresh start is never re-entered. -/
theorem unroll_not_reEntrant : ¬ A.unroll.ReEntrant := fun h ↦ by
  obtain ⟨q, a, -, hstep, -⟩ := reEntrant_iff_incoming.1 h
  exact unroll_step_ne_init q a hstep

/-- The words of the token language are the same. -/
theorem unroll_word {f : List α} : A.unroll.Word f ↔ A.Word f := by
  constructor
  · rintro ⟨hf, q, hq, t, ht⟩
    obtain ⟨-, q', hq', ht'⟩ := unroll_accepts.1 ⟨q, hq, ht⟩
    exact ⟨hf, q', hq', t, ht'⟩
  · rintro ⟨hf, q, hq, t, ht⟩
    obtain ⟨q', hq', ht'⟩ := unroll_accepts.2 ⟨hf, q, hq, ht⟩
    exact ⟨hf, q', hq', t, ht'⟩

/-- The boundaries, and with them every notion defined from the scan, are the same. -/
theorem unroll_boundary {w : List α} {i : ℕ} : A.unroll.Boundary w i ↔ A.Boundary w i := by
  unfold Boundary offs
  rw [unroll_tok]

/-- The two automata have the same completely tokenizable inputs. -/
theorem unroll_complete {w : List α} : A.unroll.Complete w ↔ A.Complete w := by
  unfold Complete con
  rw [unroll_tok]

/-- Lemma 1 (Positive-width equivalent). The scans of `A` and `A'` agree on every input, `A'`
accepts exactly the nonempty words `A` accepts, each as the same token, and no transition of `A'`
enters its start. The paper states the lemma for a start state that accepts; that hypothesis is not
used, and the statement holds for every automaton. -/
theorem unroll_positive_width :
    (∀ w, A.unroll.tok w = A.tok w) ∧
      (∀ f t, (∃ q, A.unroll.run A.unroll.init f = some q ∧ A.unroll.accept q = some t) ↔
        f ≠ [] ∧ ∃ q, A.run A.init f = some q ∧ A.accept q = some t) ∧
      ∀ q a, A.unroll.step q a ≠ some A.unroll.init :=
  ⟨unroll_tok, fun _ _ ↦ unroll_accepts, unroll_step_ne_init⟩

end Automaton

end SplitPoints
