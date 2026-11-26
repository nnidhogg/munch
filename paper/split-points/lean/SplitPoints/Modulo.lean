module

public import SplitPoints.Characterization

/-!
# Certification modulo discarded tokens

Section 5, the definitions: the projection `π_I` that deletes discarded tokens, the tokens still
reachable from a state, certification modulo `I` (Definition 3), the coalesced test (Definition 4)
and safety modulo `I` (Definition 5).
-/

@[expose] public section

namespace SplitPoints

universe u v w

variable {α : Type u} {σ : Type v} {τ : Type w}

/-- `π_I`: delete every pair whose token lies in `I`. -/
def kept (I : τ → Prop) [DecidablePred I] (ts : List (τ × ℕ)) : List (τ × ℕ) :=
  ts.filter fun p ↦ decide (¬ I p.1)

section Kept

variable (I : τ → Prop) [DecidablePred I]

/-- The image of the empty stream under `π_I` is empty. -/
@[simp] theorem kept_nil : kept I ([] : List (τ × ℕ)) = [] := rfl

/-- The image of a concatenation under `π_I` is the concatenation of the images. -/
@[simp] theorem kept_append (ts ts' : List (τ × ℕ)) :
    kept I (ts ++ ts') = kept I ts ++ kept I ts' :=
  List.filter_append ..

/-- `π_I` deletes a leading pair whose token lies in `I`. -/
theorem kept_cons_of_mem {p : τ × ℕ} (h : I p.1) (ts : List (τ × ℕ)) :
    kept I (p :: ts) = kept I ts := by
  simp [kept, h]

/-- `π_I` keeps a leading pair whose token lies outside `I`. -/
theorem kept_cons_of_not_mem {p : τ × ℕ} (h : ¬ I p.1) (ts : List (τ × ℕ)) :
    kept I (p :: ts) = p :: kept I ts := by
  simp [kept, h]

/-- The image of a flattened list of streams under `π_I` is the flattening of their images. -/
theorem kept_flatten (L : List (List (τ × ℕ))) : kept I L.flatten = (L.map (kept I)).flatten := by
  induction L with
  | nil => rfl
  | cons x L ih => simp [ih]

/-- A sequence of discarded tokens has an empty image. -/
theorem kept_eq_nil {ts : List (τ × ℕ)} (h : ∀ p ∈ ts, I p.1) : kept I ts = [] := by
  simp only [kept, List.filter_eq_nil_iff]
  intro p hp
  simpa using h p hp

end Kept

/-- The observation a state carries once discarded kinds are not told apart. -/
inductive Obs (τ : Type w)
  | reject
  | discard
  | keep (t : τ)
  deriving DecidableEq

namespace Automaton

variable (A : Automaton α σ τ) (I : τ → Prop)

/-- `t ∈ T(q)`: a token still reachable from `q` in `A⁺`. -/
def Tokens (q : σ) (t : τ) : Prop := ∃ v p, A.LiveRun q v p ∧ A.accept p = some t

/-- `A(q)`: `q = q₀` and `q₀` is not re-entrant. -/
def ExactAlt (q : σ) : Prop := q = A.init ∧ ¬ A.ReEntrant

/-- `C(q)`: `τ(q)` is defined, `δ⁺(q₀, b)` is defined and equal to `δ⁺(q, b)`, and `T(q) ⊆ I`. -/
def RelaxedAlt (b : α) (q : σ) : Prop :=
  (∃ t, A.accept q = some t) ∧ (∃ p, A.Live p ∧ A.step A.init b = some p ∧ A.step q b = some p) ∧
    ∀ t, A.Tokens q t → I t

/-- Definition 3: `b` is certified modulo `I` if every `q ∈ Q⁺` with `δ⁺(q, b)` defined satisfies
`A(q)` or `C(q)`. -/
def CertifiedMod (b : α) : Prop :=
  ∀ q, A.Live q → A.LiveDefined q b → A.ExactAlt q ∨ A.RelaxedAlt I b q

/-- The observation at a state: reject when `τ` is undefined there, discard when `τ(q) ∈ I`, keep
otherwise. -/
def obs [DecidablePred I] (q : σ) : Obs τ :=
  match A.accept q with
  | none => .reject
  | some t => if I t then .discard else .keep t

/-- The observation at the state reached from `p` on `z` in `A⁺` completed with a sink: the
observation of the state a run in `A⁺` reaches, and reject when the run leaves `A⁺`. Read for
`p ∈ Q⁺`. -/
def ObsAfter [DecidablePred I] (p : σ) (z : List α) (o : Obs τ) : Prop :=
  (∃ r, A.LiveRun p z r ∧ A.obs I r = o) ∨ ((∀ r, ¬ A.LiveRun p z r) ∧ o = .reject)

/-- `p ≡_I r`: on every `z` the states reached from `p` and from `r` carry the same observation. -/
def EquivMod [DecidablePred I] (p r : σ) : Prop := ∀ z o, A.ObsAfter I p z o ↔ A.ObsAfter I r z o

/-- `C'(q)`: `τ(q) ∈ I`, `δ⁺(q₀, b)` is defined and equivalent to `δ⁺(q, b)`, and `T(δ⁺(q, b)) ⊆ I`.
-/
def CoalescedAlt [DecidablePred I] (b : α) (q : σ) : Prop :=
  (∃ t, A.accept q = some t ∧ I t) ∧
    (∃ p₀ p, A.Live p₀ ∧ A.step A.init b = some p₀ ∧ A.Live p ∧
      A.step q b = some p ∧ A.EquivMod I p₀ p) ∧
    ∀ p, A.step q b = some p → ∀ t, A.Tokens p t → I t

/-- Definition 4: `b` is certified modulo `I` under the coalesced test if every `q ∈ Q⁺` with
`δ⁺(q, b)` defined satisfies `A(q)` or `C'(q)`. -/
def CertifiedCo [DecidablePred I] (b : α) : Prop :=
  ∀ q, A.Live q → A.LiveDefined q b → A.ExactAlt q ∨ A.CoalescedAlt I b q

/-- Definition 5: `b` is safe modulo `I` if for every completely tokenizable `w` and every offset
`0 < c < |w|` holding `b`, both chunks are completely tokenizable and the images under `π_I`
concatenate. -/
def SafeMod [DecidablePred I] (b : α) : Prop :=
  ∀ w, A.Complete w → ∀ c, 0 < c → c < w.length → w[c]? = some b →
    A.Complete (w.take c) ∧ A.Complete (w.drop c) ∧
      kept I (A.tok w) = kept I (A.tok (w.take c)) ++ kept I (A.tok (w.drop c))

end Automaton

end SplitPoints
