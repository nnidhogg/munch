module

public import SplitPoints.Certificate

/-!
# Theorem 2, the characterization

Theorem 2 (Characterization): the test of Definition 2 is necessary as well as sufficient.
-/

@[expose] public section

namespace SplitPoints

namespace Automaton

universe u v w

variable {α : Type u} {σ : Type v} {τ : Type w} {A : Automaton α σ τ}

/-- A nonempty input accepted as a whole scans as one token. -/
theorem tok_single {w : List α} {qa : σ} {t : τ} (hw : w ≠ []) (hrun : A.run A.init w = some qa)
    (hacc : A.accept qa = some t) : A.tok w = [(t, w.length)] := by
  have hl : A.LongestMatch w w.length t :=
    ⟨⟨List.length_pos_iff.2 hw, Nat.le_refl _, qa, by rwa [List.take_length],
      hacc⟩, fun m t' h ↦ h.le_length⟩
  rw [tok_of_longestMatch hl, List.drop_length, tok_nil]

/-- When the scanner emits a single token covering all of `w`, the only token boundaries of `w` are
`0` and `|w|`. -/
theorem boundary_of_tok_single {w : List α} {t : τ} (htok : A.tok w = [(t, w.length)]) {i : ℕ}
    (h : A.Boundary w i) : i = 0 ∨ i = w.length := by
  obtain ⟨k, rfl⟩ := h
  cases k with
  | zero => exact Or.inl (offs_zero w)
  | succ k => exact Or.inr (by simp [offs, htok])

/-- The counterexample of Theorem 2: an accepted input `u b v` with `u` nonempty is completely
tokenizable as one token, and the occurrence of `b` after `u` begins no token. -/
theorem counterexample {u v : List α} {b : α} {q q' qa : σ} {t : τ} (hu : u ≠ [])
    (hrun : A.run A.init u = some q) (hstep : A.step q b = some q') (hv : A.run q' v = some qa)
    (hacc : A.accept qa = some t) :
    A.tok (u ++ b :: v) = [(t, (u ++ b :: v).length)] ∧ A.Complete (u ++ b :: v) ∧
      (u ++ b :: v)[u.length]? = some b ∧ ¬ A.Boundary (u ++ b :: v) u.length := by
  have htok : A.tok (u ++ b :: v) = [(t, (u ++ b :: v).length)] :=
    tok_single (by simp)
      (A.run_append_eq_some.2 ⟨q, hrun, A.run_cons_eq_some.2 ⟨q', hstep, hv⟩⟩) hacc
  refine ⟨htok, by simp [Complete, con, htok], by simp, fun hb ↦ ?_⟩
  have hpos : 0 < u.length := List.length_pos_iff.2 hu
  rcases boundary_of_tok_single htok hb with h | h
  · omega
  · simp at h

/-- A symbol the test rejects occurs off a boundary in some completely tokenizable input. -/
theorem exists_counterexample_of_not_certified {b : α} (h : ¬ A.Certified b) :
    ∃ w i, A.Complete w ∧ w[i]? = some b ∧ ¬ A.Boundary w i := by
  rw [Certified, not_and_or] at h
  rcases h with h | h
  · push Not at h
    obtain ⟨q, hq, ⟨q', hstep, hq'⟩, hne⟩ := h
    obtain ⟨u, hu⟩ := hq.1
    obtain ⟨v, qa, hv, t, hacc⟩ := hq'.2
    have hune : u ≠ [] := by
      rintro rfl
      exact hne (Option.some.inj hu).symm
    obtain ⟨_, hc, hat, hnb⟩ := counterexample hune hu hstep hv hacc
    exact ⟨_, _, hc, hat, hnb⟩
  · push Not at h
    obtain ⟨⟨q', hstep, hq'⟩, u, hune, hu⟩ := h
    obtain ⟨v, qa, hv, t, hacc⟩ := hq'.2
    obtain ⟨_, hc, hat, hnb⟩ := counterexample hune hu.run hstep hv hacc
    exact ⟨_, _, hc, hat, hnb⟩

/-- Theorem 2 (Characterization). The standing assumption `q₀ ∈ Q⁺` is not needed: without it `Q⁺`
is empty, every symbol is certified, and only the empty input is completely tokenizable. -/
theorem certified_iff {b : α} :
    A.Certified b ↔ ∀ w, A.Complete w → ∀ i, w[i]? = some b → A.Boundary w i := by
  constructor
  · intro hb w hw i hwi
    exact hb.boundary hw hwi
  · intro h
    by_contra hb
    obtain ⟨w, i, hw, hwi, hnb⟩ := exists_counterexample_of_not_certified hb
    exact hnb (h w hw i hwi)

/-- The remark after Corollary 2: a useful `b` occurs in a completely tokenizable input `b v` that
scans as one token. -/
theorem LiveDefined.exists_single_token {b : α} (h : A.LiveDefined A.init b) :
    ∃ v t, A.tok (b :: v) = [(t, (b :: v).length)] ∧ A.Complete (b :: v) := by
  obtain ⟨q', hstep, hq'⟩ := h
  obtain ⟨v, qa, hv, t, hacc⟩ := hq'.2
  have htok : A.tok (b :: v) = [(t, (b :: v).length)] :=
    tok_single (by simp) (A.run_cons_eq_some.2 ⟨q', hstep, hv⟩) hacc
  exact ⟨v, t, htok, by simp [Complete, con, htok]⟩

/-- Without the standing assumption `q₀ ∈ Q⁺` the token set accepts nothing: no input has an
accepting position, no token is emitted, and the initial state consumes no symbol live. -/
theorem accepts_nothing_of_not_live (h : ¬ A.Live A.init) :
    (∀ w n t, ¬ A.Match w n t) ∧ (∀ w, A.tok w = []) ∧ ∀ b, ¬ A.LiveDefined A.init b := by
  have hm : ∀ w n t, ¬ A.Match w n t := by
    rintro w n t ⟨_, _, qa, hrun, hacc⟩
    exact h ⟨A.reachable_init, _, qa, hrun, t, hacc⟩
  exact ⟨hm, fun w ↦ tok_of_no_match (hm w), fun b hd ↦ h hd.live_init⟩

end Automaton

end SplitPoints
