module

public import SplitWindows.Factorization

/-!
# Length one and Corollary 3

Section 7.1 and Corollary 3: at length one the model is the shipped predicate of the split-points
paper, and a byte that occurs and that the model refuses is not a certified split window.
-/

@[expose] public section

namespace SplitPoints

namespace Automaton

universe u v w

variable {α : Type u} {σ : Type v} {τ : Type w} (A : Automaton α σ τ)

/-- The predicate `is_split_point(b)` of Section 7.1: `b` is useful, no live state other than `q₀`
has a `b`-transition into a live state, and `q₀` is not re-entrant. -/
def IsSplitPoint (b : α) : Prop :=
  A.LiveDefined A.init b ∧ (∀ q, A.Live q → A.LiveDefined q b → q = A.init) ∧ ¬ A.ReEntrant

variable {A}

/-- The predicate is the split-points certificate with the vacuous case withheld. -/
theorem isSplitPoint_iff {b : α} : A.IsSplitPoint b ↔ A.Certified b ∧ A.LiveDefined A.init b := by
  constructor
  · rintro ⟨hu, hall, hre⟩
    exact ⟨⟨hall, fun _ ↦ hre⟩, hu⟩
  · rintro ⟨⟨hall, hre⟩, hu⟩
    exact ⟨hu, hall, hre hu⟩

/-- Theorem 7 (Specialization): the model certifies `(b, 0)` if and only if `is_split_point(b)`
holds. -/
theorem modelCertifies_singleton {b : α} : A.ModelCertifies [b] 0 ↔ A.IsSplitPoint b := by
  constructor
  · rintro ⟨⟨⟨q, ω⟩, hmem⟩, -, hall⟩
    have hω : ω = some 0 := hall _ hmem
    subst hω
    obtain ⟨-, hrun, -⟩ := mem_cloud_some.1 hmem
    obtain ⟨hstep, hlq⟩ := liveRun_singleton.1 hrun
    have hu : A.LiveDefined A.init b := ⟨q, hstep, hlq⟩
    refine ⟨hu, fun p hp ⟨p', hstep', hlp'⟩ ↦ ?_, fun hre ↦ ?_⟩
    · by_contra hne
      have hmem' : (p', none) ∈ A.cloud [b] :=
        mem_cloud_none.2 ⟨p, hp, liveRun_singleton.2 ⟨hstep', hlp'⟩, fun _ h ↦ absurd h hne⟩
      cases hall _ hmem'
    · have hmem' : (q, none) ∈ A.cloud [b] :=
        mem_cloud_none.2 ⟨A.init, hu.live_init, hrun, fun _ _ ↦ hre⟩
      cases hall _ hmem'
  · rintro ⟨⟨q, hstep, hlq⟩, hall, hre⟩
    refine ⟨⟨(q, some 0),
      mem_cloud_some.2 ⟨by simp, liveRun_singleton.2 ⟨hstep, hlq⟩, gate_cloud₀ hlq⟩⟩,
      by simp, ?_⟩
    rintro ⟨p, ω⟩ hmem
    cases ω with
    | none =>
      obtain ⟨p0, hp0, hrun, hre'⟩ := mem_cloud_none.1 hmem
      obtain ⟨hstep', hlp⟩ := liveRun_singleton.1 hrun
      exact absurd (hre' (by simp) (hall p0 hp0 ⟨p, hstep', hlp⟩)) hre
    | some o =>
      have ho := origin_lt_of_mem_cloud hmem
      simp only [List.length_singleton, Nat.lt_one_iff] at ho
      rw [ho]

/-- An offset of an input splits the input around its byte. -/
theorem eq_append_of_getElem? {w : List α} {i : ℕ} {b : α} (h : w[i]? = some b) :
    w = w.take i ++ [b] ++ w.drop (i + 1) ∧ (w.take i).length = i := by
  obtain ⟨hi, hb⟩ := List.getElem?_eq_some_iff.1 h
  refine ⟨?_, by rw [List.length_take]; omega⟩
  rw [List.append_assoc, List.singleton_append, ← hb,
    ← List.drop_eq_getElem_cons hi, List.take_append_drop]

/-- A one-byte certified split window is a certified split symbol of the split-points paper. -/
theorem CertifiedWindow.certified {b : α} (h : A.CertifiedWindow [b] 0) : A.Certified b := by
  refine certified_iff.2 fun w hw i hwi ↦ ?_
  obtain ⟨heq, hlen⟩ := eq_append_of_getElem? hwi
  have hcov := h.2 (w.take i) (w.drop (i + 1)) (heq ▸ hw)
  rw [← heq, hlen] at hcov
  exact hcov.boundary

/-- Corollary 3 (Non-vacuous strictness begins at length two): if `b` occurs in some completely
tokenizable input and the model refuses `(b, 0)`, then `(b, 0)` is not a certified split window. -/
theorem not_certifiedWindow_of_refused {b : α} (hocc : A.Occurs [b])
    (h : ¬ A.ModelCertifies [b] 0) :
    ¬ A.CertifiedWindow [b] 0 := by
  intro hcw
  have hb : A.Certified b := hcw.certified
  apply h
  rw [modelCertifies_singleton, isSplitPoint_iff]
  refine ⟨hb, hb.not_vacuous_iff.1 fun hv ↦ ?_⟩
  obtain ⟨u, v, hx⟩ := hocc
  exact hv.not_mem hx (by simp)

/-- The occurrence hypothesis of Corollary 3 is necessary: a byte that no completely tokenizable
input contains is a certified split window by vacuity, and the model refuses it. -/
theorem vacuous_byte {b : α} (h : ¬ A.Occurs [b]) :
    A.CertifiedWindow [b] 0 ∧ ¬ A.ModelCertifies [b] 0 := by
  refine ⟨⟨by simp, fun u v hx ↦ absurd ⟨u, v, hx⟩ h⟩, fun hm ↦ h ?_⟩
  obtain ⟨⟨q, hstep, hlq⟩, -, -⟩ := modelCertifies_singleton.1 hm
  obtain ⟨v, t, -, hc⟩ := LiveDefined.exists_single_token ⟨q, hstep, hlq⟩
  exact ⟨[], v, by simpa using hc⟩

end Automaton

end SplitPoints
