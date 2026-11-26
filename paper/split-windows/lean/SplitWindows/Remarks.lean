module

public import SplitWindows.Chosen
public import SplitWindows.Profile

/-!
# The unnumbered remarks and Remark 1

The unnumbered remarks of Sections 6.2, 7.1 and 11 and Remark 1: the state `U(∅)` of the
chosen-origin automaton, the determinization of that automaton, the two quantifier readings of the
length-one predicate, the uniqueness of a certified origin, the gap after the window as a
certificate one byte later, and monotone extension for forced and crossed gaps.
-/

@[expose] public section

namespace SplitPoints

namespace Automaton

open ChosenState

universe u v w

variable {α : Type u} {σ : Type v} {τ : Type w} {A : Automaton α σ τ}

/-! ### The state `U(∅)` -/

/-- The live image of the empty set is empty. -/
theorem liveImage_empty (b : α) : A.liveImage ∅ b = ∅ := by
  ext q
  simp [liveImage]

/-- The empty support gives the fresh origin no birth place. -/
theorem birth_empty (b : α) : A.birth ∅ b = ∅ := by
  ext q
  simp [birth]

/-- `U(∅)` has no successor. -/
theorem not_chosenStep_U_empty (b : α) (t : ChosenState σ) : ¬ A.ChosenStep (U ∅) b t := by
  cases t with
  | U S' =>
    rintro (⟨-, h, -⟩ | ⟨r, hr, -⟩)
    · rw [liveImage_empty] at h
      exact Set.not_nonempty_empty h
    · rw [birth_empty] at hr
      exact hr
  | V S' q' =>
    rintro ⟨h, -⟩
    rw [birth_empty] at h
    exact h

/-- No transition enters `U(∅)`. -/
theorem not_chosenStep_to_U_empty (s : ChosenState σ) (b : α) : ¬ A.ChosenStep s b (U ∅) := by
  cases s with
  | U S =>
    rintro (⟨-, h, he⟩ | ⟨r, -, he⟩)
    · rw [← he] at h
      exact Set.not_nonempty_empty h
    · have : r ∈ A.liveImage S b ∪ {r} := Or.inr rfl
      rw [← he] at this
      exact this
  | V S q => exact fun h ↦ h

/-- A run from `U(∅)` reads nothing, so `U(∅)` accepts nothing. -/
theorem ChosenRun.of_U_empty {W : List α} {ts : List (ChosenState σ)} {t : ChosenState σ}
    (h : A.ChosenRun (U ∅) W ts t) : W = [] ∧ ts = [] ∧ t = U ∅ := by
  cases W with
  | nil => exact ⟨rfl, h.1, h.2⟩
  | cons b z =>
    obtain ⟨s', -, hs, -⟩ := h
    exact absurd hs (not_chosenStep_U_empty b s')

/-- A run that ends in `U(∅)` reads nothing and starts there. -/
theorem ChosenRun.to_U_empty {s : ChosenState σ} {W : List α} {ts : List (ChosenState σ)}
    (h : A.ChosenRun s W ts (U ∅)) : W = [] ∧ ts = [] ∧ s = U ∅ := by
  induction W generalizing s ts with
  | nil => exact ⟨rfl, h.1, h.2.symm⟩
  | cons b z ih =>
    obtain ⟨s', ts', hs, -, hr⟩ := h
    obtain ⟨-, -, rfl⟩ := ih hr
    exact absurd hs (not_chosenStep_to_U_empty s b)

/-- The initial state is `U(∅)` exactly when the token set has no live state. -/
theorem chosenInit_eq_U_empty : A.chosenInit = U ∅ ↔ ∀ q, ¬ A.Live q := by
  rw [chosenInit, U.injEq, Set.eq_empty_iff_forall_notMem]
  rfl

/-- `U(∅)` is reached only as the initial state of a token set with no live state. -/
theorem chosenRun_init_U_empty {W : List α} {ts : List (ChosenState σ)} :
    A.ChosenRun A.chosenInit W ts (U ∅) ↔ W = [] ∧ ts = [] ∧ ∀ q, ¬ A.Live q := by
  constructor
  · intro h
    obtain ⟨hW, hts, hs⟩ := h.to_U_empty
    exact ⟨hW, hts, chosenInit_eq_U_empty.1 hs⟩
  · rintro ⟨rfl, rfl, h⟩
    exact ⟨rfl, (chosenInit_eq_U_empty.2 h).symm⟩

/-! ### Remark 1: the states a word reaches -/

/-- The run that follows an origin exists for as long as the origin is alone at its state at the
end. -/
theorem exists_chosenRun_V_to {o : ℕ} {u z : List α} {q qf : σ} (hq : (q, some o) ∈ A.cloud u)
    (hf : (qf, some o) ∈ A.cloud (u ++ z)) (hn : qf ∉ rest (A.cloud (u ++ z)) o) :
    ∃ ts, A.ChosenRun (V (rest (A.cloud u) o) q) z ts (V (rest (A.cloud (u ++ z)) o) qf) := by
  induction z generalizing u q with
  | nil =>
    rw [List.append_nil] at hf ⊢
    obtain rfl := single_occupancy hq hf
    exact ⟨[], rfl, rfl⟩
  | cons b z ih =>
    rw [List.append_cons] at hf hn ⊢
    have ho : o < u.length := origin_lt_of_mem_cloud hq
    obtain ⟨-, hrun, -⟩ := mem_cloud_some.1 hf
    rw [List.append_assoc, List.drop_append_of_le_length (Nat.le_of_lt ho)] at hrun
    obtain ⟨q₁, h₁, q', hs, hl, hz⟩ := liveRun_append_iff.1 hrun
    have hqq : q₁ = q := Option.some.inj (h₁.run.symm.trans (mem_cloud_some.1 hq).2.1.run)
    subst hqq
    obtain ⟨hq', hT⟩ := cloud_follow hq hs hl
    have hnT : q' ∉ rest (A.cloud (u ++ [b])) o := by
      rintro ⟨ω, hω, hmem⟩
      exact hn ⟨ω, hω, mem_cloud_append (by simp) hmem hz⟩
    obtain ⟨ts, hr⟩ := ih hq' hf hn
    refine ⟨_ :: ts, _, ts, ?_, rfl, hr⟩
    exact ⟨hs, hl, by rw [← hT]; exact hnT, hT⟩

/-- The run that declines every birth survives for as long as the cloud is non-empty. -/
theorem exists_chosenRun_U_to {u z : List α} (hne : (A.cloud (u ++ z)).Nonempty) :
    ∃ ts, A.ChosenRun (U (occ (A.cloud u))) z ts (U (occ (A.cloud (u ++ z)))) := by
  induction z generalizing u with
  | nil =>
    rw [List.append_nil]
    exact ⟨[], rfl, rfl⟩
  | cons b z ih =>
    rw [List.append_cons] at hne ⊢
    have hocc : occ (A.cloud (u ++ [b])) =
      A.liveImage (occ (A.cloud u)) b ∪ A.birth (occ (A.cloud u)) b := by
      rw [cloud_snoc, occ_cloudStep]
    obtain ⟨ts, hr⟩ := ih hne
    refine ⟨_ :: ts, _, ts, ?_, rfl, hr⟩
    change (_ ∧ _ ∧ _) ∨ ∃ r ∈ _, _ = _
    rw [hocc]
    by_cases hb : A.birth (occ (A.cloud u)) b = ∅
    · have hne' : (A.cloud (u ++ [b])).Nonempty := cloud_nonempty_of_append hne
      rw [nonempty_iff_occ, hocc, hb, Set.union_empty] at hne'
      exact Or.inl ⟨hb, hne', by rw [hb, Set.union_empty]⟩
    · obtain ⟨r, hr⟩ := Set.nonempty_iff_ne_empty.2 hb
      exact Or.inr ⟨r, hr, by rw [birth_eq_singleton hr]⟩

/-- The run that declines every birth before `o` and chooses `o` exists when `o` is alone at its
state at the end. -/
theorem exists_chosenRun_U_to_V {o : ℕ} {u z : List α} {qf : σ} (hu : u.length ≤ o)
    (hf : (qf, some o) ∈ A.cloud (u ++ z)) (hn : qf ∉ rest (A.cloud (u ++ z)) o) :
    ∃ ts, A.ChosenRun (U (occ (A.cloud u))) z ts (V (rest (A.cloud (u ++ z)) o) qf) := by
  induction z generalizing u with
  | nil =>
    have := origin_lt_of_mem_cloud hf
    rw [List.append_nil] at this
    omega
  | cons b z ih =>
    rw [List.append_cons] at hf hn ⊢
    have hocc : occ (A.cloud (u ++ [b])) =
      A.liveImage (occ (A.cloud u)) b ∪ A.birth (occ (A.cloud u)) b := by
      rw [cloud_snoc, occ_cloudStep]
    rcases Nat.lt_or_ge u.length o with hlt | hge
    · obtain ⟨ts, hr⟩ := ih (u := u ++ [b]) (by simp; omega) hf hn
      refine ⟨_ :: ts, _, ts, ?_, rfl, hr⟩
      change (_ ∧ _ ∧ _) ∨ ∃ r ∈ _, _ = _
      rw [hocc]
      by_cases hb : A.birth (occ (A.cloud u)) b = ∅
      · have hne : (A.cloud (u ++ [b])).Nonempty := cloud_nonempty_of_append ⟨_, hf⟩
        rw [nonempty_iff_occ, hocc, hb, Set.union_empty] at hne
        exact Or.inl ⟨hb, hne, by rw [hb, Set.union_empty]⟩
      · obtain ⟨r, hr⟩ := Set.nonempty_iff_ne_empty.2 hb
        exact Or.inr ⟨r, hr, by rw [birth_eq_singleton hr]⟩
    · have ho : o = u.length := Nat.le_antisymm hge hu
      subst ho
      obtain ⟨-, hrun, hg⟩ := mem_cloud_some.1 hf
      rw [List.append_assoc, List.drop_left] at hrun
      rw [List.append_assoc, List.take_left] at hg
      obtain ⟨r, hs, hl, hz⟩ := hrun
      have hb : r ∈ A.birth (occ (A.cloud u)) b := ⟨hl, hs, Or.inr (gate_iff.1 hg)⟩
      obtain ⟨hq', hrest⟩ := cloud_birth hb
      have hnr : r ∉ rest (A.cloud (u ++ [b])) u.length := by
        rintro ⟨ω, hω, hmem⟩
        exact hn ⟨ω, hω, mem_cloud_append (by simp) hmem hz⟩
      obtain ⟨ts, hr⟩ := exists_chosenRun_V_to hq' hf hn
      refine ⟨_ :: ts, _, ts, ?_, rfl, hr⟩
      exact ⟨hb, by rw [← hrest]; exact hnr, hrest⟩

/-- Remark 1: after a word whose cloud is non-empty, the states the chosen-origin automaton reaches
are the state `U` of the support, where the run that chose nothing survives, and `V` of the rest of
the support beside `q`, for every single state `q`. -/
theorem chosenReached_eq {W : List α} (hne : (A.cloud W).Nonempty) :
    {t | ∃ ts, A.ChosenRun A.chosenInit W ts t} =
      insert (U (occ (A.cloud W)))
        {t | ∃ q ∈ singleSet (A.cloud W), t = V (occ (A.cloud W) \ {q}) q} := by
  have hinit : A.chosenInit = U (occ (A.cloud [])) := by rw [occ_cloud_nil]; rfl
  ext t
  constructor
  · rintro ⟨ts, h⟩
    rw [hinit] at h
    rcases h.of_U with ⟨-, ht⟩ | ⟨o, q', -, -, -, ht, hq, hn⟩
    · exact Or.inl (by simpa using ht)
    · rw [List.nil_append] at ht hq hn
      refine Or.inr ⟨q', ⟨o, fun ω ↦ ⟨fun hω ↦ ?_, fun hω ↦ hω ▸ hq⟩⟩, ?_⟩
      · by_contra hne'
        exact hn ⟨ω, hne', hω⟩
      · rw [ht, occ_eq_insert_rest (aligned_cloud W) hq, Set.insert_sdiff_of_mem _ rfl,
          Set.sdiff_singleton_eq_self hn]
  · rintro (rfl | ⟨q, ⟨o, ho⟩, rfl⟩)
    · rw [hinit]
      simpa using exists_chosenRun_U_to (A := A) (u := []) (z := W) (by simpa using hne)
    · have hf : (q, some o) ∈ A.cloud W := (ho _).2 rfl
      have hn : q ∉ rest (A.cloud W) o := by
        rintro ⟨ω, hω, hm⟩
        exact hω ((ho ω).1 hm)
      rw [hinit, occ_eq_insert_rest (aligned_cloud W) hf, Set.insert_sdiff_of_mem _ rfl,
        Set.sdiff_singleton_eq_self hn]
      simpa using exists_chosenRun_U_to_V (A := A) (u := []) (z := W)
        (Nat.zero_le o) (by simpa using hf)
        (by simpa using hn)

/-- Remark 1: a non-empty word that empties the cloud leaves no run alive. -/
theorem not_chosenRun_of_cloud_empty {W : List α} (hW : W ≠ []) (h : A.cloud W = ∅)
    (ts : List (ChosenState σ)) (t : ChosenState σ) :
    ¬ A.ChosenRun A.chosenInit W ts t := by
  have hinit : A.chosenInit = U (occ (A.cloud [])) := by rw [occ_cloud_nil]; rfl
  intro hr
  rw [hinit] at hr
  rcases hr.of_U with ⟨-, ht⟩ | ⟨o, q', -, -, -, -, hq, -⟩
  · rw [List.nil_append, h] at ht
    have hocc : occ (∅ : Set (σ × Option ℕ)) = ∅ := by
      ext q
      simp [occ]
    rw [ht, hocc] at hr
    exact hW hr.to_U_empty.1
  · rw [List.nil_append, h] at hq
    exact hq

/-! ### Section 7.1: the two quantifier readings -/

/-- A transition into a live state leaves a co-accessible state, so a reachable source of one is
live. -/
theorem live_of_step_live {q q' : σ} {b : α} (hq : A.Reachable q) (h : A.step q b = some q')
    (hl : A.Live q') :
    A.Live q :=
  ⟨hq, hl.2.of_step h⟩

/-- "Reachable state with a live-target `b`-transition" and "live state with a live-target
`b`-transition" name the same states. -/
theorem reachable_liveDefined_iff {q : σ} {b : α} :
    A.Reachable q ∧ A.LiveDefined q b ↔ A.Live q ∧ A.LiveDefined q b := by
  constructor
  · rintro ⟨hq, q', hs, hl⟩
    exact ⟨live_of_step_live hq hs hl, q', hs, hl⟩
  · rintro ⟨hq, h⟩
    exact ⟨hq.1, h⟩

/-! ### Section 11: the remarks around Proposition 2 and Lemma 8 -/

/-- An occurring window has at most one certified origin. -/
theorem CertifiedWindow.origin_unique {W : List α} {o o' : ℕ} (hocc : A.Occurs W)
    (h : A.CertifiedWindow W o) (h' : A.CertifiedWindow W o') :
    o = o' := by
  obtain ⟨u, v, hx⟩ := hocc
  have := (h.2 u v hx).unique (h'.2 u v hx)
  omega

/-- The gap after the window is forced exactly when, for every byte `c`, the window followed by `c`
is certified at the origin `|W|`, one byte later. -/
theorem forced_length_iff {W : List α} :
    A.Forced W W.length ↔ ∀ c, A.CertifiedWindow (W ++ [c]) W.length := by
  constructor
  · intro h c
    refine ⟨by simp, fun u v hx ↦ ?_⟩
    have hb := h u (c :: v) (by simpa [List.append_assoc] using hx)
    have hb' : A.Boundary (u ++ (W ++ [c]) ++ v) (u.length + W.length) := by
      simpa [List.append_assoc] using hb
    rcases (boundary_iff_begins hx).1 hb' with hc | hc
    · simpa using hc
    · simp at hc
  · intro h u v hx
    cases v with
    | nil =>
      refine (boundary_iff_begins hx).2 (Or.inr ?_)
      simp
    | cons c v =>
      have hx' : A.Complete (u ++ (W ++ [c]) ++ v) := by simpa [List.append_assoc] using hx
      have := ((h c).2 u v hx').boundary
      simpa [List.append_assoc] using this

/-- Extension is monotone: a crossed gap stays crossed in every window that extends the window to
the right. -/
theorem Crossed.append_right {W : List α} {g : ℕ} (h : A.Crossed W g) (Z : List α) :
    A.Crossed (W ++ Z) g := by
  intro u v hx
  have := h u (Z ++ v) (by simpa [List.append_assoc] using hx)
  simpa [List.append_assoc] using this

/-- Extension is monotone: a crossed gap stays crossed, shifted, in every window that extends the
window to the left. -/
theorem Crossed.append_left {W : List α} {g : ℕ} (h : A.Crossed W g) (P : List α) :
    A.Crossed (P ++ W) (P.length + g) := by
  intro u v hx
  have := h (u ++ P) v (by simpa [List.append_assoc] using hx)
  simpa [List.append_assoc, Nat.add_assoc] using this

end Automaton

end SplitPoints
