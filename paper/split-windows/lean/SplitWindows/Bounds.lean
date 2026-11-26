module

public import Mathlib.Data.Set.Card
public import SplitWindows.Factorization

/-!
# The length bounds of Theorem 8

The length bounds of Theorem 8. With `n` live states, a live run can be shortened below `n` bytes by
cutting the loop between two visits of one state, so every live state is reached by a short word and
completed by a short one, and every pair of the cloud is realized by an occurrence `u W v` of the
window with `|u| ≤ n` and `|v| ≤ n - 1`. The left context of an in-window origin comes from an
earlier pair, so the bounds are carried through the induction that reads the cloud as factorization
histories.
-/

@[expose] public section

namespace SplitPoints

namespace Automaton

universe u v w

variable {α : Type u} {σ : Type v} {τ : Type w} (A : Automaton α σ τ)

/-- `n = |Q⁺|`, the number of live states. It is read under the hypothesis that the live states are
finite. -/
noncomputable def liveCard : ℕ := {q | A.Live q}.ncard

/-- The occurrence `u W v` realizes the pair `p`: it has a factorization into words of `X` whose
factor covering the last byte of the window gives `p`, as in the definition of `F(W)`. -/
def RealizedBy (W : List α) (p : σ × Option ℕ) (u v : List α) : Prop :=
  ∃ (pre : List (List α)) (f : List α) (post : List (List α)),
    (∀ g ∈ pre ++ f :: post, A.Word g) ∧ (pre ++ f :: post).flatten = u ++ W ++ v ∧
      pre.flatten.length ≤ u.length + W.length - 1 ∧
        u.length + W.length - 1 < pre.flatten.length + f.length ∧
      A.run A.init ((u ++ W).drop pre.flatten.length) = some p.1 ∧
      p.2 = if pre.flatten.length < u.length then none else some (pre.flatten.length - u.length)

/-- The two shapes of `FactorHist` with the contexts bounded: the left context, which is the part of
the covering factor before the window in the first shape and the word before the window in the
second, has at most `N` bytes, and the right context, the rest of the covering factor, has at most
`M`. -/
def FactorHistLe (N M : ℕ) (W : List α) : Set (σ × Option ℕ) :=
  {p | (p.2 = none ∧ ∃ a c : List α, a ≠ [] ∧ a.length ≤ N ∧ c.length ≤ M ∧ A.Word (a ++ W ++ c) ∧
          A.run A.init (a ++ W) = some p.1) ∨
        ∃ (o : ℕ) (pre : List (List α)) (u c : List α), u.length ≤ N ∧
          c.length ≤ M ∧ p.2 = some o ∧ o < W.length ∧
          (∀ g ∈ pre, A.Word g) ∧ pre.flatten = u ++ W.take o ∧ A.Word (W.drop o ++ c) ∧
          A.run A.init (W.drop o) = some p.1}

variable {A}

/-- `F(W)` is the set of the pairs realized by some occurrence of the window. -/
theorem inF_iff_exists_realizedBy {W : List α} {p : σ × Option ℕ} :
    A.InF W p ↔ ∃ u v, A.RealizedBy W p u v :=
  Iff.rfl

/-! ### Shortest runs -/

/-- A live run that visits a state twice can be shortened: the loop between the two visits is cut.
-/
theorem LiveRun.cut {p q : σ} {u : List α} {i j : ℕ} (h : A.LiveRun p u q) (hij : i < j)
    (hj : j ≤ u.length) (he : A.run p (u.take i) = A.run p (u.take j)) :
    ∃ u', A.LiveRun p u' q ∧ u'.length < u.length := by
  have hi := h
  have hj' := h
  rw [← List.take_append_drop i u] at hi
  rw [← List.take_append_drop j u] at hj'
  obtain ⟨r, hr, -⟩ := liveRun_append_iff.1 hi
  obtain ⟨r', hr', hrest⟩ := liveRun_append_iff.1 hj'
  rw [hr.run, hr'.run] at he
  rw [← Option.some.inj he] at hrest
  refine ⟨u.take i ++ u.drop j, hr.append hrest, ?_⟩
  rw [List.length_append, List.length_take, List.length_drop]
  omega

/-- Pigeonhole on the states of a live run: between two live states, a live run exists with fewer
bytes than there are live states. -/
theorem LiveRun.exists_length_lt (hfin : {q | A.Live q}.Finite) {p q : σ} {u : List α}
    (hp : A.Live p) (h : A.LiveRun p u q) :
    ∃ u', A.LiveRun p u' q ∧ u'.length < A.liveCard := by
  induction hn : u.length using Nat.strongRecOn generalizing u with
  | ind m ih =>
    by_cases hlt : u.length < A.liveCard
    · exact ⟨u, h, hlt⟩
    · have hshort : ∃ u', A.LiveRun p u' q ∧ u'.length < u.length := by
        have hmaps : ∀ i ∈ Finset.range (u.length + 1),
            A.run p (u.take i) ∈ hfin.toFinset.map ⟨some, Option.some_injective σ⟩ := by
          intro i _
          have hi := h
          rw [← List.take_append_drop i u] at hi
          obtain ⟨r, hr, -⟩ := liveRun_append_iff.1 hi
          rw [hr.run]
          exact Finset.mem_map.2 ⟨r, hfin.mem_toFinset.2 (hr.live_end hp), rfl⟩
        have hcard : (hfin.toFinset.map ⟨some, Option.some_injective σ⟩).card <
            (Finset.range (u.length + 1)).card := by
          rw [Finset.card_map, Finset.card_range, ← Set.ncard_eq_toFinset_card _ hfin]
          exact Nat.lt_succ_of_le (Nat.le_of_not_lt hlt)
        obtain ⟨i, hi, j, hj, hne, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
        rw [Finset.mem_range] at hi hj
        rcases Nat.lt_or_gt_of_ne hne with hij | hji
        · exact h.cut hij (by omega) he
        · exact h.cut hji (by omega) he.symm
      obtain ⟨u', hu', hlen⟩ := hshort
      exact ih u'.length (by omega) hu' rfl

/-- A shortest word to a live state: every live state other than `q₀` is reached from `q₀` by a
non-empty word of fewer bytes than there are live states. -/
theorem Live.exists_run_lt (hfin : {q | A.Live q}.Finite) {p : σ} (hp : A.Live p)
    (hne : p ≠ A.init) :
    ∃ a, a ≠ [] ∧ a.length < A.liveCard ∧ A.run A.init a = some p := by
  obtain ⟨u, hu⟩ := hp.exists_liveRun
  obtain ⟨a, ha, hlen⟩ := hu.exists_length_lt hfin hp.init
  refine ⟨a, ?_, hlen, ha.run⟩
  rintro rfl
  exact hne (Eq.symm ha)

/-- A shortest return: a re-entrant `q₀` is reached from itself by a non-empty word of at most as
many bytes as there are live states. -/
theorem ReEntrant.exists_run_le (hfin : {q | A.Live q}.Finite) (hre : A.ReEntrant) :
    ∃ a, a ≠ [] ∧ a.length ≤ A.liveCard ∧ A.run A.init a = some A.init := by
  obtain ⟨u, hu, hrun⟩ := hre
  cases u with
  | nil => exact absurd rfl hu
  | cons b u =>
    obtain ⟨r, hr, hl, hru⟩ := hrun
    obtain ⟨u', hu', hlen⟩ := hru.exists_length_lt hfin hl
    exact ⟨b :: u', List.cons_ne_nil _ _, Nat.succ_le_of_lt hlen,
      A.run_cons_eq_some.2 ⟨r, hr, hu'.run⟩⟩

/-- A shortest accepting completion: every live state reaches an accepting state by a word of fewer
bytes than there are live states. -/
theorem Live.exists_completion_lt (hfin : {q | A.Live q}.Finite) {q : σ} (hq : A.Live q) :
    ∃ c qa, c.length < A.liveCard ∧ A.run q c = some qa ∧ A.Accepting qa := by
  obtain ⟨v, qa, hv, hacc⟩ := hq.2
  obtain ⟨c, hc, hlen⟩ := (liveRun_of_run hq.1 hv hacc.coAcc).exists_length_lt hfin hq
  exact ⟨c, qa, hlen, hc.run, hacc⟩

/-! ### The bounded histories -/

/-- Every pair of the bounded history `FactorHistLe N M W` is a pair of `FactorHist W`. -/
theorem factorHistLe_subset_factorHist {N M : ℕ} (W : List α) :
    A.FactorHistLe N M W ⊆ A.FactorHist W := by
  rintro p (⟨hω, a, c, ha, -, -, h⟩ | ⟨o, pre, u, c, -, -, h⟩)
  · exact Or.inl ⟨hω, a, c, ha, h⟩
  · exact Or.inr ⟨o, pre, u, c, h⟩

/-- Every pair of the cloud is the history of a factorization with bounded contexts, given a bound
`N` on a non-empty word that reaches a pre-window state and a bound `M` on an accepting completion.
The induction is that of `cloud_subset_factorHist`: the left context of an in-window origin is the
one of the earlier pair whose acceptance opened the gate, and is never changed. -/
theorem cloud_subset_factorHistLe {N M : ℕ}
    (hu : ∀ p, A.Live p → (p = A.init → A.ReEntrant) →
      ∃ a, a ≠ [] ∧ a.length ≤ N ∧ A.run A.init a = some p)
    (hv : ∀ q, A.Live q → ∃ c qa, c.length ≤ M ∧ A.run q c = some qa ∧ A.Accepting qa) (W : List α)
    (hW : W ≠ []) :
    A.cloud W ⊆ A.FactorHistLe N M W := by
  induction hn : W.length using Nat.strongRecOn generalizing W with
  | ind n ih =>
    rintro ⟨q, ω⟩ hmem
    obtain ⟨c, qa, hclen, hc, hacc⟩ := hv q (live_of_mem_cloud hmem)
    cases ω with
    | none =>
      obtain ⟨p0, hp0, hrun, hre⟩ := mem_cloud_none.1 hmem
      obtain ⟨a, ha, halen, harun⟩ := hu p0 hp0 (hre hW)
      have haW : A.run A.init (a ++ W) = some q := A.run_append_eq_some.2 ⟨p0, harun, hrun.run⟩
      exact Or.inl
        ⟨rfl, a, c, ha, halen, hclen,
        ⟨by simp [ha], qa, A.run_append_eq_some.2 ⟨q, haW, hc⟩, hacc⟩, haW⟩
    | some o =>
      obtain ⟨ho, hrun, ⟨q', ω'⟩, hmem', hacc'⟩ := mem_cloud_some.1 hmem
      have hword : A.Word (W.drop o ++ c) := by
        refine ⟨?_, qa, A.run_append_eq_some.2 ⟨q, hrun.run, hc⟩, hacc⟩
        intro h
        have := congrArg List.length h
        simp at this
        omega
      by_cases ho0 : o = 0
      · subst ho0
        exact Or.inr
          ⟨0, [], [], c, Nat.zero_le _, hclen, rfl, ho, by simp, by simp, hword, hrun.run⟩
      · have hVlen : (W.take o).length = o := by rw [List.length_take]; omega
        have hVne : W.take o ≠ [] := by
          intro h
          rw [h] at hVlen
          exact ho0 hVlen.symm
        rcases ih o (by omega) (W.take o) hVne hVlen hmem' with
          ⟨-, a, c', ha, halen, -, -, hrun'⟩ |
            ⟨o', pre', u', c', hulen, -, -, ho', hpre', hflat', -, hrun'⟩
        · exact Or.inr ⟨o, [a ++ W.take o], a, c, halen, hclen, rfl, ho,
            by simpa using Word.of_run (by simp [ha]) hrun' hacc', by simp, hword, hrun.run⟩
        · refine Or.inr
            ⟨o, pre' ++ [(W.take o).drop o'], u', c, hulen, hclen, rfl, ho, ?_, ?_, hword, hrun.run⟩
          · intro g hg
            rcases List.mem_append.1 hg with hg | hg
            · exact hpre' g hg
            · rw [List.mem_singleton.1 hg]
              refine Word.of_run ?_ hrun' hacc'
              intro h
              have := congrArg List.length h
              simp at this
              omega
          · rw [List.flatten_append, List.flatten_singleton, hflat',
              List.append_assoc, List.take_append_drop]

/-- A bounded history is realized by an occurrence with the same bounds, in the paper's terms. -/
theorem exists_realizedBy_of_factorHistLe {N M : ℕ} {W : List α} {p : σ × Option ℕ}
    (hp : p ∈ A.FactorHistLe N M W) :
    ∃ u v, u.length ≤ N ∧ v.length ≤ M ∧ A.RealizedBy W p u v := by
  rcases hp with
    ⟨hω, a, c, ha, halen, hclen, hword, hrun⟩ |
      ⟨o, pre, u, c, hulen, hclen, hω, ho, hpre, hflat, hword, hrun⟩
  · have hapos := List.length_pos_iff.2 ha
    refine ⟨a, c, halen, hclen, [], a ++ W ++ c, [], by simpa using hword,
      by simp, by simp, by simp; omega,
      by simpa using hrun, ?_⟩
    rw [hω]
    simp [hapos]
  · refine ⟨u, c, hulen, hclen, pre, W.drop o ++ c, [], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro g hg
      rcases List.mem_append.1 hg with hg | hg
      · exact hpre g hg
      · rw [List.mem_singleton.1 hg]
        exact hword
    · rw [List.flatten_append, List.flatten_singleton, hflat]
      conv_rhs => rw [← List.take_append_drop o W]
      simp only [List.append_assoc]
    · rw [hflat]
      simp
      omega
    · rw [hflat]
      simp
      omega
    · rw [hflat, ← hrun]
      congr 1
      simp [List.length_take, Nat.min_eq_left (Nat.le_of_lt ho)]
    · rw [hω, hflat]
      simp [List.length_take, Nat.min_eq_left (Nat.le_of_lt ho)]

/-! ### Theorem 8, the length bounds -/

/-- Theorem 8, second claim: with `n` live states, every pair of the cloud of a non-empty window is
realized by some `x = u W v` with `|u| ≤ n` and `|v| ≤ n - 1`. Nothing is assumed of `q₀`, which may
accept. -/
theorem exists_realizedBy_of_mem_cloud (hfin : {q | A.Live q}.Finite) {W : List α} (hW : W ≠ [])
    {p : σ × Option ℕ} (hp : p ∈ A.cloud W) :
    ∃ u v, u.length ≤ A.liveCard ∧ v.length ≤ A.liveCard - 1 ∧ A.RealizedBy W p u v := by
  refine exists_realizedBy_of_factorHistLe
    (cloud_subset_factorHistLe (fun p0 hp0 hre ↦ ?_) (fun q hq ↦ ?_) W hW hp)
  · by_cases hpi : p0 = A.init
    · rw [hpi]
      exact (hre hpi).exists_run_le hfin
    · obtain ⟨a, ha, hlen, hrun⟩ := hp0.exists_run_lt hfin hpi
      exact ⟨a, ha, Nat.le_of_lt hlen, hrun⟩
  · obtain ⟨c, qa, hlen, hrun, hacc⟩ := hq.exists_completion_lt hfin
    exact ⟨c, qa, Nat.le_sub_one_of_lt hlen, hrun, hacc⟩

/-- When `q₀` is not re-entrant the left context is shorter by one: `|u| ≤ n - 1` and `|v| ≤ n - 1`.
The bound `n` on `u` is needed only for the return to a re-entrant `q₀`. -/
theorem exists_realizedBy_of_mem_cloud_of_not_reEntrant (hfin : {q | A.Live q}.Finite)
    (hnre : ¬ A.ReEntrant) {W : List α} (hW : W ≠ []) {p : σ × Option ℕ} (hp : p ∈ A.cloud W) :
    ∃ u v, u.length ≤ A.liveCard - 1 ∧ v.length ≤ A.liveCard - 1 ∧ A.RealizedBy W p u v := by
  refine exists_realizedBy_of_factorHistLe
    (cloud_subset_factorHistLe (fun p0 hp0 hre ↦ ?_) (fun q hq ↦ ?_) W hW hp)
  · obtain ⟨a, ha, hlen, hrun⟩ := hp0.exists_run_lt hfin fun hpi ↦ hnre (hre hpi)
    exact ⟨a, ha, Nat.le_sub_one_of_lt hlen, hrun⟩
  · obtain ⟨c, qa, hlen, hrun, hacc⟩ := hq.exists_completion_lt hfin
    exact ⟨c, qa, Nat.le_sub_one_of_lt hlen, hrun, hacc⟩

/-- Theorem 8, first and second claims together: for a non-empty window, the cloud is the set of the
pairs realized by the occurrences `u W v` with `|u| ≤ n` and `|v| ≤ n - 1`. -/
theorem mem_cloud_iff_realizedBy (hfin : {q | A.Live q}.Finite) {W : List α} (hW : W ≠ [])
    {p : σ × Option ℕ} :
    p ∈ A.cloud W ↔
      ∃ u v, u.length ≤ A.liveCard ∧ v.length ≤ A.liveCard - 1 ∧ A.RealizedBy W p u v :=
  ⟨exists_realizedBy_of_mem_cloud hfin hW, fun ⟨u, v, _, _, h⟩ ↦ (mem_cloud_iff_inF hW).2 ⟨u, v, h⟩⟩

end Automaton

end SplitPoints
