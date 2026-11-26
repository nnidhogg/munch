module

public import SplitWindows.Cloud
public import SplitWindows.Window

/-!
# The cloud as histories of factorizations

Sections 4 and 9.1: the cloud is the set of histories of all factorizations of all words of `X*`
around the window (Theorem 8, without its length bounds), and Lemma 2 and Theorem 1 follow because
the tokens of a completely tokenizable input are one such factorization.
-/

@[expose] public section

namespace SplitPoints

namespace Automaton

universe u v w

variable {α : Type u} {σ : Type v} {τ : Type w} (A : Automaton α σ τ)

/-- `F(W)` as the paper defines it: `x = u W v` is factored into words of `X` as `pre`, `f`, `post`,
the factor `f` covers the last byte of the window, `q` is its state after that byte, and the origin
is `before` when `f` begins before the window and its offset in the window otherwise. -/
def InF (W : List α) (p : σ × Option ℕ) : Prop :=
  ∃ (u v : List α) (pre : List (List α)) (f : List α) (post : List (List α)),
    (∀ g ∈ pre ++ f :: post, A.Word g) ∧ (pre ++ f :: post).flatten = u ++ W ++ v ∧
      pre.flatten.length ≤ u.length + W.length - 1 ∧
        u.length + W.length - 1 < pre.flatten.length + f.length ∧
      A.run A.init ((u ++ W).drop pre.flatten.length) = some p.1 ∧
      p.2 = if pre.flatten.length < u.length then none else some (pre.flatten.length - u.length)

/-- `F(W)` by the two shapes a covering factor can have: it begins before the window and runs
through it, or it begins at offset `o` of the window after a factorization of everything before. -/
def FactorHist (W : List α) : Set (σ × Option ℕ) :=
  {p | (p.2 = none ∧ ∃ a c : List α, a ≠ [] ∧ A.Word (a ++ W ++ c) ∧
        A.run A.init (a ++ W) = some p.1) ∨
        ∃ (o : ℕ) (pre : List (List α)) (u c : List α), p.2 = some o ∧
          o < W.length ∧ (∀ g ∈ pre, A.Word g) ∧
          pre.flatten = u ++ W.take o ∧ A.Word (W.drop o ++ c) ∧ A.run A.init (W.drop o) = some p.1}

variable {A}

/-- Where a factor that ends a factorization of `u V` begins: before `V`, or at an offset of `V`. -/
theorem split_last_factor {P g u V : List α} (h : P ++ g = u ++ V) (hg : g ≠ []) :
    (∃ a, a ≠ [] ∧ u = P ++ a ∧ g = a ++ V) ∨
      ∃ o, o < V.length ∧ P = u ++ V.take o ∧ g = V.drop o := by
  rcases List.append_eq_append_iff.1 h with ⟨a, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
  · by_cases ha : a = []
    · subst ha
      refine Or.inr ⟨0, ?_, by simp, by simp⟩
      exact List.length_pos_iff.2 (by simpa using hg)
    · exact Or.inl ⟨a, ha, rfl, rfl⟩
  · refine Or.inr ⟨c.length, ?_, by simp, by simp⟩
    have := List.length_pos_iff.2 hg
    simp
    omega

/-- The two shapes of the factor that covers the last byte of a window. -/
theorem cover_shape {P f R u W v : List α} (h : P ++ (f ++ R) = u ++ (W ++ v)) (hW : W ≠ [])
    (h1 : P.length ≤ u.length + W.length - 1) (h2 : u.length + W.length - 1 < P.length + f.length) :
    (P.length < u.length ∧ ∃ a c, a ≠ [] ∧ u = P ++ a ∧ f = a ++ W ++ c) ∨
      (u.length ≤ P.length ∧ P.length - u.length < W.length ∧
        ∃ c, P = u ++ W.take (P.length - u.length) ∧ f = W.drop (P.length - u.length) ++ c) := by
  have hWpos : 0 < W.length := List.length_pos_iff.2 hW
  rcases List.append_eq_append_iff.1 h with ⟨a, rfl, h'⟩ | ⟨c, rfl, h'⟩
  · -- `u = P ++ a` and `f ++ R = a ++ (W ++ v)`
    have hf : ∃ c, f = a ++ W ++ c := by
      rw [← List.append_assoc] at h'
      rcases List.append_eq_append_iff.1 h' with ⟨b, hb, -⟩ | ⟨c, hc, -⟩
      · have hlen := congrArg List.length hb
        simp only [List.length_append] at hlen h2
        have hb0 : b = [] := List.length_eq_zero_iff.1 (by omega)
        subst hb0
        exact ⟨[], by simpa using hb.symm⟩
      · exact ⟨c, hc⟩
    obtain ⟨c, rfl⟩ := hf
    by_cases ha : a = []
    · subst ha
      refine Or.inr ⟨by simp, by simpa using hWpos, c, by simp, by simp⟩
    · refine Or.inl ⟨?_, a, c, ha, rfl, rfl⟩
      have := List.length_pos_iff.2 ha
      simp
      omega
  · -- `P = u ++ c` and `W ++ v = c ++ (f ++ R)`
    rcases List.append_eq_append_iff.1 h' with ⟨b, hb, -⟩ | ⟨d, hd, h''⟩
    · subst hb
      simp only [List.length_append] at h1
      omega
    · subst hd
      simp only [List.length_append] at h1 h2 hWpos
      have hf : ∃ e, f = d ++ e := by
        rcases List.append_eq_append_iff.1 h'' with ⟨b, hb, -⟩ | ⟨e, he, -⟩
        · have hlen := congrArg List.length hb
          simp only [List.length_append] at hlen
          have hb0 : b = [] := List.length_eq_zero_iff.1 (by omega)
          subst hb0
          rw [List.append_nil] at hb
          exact ⟨[], by rw [List.append_nil]; exact hb.symm⟩
        · exact ⟨e, he⟩
      obtain ⟨e, rfl⟩ := hf
      refine Or.inr ⟨by simp, by simp only [List.length_append]; omega, e, by simp, by simp⟩

/-- A non-empty word that leads from `q₀` to an accepting state is a word of `X`. -/
theorem Word.of_run {f : List α} {q : σ} (hf : f ≠ []) (h : A.run A.init f = some q)
    (hq : A.Accepting q) :
    A.Word f := ⟨hf, q, h, hq⟩

/-- Every history of a factorization is in the cloud: the argument of Lemma 2 with "factor" in place
of "token of the final segmentation". -/
theorem factorHist_subset_cloud (W : List α) : A.FactorHist W ⊆ A.cloud W := by
  induction hn : W.length using Nat.strongRecOn generalizing W with
  | ind n ih =>
    rintro ⟨q, ω⟩ (⟨hω, a, c, ha, ⟨-, qa, hall, hacc⟩, hrun⟩ |
      ⟨o, pre, u, c, hω, ho, hpre, hflat, ⟨-, qa, hall, hacc⟩, hrun⟩)
    · have hω' : ω = none := hω
      subst hω'
      obtain ⟨p0, hp0, hp0W⟩ := A.run_append_eq_some.1 hrun
      obtain ⟨q', hq', hc⟩ := A.run_append_eq_some.1 hall
      have hqq : q' = q := Option.some.inj (hq'.symm.trans hrun)
      subst hqq
      have hreach : A.Reachable p0 := ⟨a, hp0⟩
      have hco : A.CoAcc q' := ⟨c, qa, hc, hacc⟩
      refine mem_cloud_none.2
        ⟨p0, ⟨hreach, CoAcc.of_run hp0W hco⟩, liveRun_of_run hreach hp0W hco, fun _ hpi ↦ ?_⟩
      subst hpi
      exact ⟨a, ha, liveRun_of_run A.reachable_init hp0 (CoAcc.of_run hp0W hco)⟩
    · have hω' : ω = some o := hω
      subst hω'
      obtain ⟨q', hq', hc⟩ := A.run_append_eq_some.1 hall
      have hqq : q' = q := Option.some.inj (hq'.symm.trans hrun)
      subst hqq
      have hco : A.CoAcc q' := ⟨c, qa, hc, hacc⟩
      refine mem_cloud_some.2 ⟨ho, liveRun_of_run A.reachable_init hrun hco, ?_⟩
      by_cases ho0 : o = 0
      · subst ho0
        rw [List.take_zero, cloud_nil]
        exact ⟨(qa, none), ⟨⟨⟨_, hall⟩, hacc.coAcc⟩, rfl⟩, hacc⟩
      · have hVlen : (W.take o).length = o := by rw [List.length_take]; omega
        have hpne : pre ≠ [] := by
          rintro rfl
          have := congrArg List.length hflat
          simp at this
          omega
        obtain ⟨pre', g, rfl⟩ : ∃ pre' g, pre = pre' ++ [g] :=
          ⟨pre.dropLast, pre.getLast hpne, (List.dropLast_append_getLast hpne).symm⟩
        obtain ⟨hg, qg, hqg, hgacc⟩ := hpre g (by simp)
        rw [List.flatten_append, List.flatten_singleton] at hflat
        rcases split_last_factor hflat hg with ⟨a, ha, -, rfl⟩ | ⟨o', ho', hP, rfl⟩
        · have : (qg, none) ∈ A.FactorHist (W.take o) :=
            Or.inl ⟨rfl, a, [], ha, ⟨by simp [ha], qg, by simpa using hqg, hgacc⟩, hqg⟩
          exact ⟨_, ih o (by omega) (W.take o) hVlen this, hgacc⟩
        · have : (qg, some o') ∈ A.FactorHist (W.take o) :=
            Or.inr ⟨o', pre', u, [], rfl, ho', fun g hg' ↦ hpre g (by simp [hg']), hP,
              ⟨by simpa using hg, qg, by simpa using hqg, hgacc⟩, hqg⟩
          exact ⟨_, ih o (by omega) (W.take o) hVlen this, hgacc⟩

/-- Every pair of the cloud is the history of a factorization. -/
theorem cloud_subset_factorHist (W : List α) (hW : W ≠ []) : A.cloud W ⊆ A.FactorHist W := by
  induction hn : W.length using Nat.strongRecOn generalizing W with
  | ind n ih =>
    rintro ⟨q, ω⟩ hmem
    have hlq : A.Live q := live_of_mem_cloud hmem
    obtain ⟨c, qa, hc, hacc⟩ := hlq.2
    cases ω with
    | none =>
      obtain ⟨p0, hp0, hrun, hre⟩ := mem_cloud_none.1 hmem
      have hex : ∃ a, a ≠ [] ∧ A.run A.init a = some p0 := by
        by_cases hpi : p0 = A.init
        · obtain ⟨a, ha, harun⟩ := hre hW hpi
          exact ⟨a, ha, hpi ▸ harun.run⟩
        · obtain ⟨a, ha⟩ := hp0.1
          refine ⟨a, ?_, ha⟩
          rintro rfl
          exact hpi (Option.some.inj ha).symm
      obtain ⟨a, ha, harun⟩ := hex
      have haW : A.run A.init (a ++ W) = some q := A.run_append_eq_some.2 ⟨p0, harun, hrun.run⟩
      exact Or.inl
        ⟨rfl, a, c, ha, ⟨by simp [ha], qa, A.run_append_eq_some.2 ⟨q, haW, hc⟩, hacc⟩, haW⟩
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
        exact Or.inr ⟨0, [], [], c, rfl, ho, by simp, by simp, hword, hrun.run⟩
      · have hVlen : (W.take o).length = o := by rw [List.length_take]; omega
        have hVne : W.take o ≠ [] := by
          intro h
          rw [h] at hVlen
          exact ho0 hVlen.symm
        rcases ih o (by omega) (W.take o) hVne hVlen hmem' with
          ⟨-, a, c', ha, -, hrun'⟩ | ⟨o', pre', u', c', -, ho', hpre', hflat', -, hrun'⟩
        · exact Or.inr ⟨o, [a ++ W.take o], a, c, rfl, ho,
            by simpa using Word.of_run (by simp [ha]) hrun' hacc', by simp, hword, hrun.run⟩
        · refine Or.inr ⟨o, pre' ++ [(W.take o).drop o'], u', c, rfl, ho, ?_, ?_, hword, hrun.run⟩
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

/-- The first claim of Theorem 8: for every non-empty window the cloud is the set of factorization
histories. -/
theorem cloud_eq_factorHist {W : List α} (hW : W ≠ []) : A.cloud W = A.FactorHist W :=
  Set.Subset.antisymm (cloud_subset_factorHist W hW) (factorHist_subset_cloud W)

/-- The paper's definition of `F(W)` and the two shapes describe the same pairs. -/
theorem inF_iff {W : List α} (hW : W ≠ []) {p : σ × Option ℕ} : A.InF W p ↔ p ∈ A.FactorHist W := by
  have hWpos : 0 < W.length := List.length_pos_iff.2 hW
  constructor
  · rintro ⟨u, v, pre, f, post, hwords, hflat, h1, h2, hrun, hω⟩
    rw [List.flatten_append, List.flatten_cons, List.append_assoc] at hflat
    have hf : A.Word f := hwords f (by simp)
    rcases cover_shape hflat hW h1 h2 with ⟨hlt, a, c, ha, hu, hfa⟩ | ⟨hle, hlt, c, hP, hfc⟩
    · refine Or.inl ⟨by rw [hω, ite_eq_left hlt], a, c, ha, hfa ▸ hf, ?_⟩
      rw [← hrun, hu]
      simp
    · refine Or.inr
        ⟨pre.flatten.length - u.length, pre, u, c, by rw [hω, ite_eq_right (by omega)], hlt,
        fun g hg ↦ hwords g (by simp [hg]), hP, hfc ▸ hf, ?_⟩
      rw [← hrun]
      congr 1
      rw [List.drop_append, List.drop_eq_nil_of_le hle, List.nil_append]
  · rintro (⟨hω, a, c, ha, hword, hrun⟩ | ⟨o, pre, u, c, hω, ho, hpre, hflat, hword, hrun⟩)
    · have hapos := List.length_pos_iff.2 ha
      refine ⟨a, c, [], a ++ W ++ c, [], by simpa using hword, by simp, by simp, by simp; omega,
        by simpa using hrun, ?_⟩
      rw [hω]
      simp [hapos]
    · refine ⟨u, c, pre, W.drop o ++ c, [], ?_, ?_, ?_, ?_, ?_, ?_⟩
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

/-- Theorem 8, first claim, in the paper's terms. -/
theorem mem_cloud_iff_inF {W : List α} (hW : W ≠ []) {p : σ × Option ℕ} :
    p ∈ A.cloud W ↔ A.InF W p := by
  rw [cloud_eq_factorHist hW, inF_iff hW]

/-- Lemma 2 at `j = k`: in a completely tokenizable `u W v`, the token that covers the window's last
byte has its pair in the cloud. The token begins at `s`, its state after the last byte of the window
is `ρ`, and its origin is `before` when `s < |u|` and `s - |u|` otherwise. -/
theorem representation {u W v : List α} (hW : W ≠ []) (hx : A.Complete (u ++ W ++ v)) :
    ∃ s ρ, A.Covers (u ++ W ++ v) s (u.length + W.length - 1) ∧
      A.run A.init ((u ++ W).drop s) = some ρ ∧
      (ρ, if s < u.length then none else some (s - u.length)) ∈ A.cloud W := by
  have hWpos : 0 < W.length := List.length_pos_iff.2 hW
  obtain ⟨fs, hfs, hflat, hoffs⟩ := hx.exists_factorization
  have hp : u.length + W.length - 1 < A.con (u ++ W ++ v) := by
    rw [hx]
    simp
    omega
  obtain ⟨s, k, hk, hsp, hpk⟩ := exists_covers hp
  have hklt : k < fs.length := by
    by_contra hge
    have h1 := hoffs k
    have h2 := hoffs (k + 1)
    rw [List.take_of_length_le (by omega)] at h1 h2
    omega
  have hsplit : fs = fs.take k ++ fs[k] :: fs.drop (k + 1) := by
    rw [← List.drop_eq_getElem_cons hklt, List.take_append_drop]
  have hs : s = (fs.take k).flatten.length := by rw [← hk, hoffs k]
  have hend : A.offs (u ++ W ++ v) (k + 1) = (fs.take k).flatten.length + fs[k].length := by
    rw [hoffs (k + 1), List.take_add_one, List.getElem?_eq_getElem hklt, List.flatten_append,
      List.length_append, Option.toList_some, List.flatten_singleton]
  have hflat' : (fs.take k).flatten ++ (fs[k] ++ (fs.drop (k + 1)).flatten) = u ++ (W ++ v) := by
    rw [← List.flatten_cons, ← List.flatten_append, ← hsplit, hflat, List.append_assoc]
  have hf : A.Word fs[k] := hfs _ (List.getElem_mem hklt)
  rw [hend] at hpk
  rw [hs] at hsp
  rcases cover_shape hflat' hW hsp hpk with ⟨hlt, a, c, ha, hu, hfa⟩ | ⟨hle, hlt, c, hP, hfc⟩
  · obtain ⟨-, qa, hall, hacc⟩ := hf
    rw [hfa] at hall
    obtain ⟨ρ, hρ, -⟩ := A.run_append_eq_some.1 hall
    have hmem : (ρ, none) ∈ A.FactorHist W :=
      Or.inl ⟨rfl, a, c, ha, hfa ▸ hfs _ (List.getElem_mem hklt), hρ⟩
    refine ⟨s, ρ, ⟨k, hk, by omega, by omega⟩, ?_, ?_⟩
    · rw [hs, ← hρ]
      congr 1
      conv_lhs => rw [hu]
      simp
    · rw [ite_eq_left (by omega)]
      exact factorHist_subset_cloud W hmem
  · obtain ⟨-, qa, hall, hacc⟩ := hf
    rw [hfc] at hall
    obtain ⟨ρ, hρ, -⟩ := A.run_append_eq_some.1 hall
    have hmem : (ρ, some ((fs.take k).flatten.length - u.length)) ∈ A.FactorHist W :=
      Or.inr ⟨_, fs.take k, u, c, rfl, hlt, fun g hg ↦ hfs g (List.mem_of_mem_take hg), hP,
        hfc ▸ hfs _ (List.getElem_mem hklt), hρ⟩
    refine ⟨s, ρ, ⟨k, hk, by omega, by omega⟩, ?_, ?_⟩
    · rw [hs, ← hρ]
      congr 1
      rw [List.drop_append, List.drop_eq_nil_of_le hle, List.nil_append]
    · rw [ite_eq_right (by omega), hs]
      exact factorHist_subset_cloud W hmem

/-- Theorem 1 (Soundness): a window the model certifies at `o` is a certified split window at `o`.
-/
theorem ModelCertifies.certifiedWindow {W : List α} {o : ℕ} (h : A.ModelCertifies W o) :
    A.CertifiedWindow W o := by
  obtain ⟨-, ho, hall⟩ := h
  have hW : W ≠ [] := by
    rintro rfl
    exact absurd ho (Nat.not_lt_zero _)
  refine ⟨ho, fun u v hx ↦ ?_⟩
  obtain ⟨s, ρ, hcov, -, hmem⟩ := representation hW hx
  have hω := hall _ hmem
  by_cases hs : s < u.length
  · rw [ite_eq_left hs] at hω
    cases hω
  · rw [ite_eq_right hs] at hω
    have : s = u.length + o := by
      have := Option.some.inj hω
      omega
    exact this ▸ hcov

end Automaton

end SplitPoints
