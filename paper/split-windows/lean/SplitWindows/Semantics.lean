module

public import SplitWindows.Factorization

/-!
# The cloud on factors of words

Section 9.1 after Theorem 8: the cloud is non-empty exactly on the factors of words of `X*`,
certification decides unanimity over all factorizations (Corollary 4), the token kinds are
immaterial (Corollary 5), and the semantic content of Theorem 11's characterization of the
certificates the model misses.
-/

@[expose] public section

namespace SplitPoints

namespace Automaton

universe u v w

variable {α : Type u} {σ : Type v} {τ : Type w} (A : Automaton α σ τ)

/-- A factorization: a sequence of words of `X`, with no greedy choice imposed. -/
def Factors (fs : List (List α)) : Prop := ∀ f ∈ fs, A.Word f

/-- `x ∈ X*`. -/
def InStar (x : List α) : Prop := ∃ fs, A.Factors fs ∧ fs.flatten = x

/-- `W` is a factor of a word of `X*`. -/
def FactorOfStar (W : List α) : Prop := ∃ u v : List α, A.InStar (u ++ W ++ v)

/-- In the factorization `fs`, the factor that contains offset `p` begins at offset `s`. -/
def FactorAt (fs : List (List α)) (s p : ℕ) : Prop :=
  ∃ pre f post, fs = pre ++ f :: post ∧ pre.flatten.length = s ∧ s ≤ p ∧ p < s + f.length

variable {A}

/-- Every offset of a factorization's input lies in some factor. -/
theorem exists_factorAt {fs : List (List α)} {p : ℕ} (hp : p < fs.flatten.length) :
    ∃ s, FactorAt fs s p := by
  induction fs generalizing p with
  | nil => simp at hp
  | cons f fs ih =>
    by_cases hpf : p < f.length
    · exact ⟨0, [], f, fs, rfl, rfl, Nat.zero_le _, by omega⟩
    · rw [List.flatten_cons, List.length_append] at hp
      obtain ⟨s, pre, g, post, rfl, hs, h1, h2⟩ := ih (p := p - f.length) (by omega)
      exact ⟨f.length + s, f :: pre, g, post, rfl, by simp [hs], by omega, by omega⟩

/-- The factor that contains an offset is unique. -/
theorem FactorAt.unique {fs : List (List α)} {s s' p : ℕ} (h : FactorAt fs s p)
    (h' : FactorAt fs s' p) :
    s = s' := by
  obtain ⟨pre, f, post, rfl, rfl, h1, h2⟩ := h
  obtain ⟨pre', f', post', heq, rfl, h1', h2'⟩ := h'
  rcases List.append_eq_append_iff.1 heq with ⟨a, rfl, ha⟩ | ⟨c, rfl, hc⟩
  · cases a with
    | nil => simp
    | cons g a =>
      rw [List.cons_append] at ha
      obtain ⟨rfl, -⟩ := List.cons.inj ha
      simp only [List.flatten_append, List.flatten_cons, List.length_append] at h1' h2' ⊢
      omega
  · cases c with
    | nil => simp
    | cons g c =>
      rw [List.cons_append] at hc
      obtain ⟨rfl, -⟩ := List.cons.inj hc
      simp only [List.flatten_append, List.flatten_cons, List.length_append] at h1 h2 ⊢
      omega

/-- The first inclusion of Theorem 8 for an arbitrary factorization: the factor that contains the
last byte of an occurrence of the window has its pair in the cloud. -/
theorem mem_cloud_of_factorAt {u W v : List α} (hW : W ≠ []) {fs : List (List α)}
    (hfs : A.Factors fs) (hflat : fs.flatten = u ++ W ++ v) {s : ℕ}
    (h : FactorAt fs s (u.length + W.length - 1)) :
    ∃ ρ, A.run A.init ((u ++ W).drop s) = some ρ ∧
      (ρ, if s < u.length then none else some (s - u.length)) ∈ A.cloud W := by
  obtain ⟨pre, f, post, rfl, rfl, h1, h2⟩ := h
  rw [List.flatten_append, List.flatten_cons, List.append_assoc] at hflat
  have hf : A.Word f := hfs f (by simp)
  have hmem : ∃ ρ, A.InF W (ρ, if pre.flatten.length < u.length then none
      else some (pre.flatten.length - u.length)) ∧
        A.run A.init ((u ++ W).drop pre.flatten.length) = some ρ := by
    have hrun : ∃ ρ, A.run A.init ((u ++ W).drop pre.flatten.length) = some ρ := by
      obtain ⟨-, qa, hall, -⟩ := hf
      rcases cover_shape hflat hW h1 h2 with ⟨-, a, c, -, hu, hfa⟩ | ⟨hle, -, c, hP, hfc⟩
      · rw [hfa] at hall
        obtain ⟨ρ, hρ, -⟩ := A.run_append_eq_some.1 hall
        refine ⟨ρ, ?_⟩
        rw [← hρ]
        congr 1
        conv_lhs => rw [hu]
        simp
      · rw [hfc] at hall
        obtain ⟨ρ, hρ, -⟩ := A.run_append_eq_some.1 hall
        refine ⟨ρ, ?_⟩
        rw [← hρ]
        congr 1
        rw [List.drop_append, List.drop_eq_nil_of_le hle, List.nil_append]
    obtain ⟨ρ, hρ⟩ := hrun
    refine ⟨ρ, ⟨u, v, pre, f, post, hfs, ?_, h1, h2, hρ, rfl⟩, hρ⟩
    rw [List.flatten_append, List.flatten_cons, List.append_assoc, hflat]
  obtain ⟨ρ, hin, hρ⟩ := hmem
  exact ⟨ρ, hρ, (mem_cloud_iff_inF hW).2 hin⟩

/-- Theorem 8, third claim: the cloud of a non-empty window is non-empty exactly when the window is
a factor of a word of `X*`. -/
theorem cloud_nonempty_iff {W : List α} (hW : W ≠ []) :
    (A.cloud W).Nonempty ↔ A.FactorOfStar W := by
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨u, v, pre, f, post, hwords, hflat, -⟩ := (mem_cloud_iff_inF hW).1 hp
    exact ⟨u, v, pre ++ f :: post, hwords, hflat⟩
  · rintro ⟨u, v, fs, hfs, hflat⟩
    have hWpos : 0 < W.length := List.length_pos_iff.2 hW
    have hp : u.length + W.length - 1 < fs.flatten.length := by
      rw [hflat]
      simp only [List.length_append]
      omega
    obtain ⟨s, hs⟩ := exists_factorAt hp
    obtain ⟨ρ, -, hmem⟩ := mem_cloud_of_factorAt hW hfs hflat hs
    exact ⟨_, hmem⟩

/-- Corollary 4 (What certification decides): for a factor `W` of a word of `X*`, the model
certifies `(W, o)` exactly when, in every factorization of every word of `X*` containing `W`, the
factor that contains the last byte of the occurrence begins `o` bytes into it. -/
theorem modelCertifies_iff_factorizations {W : List α} {o : ℕ} (hW : A.FactorOfStar W) :
    A.ModelCertifies W o ↔
      o < W.length ∧
        ∀ (u v : List α) (fs : List (List α)), A.Factors fs → fs.flatten = u ++ W ++ v →
        FactorAt fs (u.length + o) (u.length + W.length - 1) := by
  constructor
  · rintro ⟨-, ho, hall⟩
    have hne : W ≠ [] := by
      rintro rfl
      exact absurd ho (Nat.not_lt_zero _)
    refine ⟨ho, fun u v fs hfs hflat ↦ ?_⟩
    have hp : u.length + W.length - 1 < fs.flatten.length := by
      rw [hflat]
      simp only [List.length_append]
      omega
    obtain ⟨s, hs⟩ := exists_factorAt hp
    obtain ⟨ρ, -, hmem⟩ := mem_cloud_of_factorAt hne hfs hflat hs
    have hω := hall _ hmem
    by_cases hlt : s < u.length
    · rw [ite_eq_left hlt] at hω
      cases hω
    · rw [ite_eq_right hlt] at hω
      have : s = u.length + o := by
        have := Option.some.inj hω
        omega
      exact this ▸ hs
  · rintro ⟨ho, h⟩
    have hne : W ≠ [] := by
      rintro rfl
      exact absurd ho (Nat.not_lt_zero _)
    refine ⟨(cloud_nonempty_iff hne).2 hW, ho, fun p hp ↦ ?_⟩
    obtain ⟨u, v, pre, f, post, hwords, hflat, h1, h2, -, hω⟩ := (mem_cloud_iff_inF hne).1 hp
    have hs : pre.flatten.length = u.length + o :=
      FactorAt.unique ⟨pre, f, post, rfl, rfl, h1, h2⟩ (h u v _ hwords hflat)
    rw [hω, hs, ite_eq_right (by omega)]
    congr 1
    omega

/-- One direction of Corollary 5: an origin of a cloud is an origin of the cloud of any automaton
that accepts at least the same words. -/
theorem origin_transfer {σ' : Type*} {τ' : Type*} {B : Automaton α σ' τ'}
    (h : ∀ f, A.Word f → B.Word f) {W : List α} (hW : W ≠ []) {q : σ} {ω : Option ℕ}
    (hmem : (q, ω) ∈ A.cloud W) :
    ∃ q', (q', ω) ∈ B.cloud W := by
  rw [cloud_eq_factorHist hW] at hmem
  rcases hmem with ⟨hω, a, c, ha, hword, -⟩ | ⟨o, pre, u, c, hω, ho, hpre, hflat, hword, -⟩
  · have hω' : ω = none := hω
    subst hω'
    have hB := h _ hword
    obtain ⟨-, qa, hall, -⟩ := h _ hword
    obtain ⟨q', hq', -⟩ := B.run_append_eq_some.1 hall
    exact ⟨q', factorHist_subset_cloud W (Or.inl ⟨rfl, a, c, ha, hB, hq'⟩)⟩
  · have hω' : ω = some o := hω
    subst hω'
    have hB := h _ hword
    obtain ⟨-, qa, hall, -⟩ := h _ hword
    obtain ⟨q', hq', -⟩ := B.run_append_eq_some.1 hall
    exact ⟨q', factorHist_subset_cloud W
      (Or.inr ⟨o, pre, u, c, rfl, ho, fun g hg ↦ h g (hpre g hg), hflat, hB, hq'⟩)⟩

/-- Corollary 5 (Token kinds are immaterial), first claim: two automata with the same token language
give, on every window, clouds with the same set of origins. -/
theorem origins_eq_of_word_iff {σ' : Type*} {τ' : Type*} {B : Automaton α σ' τ'}
    (h : ∀ f, A.Word f ↔ B.Word f) {W : List α} (hW : W ≠ []) (ω : Option ℕ) :
    (∃ q, (q, ω) ∈ A.cloud W) ↔ ∃ q, (q, ω) ∈ B.cloud W :=
  ⟨fun ⟨_, hq⟩ ↦ origin_transfer (fun f ↦ (h f).1) hW hq, fun ⟨_, hq⟩ ↦
    origin_transfer (fun f ↦ (h f).2) hW hq⟩

/-- One direction of Corollary 5 for certificates. -/
theorem ModelCertifies.transfer {σ' : Type*} {τ' : Type*} {B : Automaton α σ' τ'}
    (h : ∀ f, A.Word f ↔ B.Word f) {W : List α} {o : ℕ} (hm : A.ModelCertifies W o) :
    B.ModelCertifies W o := by
  obtain ⟨⟨⟨q, ω⟩, hq⟩, ho, hall⟩ := hm
  have hne : W ≠ [] := by
    rintro rfl
    exact absurd ho (Nat.not_lt_zero _)
  obtain ⟨q', hq'⟩ := origin_transfer (fun f ↦ (h f).1) hne hq
  refine ⟨⟨_, hq'⟩, ho, ?_⟩
  rintro ⟨p, ω'⟩ hp
  obtain ⟨p', hp'⟩ := origin_transfer (fun f ↦ (h f).2) hne hp
  exact hall _ hp'

/-- Corollary 5, second claim: they give the same certificates with the same origins, hence the same
shortest certified length. -/
theorem modelCertifies_congr {σ' : Type*} {τ' : Type*} {B : Automaton α σ' τ'}
    (h : ∀ f, A.Word f ↔ B.Word f) {W : List α} {o : ℕ} :
    A.ModelCertifies W o ↔ B.ModelCertifies W o :=
  ⟨fun hm ↦ hm.transfer h, fun hm ↦ hm.transfer fun f ↦ (h f).symm⟩

/-- Theorem 11, the characterization in semantic terms: the model misses `(W, o)`, a witnessed
certificate it refuses, exactly when `W` occurs in a completely tokenizable input, every such
occurrence has origin `o`, and some factorization of a word of `X*` covers the last byte of an
occurrence from another origin. -/
theorem missed_iff {W : List α} {o : ℕ} :
    (A.Witnessed W o ∧ ¬ A.ModelCertifies W o) ↔
      A.Occurs W ∧ A.CertifiedWindow W o ∧ ∃ p, A.InF W p ∧ p.2 ≠ some o := by
  constructor
  · rintro ⟨⟨hcw, u, v, hx⟩, hnm⟩
    have hne : W ≠ [] := by
      rintro rfl
      exact absurd hcw.1 (Nat.not_lt_zero _)
    refine ⟨⟨u, v, hx⟩, hcw, ?_⟩
    by_contra hno
    apply hnm
    obtain ⟨s, ρ, -, -, hmem⟩ := representation hne hx
    refine ⟨⟨_, hmem⟩, hcw.1, fun p hp ↦ ?_⟩
    by_contra hp'
    exact hno ⟨p, (mem_cloud_iff_inF hne).1 hp, hp'⟩
  · rintro ⟨hocc, hcw, p, hp, hne'⟩
    have hne : W ≠ [] := by
      rintro rfl
      exact absurd hcw.1 (Nat.not_lt_zero _)
    exact ⟨⟨hcw, hocc⟩, fun hm ↦ hne' (hm.2.2 p ((mem_cloud_iff_inF hne).2 hp))⟩

end Automaton

end SplitPoints
