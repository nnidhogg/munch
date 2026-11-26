module

public import SplitWindows.Exact

/-!
# The prefix-code case

Section 7.2: the prefix-code case. Over a prefix code a certified window that occurs is a
synchronizing split whose right half is a prefix of a codeword, and the synchronizing pairs of code
theory give certified windows (Proposition 1).
-/

@[expose] public section

namespace SplitPoints

namespace Automaton

universe u v w

variable {α : Type u} {σ : Type v} {τ : Type w} (A : Automaton α σ τ)

/-- The split of `W` at `o` is synchronizing: every occurrence of `W` in a word of `X*` has a
factorization boundary between `W[0, o)` and `W[o ..)`. -/
def SyncSplit (W : List α) (o : ℕ) : Prop :=
  ∀ (u v : List α) (fs : List (List α)), A.Factors fs → fs.flatten = u ++ W ++ v →
    ∃ k, (fs.take k).flatten.length = u.length + o

/-- A synchronizing pair `(y, z)`: `u y z v ∈ X*` implies `u y ∈ X*` and `z v ∈ X*`. -/
def SyncPair (y z : List α) : Prop :=
  ∀ u v : List α, A.InStar (u ++ y ++ z ++ v) → A.InStar (u ++ y) ∧ A.InStar (z ++ v)

variable {A}

/-- In a completely tokenizable input a token begins at every boundary before the end. -/
theorem exists_token_of_boundary {x : List α} (hx : A.Complete x) {s : ℕ} (hb : A.Boundary x s)
    (hs : s < x.length) :
    ∃ k n t, A.offs x k = s ∧ A.LongestMatch (x.drop s) n t ∧ A.offs x (k + 1) = s + n := by
  have hcon : A.con x = x.length := hx
  obtain ⟨s', hs'⟩ := exists_covers (A := A) (x := x) (p := s) (by omega)
  have hss : s' = s := by
    rcases Nat.lt_or_ge s' s with h | h
    · exact absurd hb (hs'.not_boundary h (Nat.le_refl _))
    · exact Nat.le_antisymm hs'.le h
  obtain ⟨k, hk, -, hk'⟩ := hs'
  obtain ⟨n, t, hl, hn⟩ := exists_longestMatch_of_offs_lt (A := A) (x := x) (k := k) (by omega)
  rw [hk, hss] at hl hn
  exact ⟨k, n, t, hk.trans hss, hl, hn⟩

/-- Proposition 1 (1): over a prefix code, for a window occurring in some word of `X*`, the pair
`(W, o)` is certified if and only if the split at `o` is synchronizing and `W[o ..)` is a prefix of
some codeword. -/
theorem PrefixCode.certifiedWindow_iff (h : A.PrefixCode) {W : List α} {o : ℕ}
    (hocc : A.FactorOfStar W) (ho : o < W.length) :
    A.CertifiedWindow W o ↔ A.SyncSplit W o ∧ ∃ c, A.Word (W.drop o ++ c) := by
  have hSE := h.noOverlap.scanExact
  have hd : (W.drop o).length = W.length - o := List.length_drop
  constructor
  · intro hcw
    refine ⟨fun u v fs hfs hflat ↦ ?_, ?_⟩
    · have hscan := hSE fs hfs
      have hx : A.Complete (u ++ W ++ v) := hflat ▸ hscan.complete
      obtain ⟨k, hk, -⟩ := hcw.2 u v hx
      exact ⟨k, by rw [← hscan.offs k, hflat, hk]⟩
    · obtain ⟨u, v, fs, hfs, hflat⟩ := hocc
      have hx : A.Complete (u ++ W ++ v) := hflat ▸ (hSE fs hfs).complete
      obtain ⟨k, hk, -, hk'⟩ := hcw.2 u v hx
      obtain ⟨n, t, hl, hn⟩ :=
        exists_longestMatch_of_offs_lt (A := A) (x := u ++ W ++ v) (k := k) (by omega)
      rw [hk, drop_occurrence u W v (by omega)] at hl
      obtain ⟨-, -, qa, hrun, hacc⟩ := hl.1
      rw [List.take_append, List.take_of_length_le (by omega)] at hrun
      refine ⟨v.take (n - (W.drop o).length), fun hnil ↦ ?_, qa, hrun, t, hacc⟩
      have := congrArg List.length (List.append_eq_nil_iff.1 hnil).1
      rw [hd, List.length_nil] at this
      omega
  · rintro ⟨hsync, c, hword⟩
    refine ⟨ho, fun u v hx ↦ ?_⟩
    obtain ⟨fs, hfs, hflat, hscan⟩ := hx.exists_isScan
    obtain ⟨k0, hk0⟩ := hsync u v fs hfs hflat
    have hb : A.Boundary (u ++ W ++ v) (u.length + o) := ⟨k0, by rw [← hflat, hscan.offs k0, hk0]⟩
    obtain ⟨k, n, t, hk, hl, hn⟩ :=
      exists_token_of_boundary hx hb (by simp only [List.length_append]; omega)
    rw [drop_occurrence u W v (by omega)] at hl
    have hn' : W.length - o ≤ n := by
      by_contra hlt
      obtain ⟨hpos, -, qa, hrun, hacc⟩ := hl.1
      rw [List.take_append_of_le_length (by omega)] at hrun
      have hw' : A.Word ((W.drop o).take n) := by
        refine ⟨fun hnil ↦ ?_, qa, hrun, t, hacc⟩
        have := congrArg List.length hnil
        rw [List.length_take, hd, List.length_nil] at this
        omega
      have heq := h _ _ hw' hword ((List.take_prefix _ _).trans (List.prefix_append _ _))
      have := congrArg List.length heq
      rw [List.length_take, List.length_append, hd] at this
      omega
    exact ⟨k, hk, by omega, by omega⟩

/-- Over a prefix code, a factorization of a word that begins with a concatenation of codewords
begins with those codewords. -/
theorem PrefixCode.factors_prefix (h : A.PrefixCode) {cs gs : List (List α)} {v : List α}
    (hcs : A.Factors cs) (hgs : A.Factors gs) (hflat : gs.flatten = cs.flatten ++ v) :
    ∃ gs', gs = cs ++ gs' ∧ gs'.flatten = v := by
  induction cs generalizing gs with
  | nil => exact ⟨gs, rfl, by simpa using hflat⟩
  | cons c cs ih =>
    have hc := hcs c (List.mem_cons_self ..)
    cases gs with
    | nil =>
      have := congrArg List.length hflat
      have hpos := List.length_pos_iff.2 hc.1
      simp only [List.flatten_nil, List.length_nil, List.flatten_cons, List.length_append] at this
      omega
    | cons g gs =>
      have hg := hgs g (List.mem_cons_self ..)
      rw [List.flatten_cons, List.flatten_cons, List.append_assoc] at hflat
      have hgc : g = c := by
        rcases List.append_eq_append_iff.1 hflat with ⟨a, ha, -⟩ | ⟨a, ha, -⟩
        · exact h g c hg hc (ha ▸ List.prefix_append g a)
        · exact (h c g hc hg (ha ▸ List.prefix_append c a)).symm
      subst hgc
      obtain ⟨gs', rfl, hv⟩ := ih (fun x hx ↦ hcs x (List.mem_cons_of_mem _ hx))
        (fun x hx ↦ hgs x (List.mem_cons_of_mem _ hx)) (List.append_cancel_left hflat)
      exact ⟨gs', rfl, hv⟩

/-- Proposition 1 (2), first half: over a prefix code, if `(y, z)` is a synchronizing pair and `z`
factors into codewords as `cs` followed by a last codeword `cm`, then `y z` is certified at the
start of `cm`. -/
theorem PrefixCode.certifiedWindow_of_syncPair (h : A.PrefixCode) {y cm : List α}
    {cs : List (List α)} (hpair : A.SyncPair y (cs.flatten ++ cm)) (hcs : A.Factors cs)
    (hcm : A.Word cm) :
    A.CertifiedWindow (y ++ (cs.flatten ++ cm)) (y.length + cs.flatten.length) := by
  have hSE := h.noOverlap.scanExact
  have hcmpos := List.length_pos_iff.2 hcm.1
  refine ⟨by simp only [List.length_append]; omega, fun u v hx ↦ ?_⟩
  obtain ⟨fs0, hfs0, hflat0, -⟩ := hx.exists_isScan
  obtain ⟨⟨fu, hfu, hfuflat⟩, ⟨gs, hgs, hgsflat⟩⟩ :=
    hpair u v ⟨fs0, hfs0, by rw [hflat0]; simp only [List.append_assoc]⟩
  have hcs' : A.Factors (cs ++ [cm]) := by
    intro g hg
    rcases List.mem_append.1 hg with hg | hg
    · exact hcs g hg
    · rw [List.mem_singleton.1 hg]
      exact hcm
  obtain ⟨gs', rfl, hv⟩ := h.factors_prefix (v := v) hcs' hgs (by rw [hgsflat]; simp)
  have hfs : A.Factors (fu ++ cs ++ cm :: gs') := by
    intro g hg
    rcases List.mem_append.1 hg with hg | hg
    · rcases List.mem_append.1 hg with hg | hg
      · exact hfu g hg
      · exact hcs g hg
    · rcases List.mem_cons.1 hg with rfl | hg
      · exact hcm
      · exact hgs g (List.mem_append_right _ hg)
  have hflat : (fu ++ cs ++ cm :: gs').flatten = u ++ (y ++ (cs.flatten ++ cm)) ++ v := by
    simp only [List.flatten_append, List.flatten_cons, hfuflat, hv, List.append_assoc]
  have hscan := hSE _ hfs
  have htake : (fu ++ cs ++ cm :: gs').take ((fu ++ cs).length + 1) = fu ++ cs ++ [cm] := by
    rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]
    rfl
  refine ⟨(fu ++ cs).length, ?_, by simp only [List.length_append]; omega, ?_⟩
  · rw [← hflat, hscan.offs, List.take_left]
    simp only [List.flatten_append, List.length_append, hfuflat]
    omega
  · rw [← hflat, hscan.offs, htake]
    simp only [List.flatten_append, List.flatten_cons, List.flatten_nil,
      List.append_nil, List.length_append,
      hfuflat]
    omega

/-- Proposition 1 (2), second half: over a prefix code, a certified `(W, o)` makes
`(W[0, o), W[o ..))` satisfy the synchronizing-pair condition. -/
theorem PrefixCode.syncPair_of_certifiedWindow (h : A.PrefixCode) {W : List α} {o : ℕ}
    (hcw : A.CertifiedWindow W o) : A.SyncPair (W.take o) (W.drop o) := by
  have hSE := h.noOverlap.scanExact
  rintro u v ⟨fs, hfs, hflat⟩
  have hflat' : fs.flatten = u ++ W ++ v := by
    rw [hflat]
    conv_rhs => rw [← List.take_append_drop o W]
    simp only [List.append_assoc]
  have hscan := hSE fs hfs
  have hx : A.Complete (u ++ W ++ v) := hflat' ▸ hscan.complete
  obtain ⟨k, hk, -⟩ := hcw.2 u v hx
  have hcum : (fs.take k).flatten.length = u.length + o := by rw [← hscan.offs k, hflat', hk]
  have hsplit : (fs.take k).flatten ++ (fs.drop k).flatten =
    (u ++ W.take o) ++ (W.drop o ++ v) := by
    rw [← List.flatten_append, List.take_append_drop, hflat]
    simp only [List.append_assoc]
  have ho := hcw.1
  obtain ⟨h1, h2⟩ :=
    List.append_inj hsplit (by rw [hcum, List.length_append, List.length_take]; omega)
  exact ⟨⟨fs.take k, fun g hg ↦ hfs g (List.mem_of_mem_take hg), h1⟩,
    ⟨fs.drop k, fun g hg ↦ hfs g (List.mem_of_mem_drop hg), h2⟩⟩

end Automaton

end SplitPoints
