module

public import SplitWindows.Semantics

/-!
# Where the model is exact

Section 9.2: where the model is exact. Theorem 9's three equivalent conditions, and Corollary 6:
under them the origins of the cloud are the covering origins of the completely tokenizable
occurrences.
-/

@[expose] public section

namespace SplitPoints

namespace Automaton

universe u v w

variable {α : Type u} {σ : Type v} {τ : Type w} (A : Automaton α σ τ)

/-- The factorization `fs` is the scan of its word: the scan emits one token per factor, of the
factor's length, and so consumes the word. -/
def IsScan (fs : List (List α)) : Prop := (A.tok fs.flatten).map Prod.snd = fs.map List.length

/-- Theorem 9, condition (1): every factorization of every word of `X*` is the scan of that word,
which succeeds. -/
def ScanExact : Prop := ∀ fs, A.Factors fs → A.IsScan fs

/-- Every word of `X*` has exactly one factorization. -/
def UniqueFactorization : Prop :=
  ∀ fs fs', A.Factors fs → A.Factors fs' → fs.flatten = fs'.flatten → fs = fs'

/-- `G = X*`: every word of `X*` is completely tokenizable. The other inclusion always holds. -/
def StarComplete : Prop := ∀ x, A.InStar x → A.Complete x

/-- Theorem 9, condition (3): `X ∩ X Pref₊(X*) = ∅`, no word of `X` is a word of `X` followed by a
non-empty prefix of a word of `X*`. -/
def NoOverlap : Prop := ∀ u r z : List α, A.Word u → r ≠ [] → A.Word (u ++ r) → ¬ A.InStar (r ++ z)

/-- A prefix code: no word of `X` is a proper prefix of another. -/
def PrefixCode : Prop := ∀ f g : List α, A.Word f → A.Word g → f <+: g → f = g

variable {A}

/-- A factorization that is the scan of its word makes the word completely tokenizable. -/
theorem IsScan.complete {fs : List (List α)} (h : A.IsScan fs) : A.Complete fs.flatten := by
  rw [Complete, con, lens, h, List.length_flatten]

/-- When `fs` is the scan of its word, the cumulative sum of the first `k` emitted lengths is the
length of the first `k` factors. -/
theorem IsScan.offs {fs : List (List α)} (h : A.IsScan fs) (k : ℕ) :
    A.offs fs.flatten k = (fs.take k).flatten.length := by
  rw [Automaton.offs, lens, List.map_take, h, List.length_flatten, List.map_take]

/-- The completely tokenizable inputs are words of `X*`, with the scan as a factorization. -/
theorem Complete.exists_isScan {x : List α} (hx : A.Complete x) :
    ∃ fs : List (List α), A.Factors fs ∧ fs.flatten = x ∧ A.IsScan fs := by
  induction hn : x.length using Nat.strongRecOn generalizing x with
  | ind m ih =>
    rcases A.tok_cases x with ⟨hnil, -⟩ | ⟨n, t, hl, htok⟩
    · have h0 : x = [] := by
        have : A.con x = 0 := con_of_tok_nil hnil
        rw [Complete, this] at hx
        exact List.length_eq_zero_iff.1 hx.symm
      subst h0
      exact ⟨[], by simp [Factors], rfl, by simp [IsScan]⟩
    · obtain ⟨hpos, hle, qa, hrun, hacc⟩ := hl.1
      have hx' : A.Complete (x.drop n) := by
        have := con_of_longestMatch hl
        rw [Complete] at hx ⊢
        rw [List.length_drop]
        omega
      obtain ⟨fs, hfs, hflat, hscan⟩ :=
        ih (x.drop n).length (by rw [List.length_drop]; omega) hx' rfl
      have hlen : (x.take n).length = n := by rw [List.length_take]; omega
      have hflat' : (x.take n :: fs).flatten = x := by
        rw [List.flatten_cons, hflat, List.take_append_drop]
      refine ⟨x.take n :: fs, ?_, hflat', ?_⟩
      · intro f hf
        rcases List.mem_cons.1 hf with rfl | hf
        · refine ⟨?_, qa, hrun, _, hacc⟩
          intro h
          rw [h, List.length_nil] at hlen
          omega
        · exact hfs f hf
      · rw [IsScan, hflat', htok, List.map_cons, List.map_cons, hlen]
        rw [IsScan, hflat] at hscan
        rw [hscan]

/-- Two factorizations of the same word with the same factor lengths are equal. -/
theorem eq_of_flatten_eq_of_lengths {fs fs' : List (List α)}
    (hlen : fs.map List.length = fs'.map List.length) (hflat : fs.flatten = fs'.flatten) :
    fs = fs' := by
  induction fs generalizing fs' with
  | nil =>
    cases fs' with
    | nil => rfl
    | cons g fs' => simp at hlen
  | cons f fs ih =>
    cases fs' with
    | nil => simp at hlen
    | cons g fs' =>
      rw [List.map_cons, List.map_cons] at hlen
      obtain ⟨h1, h2⟩ := List.cons.inj hlen
      rw [List.flatten_cons, List.flatten_cons] at hflat
      obtain ⟨rfl, hrest⟩ := List.append_inj hflat h1
      rw [ih h2 hrest]

/-- The closing claim of Theorem 9: when condition (3) fails at `u`, `r`, `z`, the word `u r z` is
in `X*` and its factorization beginning with `u` is not its scan. -/
theorem not_isScan_of_overlap {u r z : List α} {gs : List (List α)} (_hu : A.Word u) (hr : r ≠ [])
    (hur : A.Word (u ++ r)) (hgs : gs.flatten = r ++ z) : ¬ A.IsScan (u :: gs) := by
  intro hscan
  rw [IsScan, List.flatten_cons, hgs] at hscan
  obtain ⟨-, qa, hrun, t, hacc⟩ := hur
  have hm : A.Match (u ++ (r ++ z)) (u ++ r).length t := by
    have hrpos := List.length_pos_iff.2 hr
    refine ⟨by rw [List.length_append]; omega, by simp, qa, ?_, hacc⟩
    rw [← List.append_assoc, List.take_left]
    exact hrun
  rcases A.tok_cases (u ++ (r ++ z)) with ⟨-, hno⟩ | ⟨n, t', hl, htok⟩
  · exact hno _ _ hm
  · rw [htok, List.map_cons, List.map_cons] at hscan
    have hn : n = u.length := (List.cons.inj hscan).1
    have := hl.2 _ _ hm
    have hrpos := List.length_pos_iff.2 hr
    rw [List.length_append] at this
    omega

/-- Theorem 9, (3) implies (1). -/
theorem NoOverlap.scanExact (h : A.NoOverlap) : A.ScanExact := by
  intro fs
  induction fs with
  | nil => intro _; simp [IsScan]
  | cons f fs ih =>
    intro hfs
    have hfs' : A.Factors fs := fun g hg ↦ hfs g (List.mem_cons_of_mem _ hg)
    obtain ⟨hf, qa, hrun, t, hacc⟩ := hfs f (List.mem_cons_self ..)
    have hl : A.LongestMatch (f ++ fs.flatten) f.length t := by
      refine ⟨⟨List.length_pos_iff.2 hf, by simp, qa,
        by rwa [List.take_left], hacc⟩, fun m t' hm ↦ ?_⟩
      by_contra hlt
      obtain ⟨-, hmle, qa', hrun', hacc'⟩ := hm
      rw [List.length_append] at hmle
      have htake : (f ++ fs.flatten).take m = f ++ fs.flatten.take (m - f.length) := by
        rw [List.take_append, List.take_of_length_le (by omega)]
      rw [htake] at hrun'
      refine h f (fs.flatten.take (m - f.length))
        (fs.flatten.drop (m - f.length)) ⟨hf, qa, hrun, t, hacc⟩ ?_
        ⟨by simp [hf], qa', hrun', t', hacc'⟩ ⟨fs, hfs', (List.take_append_drop _ _).symm⟩
      intro hnil
      have := congrArg List.length hnil
      rw [List.length_take, List.length_nil] at this
      omega
    rw [IsScan, List.flatten_cons, tok_of_longestMatch hl, List.drop_left,
      List.map_cons, List.map_cons, ih hfs']

/-- Theorem 9, (1) implies (3). -/
theorem ScanExact.noOverlap (h : A.ScanExact) : A.NoOverlap := by
  rintro u r z hu hr hur ⟨gs, hgs, hflat⟩
  refine not_isScan_of_overlap hu hr hur hflat (h _ fun g hg ↦ ?_)
  rcases List.mem_cons.1 hg with rfl | hg
  · exact hu
  · exact hgs g hg

/-- Theorem 9: conditions (1) and (3) are equivalent. -/
theorem scanExact_iff_noOverlap : A.ScanExact ↔ A.NoOverlap :=
  ⟨ScanExact.noOverlap, NoOverlap.scanExact⟩

/-- Theorem 9: conditions (1) and (2) are equivalent. -/
theorem scanExact_iff_unique : A.ScanExact ↔ A.UniqueFactorization ∧ A.StarComplete := by
  constructor
  · intro h
    refine ⟨fun fs fs' hfs hfs' hflat ↦ ?_, ?_⟩
    · refine eq_of_flatten_eq_of_lengths ?_ hflat
      rw [← h fs hfs, ← h fs' hfs', hflat]
    · rintro x ⟨fs, hfs, rfl⟩
      exact (h fs hfs).complete
  · rintro ⟨huniq, hstar⟩ fs hfs
    obtain ⟨fs', hfs', hflat, hscan⟩ := (hstar _ ⟨fs, hfs, rfl⟩).exists_isScan
    rwa [huniq fs' fs hfs' hfs hflat] at hscan

/-- Every prefix code satisfies the conditions of Theorem 9. -/
theorem PrefixCode.noOverlap (h : A.PrefixCode) : A.NoOverlap := by
  intro u r z hu hr hur _
  have := h u (u ++ r) hu hur (List.prefix_append u r)
  exact hr (by simpa using this)

/-- Corollary 6 (Exactness), first claim: under the conditions of Theorem 9 the origins of the cloud
are exactly the covering origins over the completely tokenizable occurrences of `W`, with `before`
standing for every origin outside the window. -/
theorem ScanExact.origins (h : A.ScanExact) {W : List α} (hW : W ≠ []) (ω : Option ℕ) :
    (∃ q, (q, ω) ∈ A.cloud W) ↔
      ∃ (u v : List α) (s : ℕ), A.Complete (u ++ W ++ v) ∧
        A.Covers (u ++ W ++ v) s (u.length + W.length - 1) ∧
        ω = if s < u.length then none else some (s - u.length) := by
  constructor
  · rintro ⟨q, hq⟩
    obtain ⟨u, v, pre, f, post, hwords, hflat, h1, h2, -, hω⟩ := (mem_cloud_iff_inF hW).1 hq
    have hscan := h _ hwords
    have hoffs := hscan.offs
    have hx := hscan.complete
    rw [hflat] at hx hoffs
    refine ⟨u, v, pre.flatten.length, hx, ⟨pre.length, ?_, h1, ?_⟩, hω⟩
    · rw [hoffs, List.take_left]
    · rw [hoffs, List.take_append, List.take_of_length_le (by omega)]
      simpa using h2
  · rintro ⟨u, v, s, hx, hcov, hω⟩
    obtain ⟨s', ρ, hcov', -, hmem⟩ := representation hW hx
    rw [hcov'.unique hcov] at hmem
    exact ⟨ρ, hω ▸ hmem⟩

/-- Corollary 6, second claim: under the conditions of Theorem 9 the model certifies every witnessed
certificate. -/
theorem ScanExact.modelCertifies (h : A.ScanExact) {W : List α} {o : ℕ} (hw : A.Witnessed W o) :
    A.ModelCertifies W o := by
  obtain ⟨hcw, u, v, hx⟩ := hw
  have hW : W ≠ [] := by
    rintro rfl
    exact absurd hcw.1 (Nat.not_lt_zero _)
  obtain ⟨s, ρ, -, -, hmem⟩ := representation hW hx
  refine ⟨⟨_, hmem⟩, hcw.1, ?_⟩
  rintro ⟨q, ω⟩ hq
  obtain ⟨u', v', s', hx', hcov', hω⟩ := (h.origins hW ω).1 ⟨q, hq⟩
  have hs : s' = u'.length + o := hcov'.unique (hcw.2 u' v' hx')
  have hlt : ¬ u'.length + o < u'.length := by omega
  rw [hω, hs, ite_eq_right hlt, Nat.add_sub_cancel_left]

/-- Corollary 6, second and third claims together: under the conditions of Theorem 9, on an
occurring window the model's certificates are exactly the witnessed ones. The model refuses every
occurring window that is not one. -/
theorem ScanExact.modelCertifies_iff (h : A.ScanExact) {W : List α} {o : ℕ} (hocc : A.Occurs W) :
    A.ModelCertifies W o ↔ A.Witnessed W o :=
  ⟨fun hm ↦ ⟨hm.certifiedWindow, hocc⟩, h.modelCertifies⟩

end Automaton

end SplitPoints
