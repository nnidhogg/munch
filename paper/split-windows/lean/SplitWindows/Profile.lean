module

public import SplitWindows.Window

/-!
# The boundary profile

Section 11: the boundary profile (Definition 3), the earlier notions as profile patterns (Remark 2),
local maximality of forced gaps for cut rules (Proposition 2), anchor propagation (Lemma 8) and the
resolving width (Corollary 8).
-/

@[expose] public section

namespace SplitPoints

namespace Automaton

universe u v w

variable {α : Type u} {σ : Type v} {τ : Type w} (A : Automaton α σ τ)

/-- Definition 3: gap `g` of `W` is forced when it is a boundary at every occurrence of `W` in a
completely tokenizable input. A gap is a boundary at an occurrence `u W v` when `|u| + g` is a token
boundary of the scan, which for a completely tokenizable input means that a token begins there or
the input ends there (`boundary_iff_begins`). -/
def Forced (W : List α) (g : ℕ) : Prop :=
  ∀ u v : List α, A.Complete (u ++ W ++ v) → A.Boundary (u ++ W ++ v) (u.length + g)

/-- Definition 3: gap `g` of `W` is crossed when it is a boundary at no occurrence. -/
def Crossed (W : List α) (g : ℕ) : Prop :=
  ∀ u v : List α, A.Complete (u ++ W ++ v) → ¬ A.Boundary (u ++ W ++ v) (u.length + g)

/-- Definition 3: gap `g` of `W` is open when it is a boundary at some occurrence and not at
another. -/
def Open (W : List α) (g : ℕ) : Prop :=
  (∃ u v : List α, A.Complete (u ++ W ++ v) ∧ A.Boundary (u ++ W ++ v) (u.length + g)) ∧
    ∃ u v : List α, A.Complete (u ++ W ++ v) ∧ ¬ A.Boundary (u ++ W ++ v) (u.length + g)

/-- The token set has maximum token length `L`. -/
def MaxTokenLength (L : ℕ) : Prop := ∀ f, A.Word f → f.length ≤ L

/-- The positions at which a cut rule `R`, a set of pairs of a window and one of its gaps, cuts the
input `x`. -/
def CutPositions (R : Set (List α × ℕ)) (x : List α) : Set ℕ :=
  {c | ∃ (W : List α) (g : ℕ) (u v : List α), (W, g) ∈ R ∧ x = u ++ W ++ v ∧ c = u.length + g}

/-- A cut rule is sound when on every completely tokenizable input the token streams of the pieces
between consecutive cuts, each scanned from `q₀` on its own, concatenate to the input's
tokenization. The offsets `cs` are `0`, the rule's cut positions inside the input, and the input's
length. -/
def SoundRule (R : Set (List α × ℕ)) : Prop :=
  ∀ (x : List α) (cs : List ℕ), A.Complete x → IsPartition x cs →
    (∀ c, 0 < c → c < x.length → (c ∈ cs ↔ c ∈ CutPositions R x)) →
    A.tok x = ((slices x cs).map A.tok).flatten

/-- The offsets of Lemma 8: `c₀ = g`, and `c_{i+1} = c_i + |τ_i|` for as long as `c_i + L ≤ |W|`,
where `τ_i` is the longest token that is a prefix of `W[c_i ..)`. -/
inductive Anchor (A : Automaton α σ τ) (L : ℕ) (W : List α) (g : ℕ) : ℕ → Prop
  | base : Anchor A L W g g
  | step {c n : ℕ} {t : τ} :
      Anchor A L W g c → c + L ≤ W.length → A.LongestMatch (W.drop c) n t → Anchor A L W g (c + n)

variable {A}

/-! ### Definition 3 and Remark 2 -/

/-- In a completely tokenizable input, an offset is a token boundary exactly when a token begins
there or the input ends there. -/
theorem boundary_iff_begins {x : List α} (hx : A.Complete x) {i : ℕ} :
    A.Boundary x i ↔ A.Covers x i i ∨ i = x.length := by
  have hcon : A.con x = x.length := hx
  constructor
  · intro hb
    by_cases hi : i = x.length
    · exact Or.inr hi
    · have hlt : i < A.con x := by
        have := hb.le_con
        omega
      obtain ⟨s, hs⟩ := exists_covers hlt
      rcases Nat.lt_or_ge s i with hsi | hsi
      · exact absurd hb (hs.not_boundary hsi (Nat.le_refl _))
      · have : s = i := Nat.le_antisymm hs.le hsi
        exact Or.inl (this ▸ hs)
  · rintro (h | h)
    · exact h.boundary
    · exact h ▸ (boundary_length_iff x).2 hx

/-- A window that no completely tokenizable input contains is forced and crossed at every gap, both
vacuously. -/
theorem forced_and_crossed_of_not_occurs {W : List α} (h : ¬ A.Occurs W) (g : ℕ) :
    A.Forced W g ∧ A.Crossed W g :=
  ⟨fun u v hx ↦ absurd ⟨u, v, hx⟩ h, fun u v hx ↦ absurd ⟨u, v, hx⟩ h⟩

/-- For an occurring window each gap has exactly one verdict. -/
theorem verdict_of_occurs {W : List α} (h : A.Occurs W) (g : ℕ) :
    (A.Forced W g ∧ ¬ A.Crossed W g ∧ ¬ A.Open W g) ∨
      (¬ A.Forced W g ∧ A.Crossed W g ∧ ¬ A.Open W g) ∨
      (¬ A.Forced W g ∧ ¬ A.Crossed W g ∧ A.Open W g) := by
  obtain ⟨u₀, v₀, hx₀⟩ := h
  by_cases hf : A.Forced W g
  · refine Or.inl ⟨hf, fun hc ↦ hc u₀ v₀ hx₀ (hf u₀ v₀ hx₀), ?_⟩
    rintro ⟨-, u, v, hx, hn⟩
    exact hn (hf u v hx)
  · by_cases hc : A.Crossed W g
    · refine Or.inr (Or.inl ⟨hf, hc, ?_⟩)
      rintro ⟨⟨u, v, hx, hb⟩, -⟩
      exact hc u v hx hb
    · refine Or.inr (Or.inr ⟨hf, hc, ?_, ?_⟩)
      · by_contra hno
        exact hc fun u v hx hb ↦ hno ⟨u, v, hx, hb⟩
      · by_contra hno
        refine hf fun u v hx ↦ ?_
        by_contra hb
        exact hno ⟨u, v, hx, hb⟩

/-- Remark 2: `(W, o)` is a certified split window exactly when gap `o` is forced and the gaps
`o + 1, …, k - 1` are crossed. -/
theorem certifiedWindow_iff_profile {W : List α} {o : ℕ} :
    A.CertifiedWindow W o ↔
      o < W.length ∧ A.Forced W o ∧ ∀ g, o < g → g < W.length → A.Crossed W g := by
  constructor
  · rintro ⟨ho, h⟩
    exact ⟨ho, fun u v hx ↦ (h u v hx).boundary,
      fun g hog hg u v hx ↦ (h u v hx).not_boundary (by omega) (by omega)⟩
  · rintro ⟨ho, hf, hc⟩
    refine ⟨ho, fun u v hx ↦ covers_iff.2 ⟨hf u v hx, by omega, ?_, fun i hi1 hi2 ↦ ?_⟩⟩
    · have hcon : A.con (u ++ W ++ v) = (u ++ W ++ v).length := hx
      rw [hcon]
      simp only [List.length_append]
      omega
    · have := hc (i - u.length) (by omega) (by omega) u v hx
      rwa [show u.length + (i - u.length) = i by omega] at this

/-- Remark 2: a certified split symbol of the split-points paper is the case `k = 1` with gap `0`
forced. -/
theorem forced_singleton_iff {b : α} : A.Forced [b] 0 ↔ A.Certified b := by
  constructor
  · intro h
    refine certified_iff.2 fun w hw i hwi ↦ ?_
    obtain ⟨hi, hb⟩ := List.getElem?_eq_some_iff.1 hwi
    have heq : w = w.take i ++ [b] ++ w.drop (i + 1) := by
      rw [List.append_assoc, List.singleton_append, ← hb,
        ← List.drop_eq_getElem_cons hi, List.take_append_drop]
    have hlen : (w.take i).length = i := by rw [List.length_take]; omega
    have := h (w.take i) (w.drop (i + 1)) (heq ▸ hw)
    rwa [← heq, hlen] at this
  · intro hb u v hx
    exact hb.boundary hx (by simp)

/-- Extension is monotone: a forced gap stays forced in every window that extends the window to the
right. -/
theorem Forced.append_right {W : List α} {g : ℕ} (h : A.Forced W g) (Z : List α) :
    A.Forced (W ++ Z) g := by
  intro u v hx
  have := h u (Z ++ v) (by simpa [List.append_assoc] using hx)
  simpa [List.append_assoc] using this

/-- Extension is monotone: a forced gap stays forced, shifted, in every window that extends the
window to the left. -/
theorem Forced.append_left {W : List α} {g : ℕ} (h : A.Forced W g) (P : List α) :
    A.Forced (P ++ W) (P.length + g) := by
  intro u v hx
  have := h (u ++ P) v (by simpa [List.append_assoc] using hx)
  simpa [List.append_assoc, Nat.add_assoc] using this

/-! ### Proposition 2: local maximality -/

/-- The scans of the words of a list together emit at most as many bytes as the words have. -/
theorem lens_flatten_tok_le (ys : List (List α)) :
    lens ((ys.map A.tok).flatten) ≤ ys.flatten.length := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    rw [List.map_cons, List.flatten_cons, lens_append, List.flatten_cons, List.length_append]
    have : lens (A.tok y) ≤ y.length := con_le_length y
    omega

/-- When the scan of `y r` is the scan of `y` followed by the scan of `r`, the offset after the
first `|tok y| + j` tokens of `y r` is `con(y)` plus the offset after the first `j` tokens of
`r`. -/
theorem offs_append_of_tok {y r : List α} (h : A.tok (y ++ r) = A.tok y ++ A.tok r) (j : ℕ) :
    A.offs (y ++ r) ((A.tok y).length + j) = A.con y + A.offs r j := by
  rw [offs, h, List.take_append, List.take_of_length_le (by omega),
    Nat.add_sub_cancel_left, lens_append]
  rfl

/-- When the scan of `y r` is the scan of `y` followed by the scan of `r`, the boundaries after `y`
are the boundaries of `r`. -/
theorem boundary_append_iff {y r : List α} (h : A.tok (y ++ r) = A.tok y ++ A.tok r)
    (hy : A.Complete y) (s : ℕ) :
    A.Boundary (y ++ r) (y.length + s) ↔ A.Boundary r s := by
  have hy' : A.con y = y.length := hy
  constructor
  · rintro ⟨k, hk⟩
    rcases Nat.le_total k (A.tok y).length with hle | hge
    · have h1 := offs_mono (A := A) (y ++ r) hle
      have h2 := offs_append_of_tok h 0
      rw [Nat.add_zero, offs_zero, Nat.add_zero, hy'] at h2
      have hs : s = 0 := by omega
      exact hs ▸ boundary_zero r
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hge
      rw [offs_append_of_tok h, hy'] at hk
      exact ⟨j, by omega⟩
  · rintro ⟨j, rfl⟩
    exact ⟨(A.tok y).length + j, by rw [offs_append_of_tok h, hy']⟩

/-- Cutting a completely tokenizable input into pieces and scanning each piece on its own reproduces
the tokenization exactly when every cut falls at a token boundary. -/
theorem tok_flatten_iff_boundaries (ys : List (List α)) (hx : A.Complete ys.flatten) :
    A.tok ys.flatten = (ys.map A.tok).flatten ↔
      ∀ k, A.Boundary ys.flatten (ys.take k).flatten.length := by
  induction ys with
  | nil => simp [boundary_zero]
  | cons y ys ih =>
    simp only [List.flatten_cons, List.map_cons] at hx ⊢
    have hxl : A.con (y ++ ys.flatten) = y.length + ys.flatten.length := by
      have : A.con (y ++ ys.flatten) = (y ++ ys.flatten).length := hx
      rw [this, List.length_append]
    have key : A.Boundary (y ++ ys.flatten) y.length →
        A.tok (y ++ ys.flatten) = A.tok y ++ A.tok ys.flatten ∧
          A.Complete y ∧ A.Complete ys.flatten := by
      intro hb
      obtain ⟨htok, hy⟩ := tok_append_of_boundary hb
      refine ⟨htok, hy, ?_⟩
      have hy' : A.con y = y.length := hy
      have hsum : A.con (y ++ ys.flatten) = A.con y + A.con ys.flatten := by
        rw [con, htok, lens_append]
        rfl
      change A.con ys.flatten = ys.flatten.length
      omega
    constructor
    · intro h
      have hle1 : lens (A.tok y) ≤ y.length := con_le_length y
      have hle2 := lens_flatten_tok_le (A := A) ys
      have hsum : lens (A.tok y) + lens ((ys.map A.tok).flatten) =
        y.length + ys.flatten.length := by
        rw [← lens_append, ← h]
        exact hxl
      have hb : A.Boundary (y ++ ys.flatten) y.length := by
        refine ⟨(A.tok y).length, ?_⟩
        rw [offs, h, List.take_left]
        omega
      obtain ⟨htok, hy, hr⟩ := key hb
      have hT : A.tok ys.flatten = (ys.map A.tok).flatten :=
        List.append_cancel_left (htok.symm.trans h)
      intro k
      cases k with
      | zero => simpa using boundary_zero (A := A) (y ++ ys.flatten)
      | succ k =>
        rw [List.take_succ_cons, List.flatten_cons, List.length_append]
        exact (boundary_append_iff htok hy _).2 ((ih hr).1 hT k)
    · intro h
      have hb : A.Boundary (y ++ ys.flatten) y.length := by simpa using h 1
      obtain ⟨htok, hy, hr⟩ := key hb
      rw [htok, (ih hr).2 fun k ↦ ?_]
      have := h (k + 1)
      rw [List.take_succ_cons, List.flatten_cons, List.length_append] at this
      exact (boundary_append_iff htok hy _).1 this

/-- Every element of a strictly increasing list of numbers lies between its first element and its
last element `L`. -/
theorem le_getLast_of_pairwise {b L : ℕ} {cs : List ℕ} (h : (b :: cs).Pairwise (· < ·))
    (hl : (b :: cs).getLast? = some L) : ∀ c ∈ b :: cs, b ≤ c ∧ c ≤ L := by
  induction cs generalizing b with
  | nil =>
    intro c hc
    have hL : b = L := by simpa using hl
    have hcb : c = b := by simpa using hc
    omega
  | cons d cs ih =>
    obtain ⟨hbd, hrest⟩ := List.pairwise_cons.1 h
    have hl' : (d :: cs).getLast? = some L := by simpa using hl
    have ihd := ih hrest hl'
    intro c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · have := hbd d (List.mem_cons_self ..)
      have := (ihd d (List.mem_cons_self ..)).2
      omega
    · have := hbd c hc
      have := (ihd c hc).2
      omega

/-- The ends of the first `k` chunks cut by a list of offsets are the offsets. -/
theorem slices_positions (w : List α) (a : ℕ) (cs : List ℕ) (hlt : (a :: cs).Pairwise (· < ·))
    (hlast : (a :: cs).getLast? = some w.length) :
    (∀ k, ∃ c ∈ a :: cs, ((slices w (a :: cs)).take k).flatten.length = c - a) ∧
      ∀ c ∈ a :: cs, ∃ k, ((slices w (a :: cs)).take k).flatten.length = c - a := by
  induction cs generalizing a with
  | nil =>
    refine ⟨fun k ↦ ⟨a, by simp, by simp [slices]⟩, fun c hc ↦ ⟨0, ?_⟩⟩
    have hca : c = a := by simpa using hc
    simp [hca]
  | cons b cs ih =>
    obtain ⟨hab, hrest⟩ := List.pairwise_cons.1 hlt
    have hlast' : (b :: cs).getLast? = some w.length := by simpa using hlast
    have hbounds := le_getLast_of_pairwise hrest hlast'
    have hab' : a < b := hab b (List.mem_cons_self ..)
    have hbL : b ≤ w.length := (hbounds b (List.mem_cons_self ..)).2
    have hchunk : ((w.drop a).take (b - a)).length = b - a := by
      rw [List.length_take, List.length_drop]
      omega
    obtain ⟨ih1, ih2⟩ := ih b hrest hlast'
    constructor
    · intro k
      cases k with
      | zero => exact ⟨a, by simp, by simp⟩
      | succ k =>
        obtain ⟨c, hc, hk⟩ := ih1 k
        have hbc := (hbounds c hc).1
        refine ⟨c, List.mem_cons_of_mem _ hc, ?_⟩
        rw [slices, List.take_succ_cons, List.flatten_cons, List.length_append, hchunk, hk]
        omega
    · intro c hc
      rcases List.mem_cons.1 hc with rfl | hc
      · exact ⟨0, by simp⟩
      · obtain ⟨k, hk⟩ := ih2 c hc
        have hbc := (hbounds c hc).1
        refine ⟨k + 1, ?_⟩
        rw [slices, List.take_succ_cons, List.flatten_cons, List.length_append, hchunk, hk]
        omega

/-- A sound rule cuts only at token boundaries. -/
theorem SoundRule.boundary {R : Set (List α × ℕ)} (h : A.SoundRule R) {x : List α}
    (hx : A.Complete x) {c : ℕ} (hc : c ∈ CutPositions R x) (hle : c ≤ x.length) :
    A.Boundary x c := by
  classical
  let P : ℕ → Prop := fun i ↦ i = 0 ∨ i = x.length ∨ i ∈ CutPositions R x
  have hmem : ∀ i, i ∈
    (List.range (x.length + 1)).filter (fun i ↦ decide (P i)) ↔ i ≤ x.length ∧ P i := by
    intro i
    simp [List.mem_filter, List.mem_range, Nat.lt_succ_iff]
  have hpart : IsPartition x ((List.range (x.length + 1)).filter (fun i ↦ decide (P i))) := by
    refine ⟨List.Pairwise.filter _ List.pairwise_lt_range, ?_, ?_⟩
    · rw [List.range_succ_eq_map, List.filter_cons_of_pos (by simp [P])]
      rfl
    · rw [List.range_succ, List.filter_append]
      have hlast : [x.length].filter (fun i ↦ decide (P i)) = [x.length] := by simp [P]
      rw [hlast]
      simp
  obtain ⟨cs', hcs⟩ := List.head?_eq_some_iff.1 hpart.2.1
  rw [hcs] at hpart hmem
  have htok := h x (0 :: cs') hx hpart fun i h0 h1 ↦ by
    rw [hmem]
    constructor
    · rintro ⟨-, hi | hi | hi⟩
      · omega
      · omega
      · exact hi
    · exact fun hi ↦ ⟨by omega, Or.inr (Or.inr hi)⟩
  have hflat : (slices x (0 :: cs')).flatten = x := by
    simpa using slices_flatten x 0 cs' hpart.1 hpart.2.2
  obtain ⟨k, hk⟩ :=
    (slices_positions x 0 cs' hpart.1 hpart.2.2).2 c ((hmem c).2 ⟨hle, Or.inr (Or.inr hc)⟩)
  have hall :=
    (tok_flatten_iff_boundaries (slices x (0 :: cs'))
      (hflat.symm ▸ hx)).1 (by rw [hflat]; exact htok) k
  rwa [hflat, hk, Nat.sub_zero] at hall

/-- Proposition 2 (Local maximality): a cut rule is sound if and only if every gap it cuts at is
forced. -/
theorem soundRule_iff {R : Set (List α × ℕ)} (hR : ∀ W g, (W, g) ∈ R → g ≤ W.length) :
    A.SoundRule R ↔ ∀ W g, (W, g) ∈ R → A.Forced W g := by
  constructor
  · intro h W g hWg u v hx
    refine h.boundary hx ⟨W, g, u, v, hWg, rfl, rfl⟩ ?_
    have := hR W g hWg
    simp only [List.length_append]
    omega
  · intro hforced x cs hx hpart hiff
    obtain ⟨cs', hcs⟩ := List.head?_eq_some_iff.1 hpart.2.1
    subst hcs
    have hflat : (slices x (0 :: cs')).flatten = x := by
      simpa using slices_flatten x 0 cs' hpart.1 hpart.2.2
    have key := (tok_flatten_iff_boundaries (slices x (0 :: cs')) (hflat.symm ▸ hx)).2 fun k ↦ by
      obtain ⟨c, hc, hk⟩ := (slices_positions x 0 cs' hpart.1 hpart.2.2).1 k
      rw [hflat, hk, Nat.sub_zero]
      have hcL := (le_getLast_of_pairwise hpart.1 hpart.2.2 c hc).2
      by_cases h0 : c = 0
      · exact h0 ▸ boundary_zero x
      · by_cases h1 : c = x.length
        · exact h1 ▸ (boundary_length_iff x).2 hx
        · obtain ⟨W, g, u, v, hWg, rfl, rfl⟩ := (hiff c (by omega) (by omega)).1 hc
          exact hforced W g hWg u v hx
    rwa [hflat] at key

/-! ### Lemma 8 and Corollary 8: anchor propagation -/

/-- An accepted prefix is no longer than the maximum token length. -/
theorem Match.le_of_maxTokenLength {L : ℕ} (hL : A.MaxTokenLength L) {w : List α} {m : ℕ} {t : τ}
    (h : A.Match w m t) : m ≤ L := by
  obtain ⟨hpos, hle, qa, hrun, hacc⟩ := h
  have hlen : (w.take m).length = m := by rw [List.length_take]; omega
  have hword : A.Word (w.take m) := by
    refine ⟨fun hnil ↦ ?_, qa, hrun, t, hacc⟩
    rw [hnil, List.length_nil] at hlen
    omega
  have := hL _ hword
  omega

/-- With a longest token of length `L`, the token the scan commits at an offset is determined by the
next `L` bytes. -/
theorem longestMatch_window_iff {L : ℕ} (hL : A.MaxTokenLength L) {W v : List α} {c n : ℕ} {t : τ}
    (hc : c + L ≤ W.length) :
    A.LongestMatch (W.drop c ++ v) n t ↔ A.LongestMatch (W.drop c) n t := by
  have hlen : L ≤ (W.drop c).length := by rw [List.length_drop]; omega
  constructor
  · intro h
    exact h.to_prefix (List.prefix_append _ _)
      (Nat.le_trans (Match.le_of_maxTokenLength hL h.1) hlen)
  · intro h
    refine ⟨h.1.of_prefix (List.prefix_append _ _), fun m t' hm ↦ ?_⟩
    exact h.2 m t'
      (hm.to_prefix (List.prefix_append _ _) (Nat.le_trans (Match.le_of_maxTokenLength hL hm) hlen))

/-- The step of Lemma 8: from a forced gap `c` with `c + L ≤ |W|`, the end of the longest token that
is a prefix of `W[c ..)` is forced, and every gap strictly inside that token is crossed. -/
theorem Forced.step {L : ℕ} (hL : A.MaxTokenLength L) {W : List α} {c n : ℕ} {t : τ}
    (hf : A.Forced W c) (hc : c + L ≤ W.length) (hl : A.LongestMatch (W.drop c) n t) :
    A.Forced W (c + n) ∧ ∀ i, c < i → i < c + n → A.Crossed W i := by
  have hstep : ∀ u v : List α, A.Complete (u ++ W ++ v) →
      ∃ k, A.offs (u ++ W ++ v) k = u.length + c ∧
        A.offs (u ++ W ++ v) (k + 1) = u.length + c + n := by
    intro u v hx
    obtain ⟨k, hk⟩ := hf u v hx
    have hl' : A.LongestMatch ((u ++ W ++ v).drop (A.offs (u ++ W ++ v) k)) n t := by
      rw [hk, drop_occurrence u W v (by omega)]
      exact (longestMatch_window_iff hL hc).2 hl
    exact ⟨k, hk, by rw [offs_succ_of_longestMatch hl', hk]⟩
  refine ⟨fun u v hx ↦ ?_, fun i hci hin u v hx ↦ ?_⟩
  · obtain ⟨k, -, hk⟩ := hstep u v hx
    exact ⟨k + 1, by omega⟩
  · obtain ⟨k, hk, hk'⟩ := hstep u v hx
    have hcov : A.Covers (u ++ W ++ v) (u.length + c) (u.length + i) := ⟨k, hk, by omega, by omega⟩
    exact hcov.not_boundary (by omega) (Nat.le_refl _)

/-- In Lemma 8 the token `τ_i` exists because the occurrence is tokenized. -/
theorem Forced.exists_longestMatch {L : ℕ} (hL : A.MaxTokenLength L) {W : List α} {c : ℕ}
    (hf : A.Forced W c) (hc : c + L ≤ W.length) (hcW : c < W.length) (hocc : A.Occurs W) :
    ∃ n t, A.LongestMatch (W.drop c) n t := by
  obtain ⟨u, v, hx⟩ := hocc
  have hb := hf u v hx
  have hcon : A.con (u ++ W ++ v) = (u ++ W ++ v).length := hx
  have hlt : u.length + c < A.con (u ++ W ++ v) := by
    rw [hcon]
    simp only [List.length_append]
    omega
  obtain ⟨s, hs⟩ := exists_covers hlt
  have hsc : s = u.length + c := by
    rcases Nat.lt_or_ge s (u.length + c) with h | h
    · exact absurd hb (hs.not_boundary h (Nat.le_refl _))
    · exact Nat.le_antisymm hs.le h
  obtain ⟨k, hk, -, hk'⟩ := hs
  obtain ⟨n, t, hl, -⟩ :=
    exists_longestMatch_of_offs_lt (A := A) (x := u ++ W ++ v) (k := k) (by omega)
  rw [hk, hsc, drop_occurrence u W v (by omega)] at hl
  exact ⟨n, t, (longestMatch_window_iff hL hc).1 hl⟩

/-- Lemma 8 (Anchor propagation), first claim: every `c_i` is a forced gap of `W`. -/
theorem Anchor.forced {L : ℕ} (hL : A.MaxTokenLength L) {W : List α} {g c : ℕ} (hf : A.Forced W g)
    (h : Anchor A L W g c) : A.Forced W c := by
  induction h with
  | base => exact hf
  | step _ hc hl ih => exact (ih.step hL hc hl).1

/-- Lemma 8 (Anchor propagation), second claim: every gap strictly between `c_i` and `c_{i+1}` is
crossed. -/
theorem Anchor.crossed {L : ℕ} (hL : A.MaxTokenLength L) {W : List α} {g c n : ℕ} {t : τ}
    (hf : A.Forced W g) (h : Anchor A L W g c) (hc : c + L ≤ W.length)
    (hl : A.LongestMatch (W.drop c) n t) :
    ∀ i, c < i → i < c + n → A.Crossed W i :=
  ((h.forced hL hf).step hL hc hl).2

/-- Corollary 8 (Resolving width). Let `x = u W_a v` be completely tokenizable, with `W_a` forcing
its gap `g_a`, so that `a = |u| + g_a` is a boundary, and let `b > a` be a boundary with
`b + L ≤ |x|`. Then the window `x[|u| .. e)` with `e = max(b + L, |u| + |W_a|)` forces `b` at its
gap `b - |u|`, and its width is at most `(b - a) + |W_a| + L`. -/
theorem resolving_width {L : ℕ} (hL : A.MaxTokenLength L) {u Wa v : List α} {ga b e : ℕ}
    (hx : A.Complete (u ++ Wa ++ v)) (hga : ga ≤ Wa.length) (hforced : A.Forced Wa ga)
    (hb : A.Boundary (u ++ Wa ++ v) b) (hab : u.length + ga < b)
    (hbL : b + L ≤ (u ++ Wa ++ v).length) (he : e = max (b + L) (u.length + Wa.length)) :
    A.Forced (((u ++ Wa ++ v).drop u.length).take (e - u.length)) (b - u.length) ∧
      e - u.length ≤ (b - (u.length + ga)) + Wa.length + L := by
  have he1 : b + L ≤ e := he ▸ Nat.le_max_left _ _
  have he2 : u.length + Wa.length ≤ e := he ▸ Nat.le_max_right _ _
  have he3 : e ≤ (u ++ Wa ++ v).length := by
    rw [he]
    refine Nat.max_le.2 ⟨hbL, ?_⟩
    simp only [List.length_append]
    omega
  have he4 : e = b + L ∨ e = u.length + Wa.length := by
    rcases Nat.le_total (b + L) (u.length + Wa.length) with h | h
    · exact Or.inr (he ▸ Nat.max_eq_right h)
    · exact Or.inl (he ▸ Nat.max_eq_left h)
  refine ⟨?_, by omega⟩
  have hdrop : (u ++ Wa ++ v).drop u.length = Wa ++ v := by rw [List.append_assoc, List.drop_left]
  rw [hdrop]
  have hW' : (Wa ++ v).take (e - u.length) = Wa ++ v.take (e - u.length - Wa.length) := by
    rw [List.take_append, List.take_of_length_le (by omega)]
  have hlenW' : ((Wa ++ v).take (e - u.length)).length = e - u.length := by
    rw [List.length_take]
    simp only [List.length_append] at he3 ⊢
    omega
  have hsplit : u ++ Wa ++ v =
    u ++ (Wa ++ v).take (e - u.length) ++ (Wa ++ v).drop (e - u.length) := by
    rw [List.append_assoc, List.append_assoc, List.take_append_drop]
  have hd : ∀ c, c ≤ ((Wa ++ v).take (e - u.length)).length → (u ++ Wa ++ v).drop (u.length + c) =
      ((Wa ++ v).take (e - u.length)).drop c ++ (Wa ++ v).drop (e - u.length) := by
    intro c hc
    rw [hsplit, drop_occurrence _ _ _ hc]
  have hf0 : A.Forced ((Wa ++ v).take (e - u.length)) ga := hW' ▸ hforced.append_right _
  have key : ∀ k, u.length + ga ≤ A.offs (u ++ Wa ++ v) k → A.offs (u ++ Wa ++ v) k ≤ b →
      A.Forced ((Wa ++ v).take (e - u.length)) (A.offs (u ++ Wa ++ v) k - u.length) := by
    intro k
    induction k with
    | zero =>
      intro h1 _
      rw [offs_zero] at h1 ⊢
      have : ga = 0 := by omega
      simpa [this] using hf0
    | succ k ih =>
      intro h1 h2
      have hmono := offs_le_succ (A := A) (u ++ Wa ++ v) k
      rcases Nat.lt_or_ge (A.offs (u ++ Wa ++ v) k) (u.length + ga) with hlt | hge
      · -- the boundary `a` lies in `(offs k, offs (k + 1)]`, so it is `offs (k + 1)`
        obtain ⟨j, hj⟩ := hforced u v hx
        have hjk : A.offs (u ++ Wa ++ v) (k + 1) = u.length + ga := by
          rcases Nat.lt_or_ge j (k + 1) with hjlt | hjge
          · have := offs_mono (A := A) (u ++ Wa ++ v) (Nat.le_of_lt_succ hjlt)
            omega
          · have := offs_mono (A := A) (u ++ Wa ++ v) hjge
            omega
        rw [hjk, Nat.add_sub_cancel_left]
        exact hf0
      · have ihk := ih hge (by omega)
        rcases Nat.eq_or_lt_of_le hmono with heq | hlt
        · rw [← heq]
          exact ihk
        · obtain ⟨n, t, hl, hn⟩ := exists_longestMatch_of_offs_lt hlt
          have hcL : A.offs (u ++ Wa ++ v) k - u.length + L ≤
            ((Wa ++ v).take (e - u.length)).length := by
            rw [hlenW']
            omega
          have hoff : A.offs (u ++ Wa ++ v) k =
            u.length + (A.offs (u ++ Wa ++ v) k - u.length) := by omega
          rw [hoff, hd _ (by omega)] at hl
          have := (ihk.step hL hcL ((longestMatch_window_iff hL hcL).1 hl)).1
          rwa [show A.offs (u ++ Wa ++ v) k - u.length + n =
            A.offs (u ++ Wa ++ v) (k + 1) - u.length by omega]
            at this
  obtain ⟨kb, hkb⟩ := hb
  have := key kb (by omega) (by omega)
  rwa [hkb] at this

end Automaton

end SplitPoints
