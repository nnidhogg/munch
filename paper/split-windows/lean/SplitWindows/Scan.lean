module

public import SplitWindows.Exact

/-!
# The maximal-munch scan

General facts about the maximal-munch scan: a token is the longest accepted word that begins where
it does, the boundaries of the rest of an input and of a prefix that ends at a boundary, a range of
whole tokens cut out of an input, the bytes before a position inside the first token replaced by
another word that leads to the same state, the bytes after a position replaced so that an earlier
token takes the new end, and the completely tokenizable inputs as the factorizations in which every
factor is the longest match of what remains.
-/

@[expose] public section

namespace SplitPoints

namespace Automaton

universe u v w

variable {α : Type u} {σ : Type v} {τ : Type w} (A : Automaton α σ τ)

/-- A greedy factorization: every factor is a word of `X` and no accepted prefix of the rest of the
input, from the factor's start on, is longer than the factor. -/
def Greedy : List (List α) → Prop
  | [] => True
  | f :: fs => A.Word f ∧ (∀ m t, A.Match (f ++ fs.flatten) m t → m ≤ f.length) ∧ Greedy fs

variable {A}

/-! ### Boundaries along the scan -/

/-- The empty input has the boundary `0` alone. -/
theorem boundary_nil_iff {c : ℕ} : A.Boundary ([] : List α) c ↔ c = 0 := by
  constructor
  · rintro ⟨k, rfl⟩
    exact offs_of_tok_nil tok_nil k
  · rintro rfl
    exact boundary_zero _

/-- The boundaries of an input whose scan begins with a token of `n` bytes: `0`, and the boundaries
of the rest moved by `n`. -/
theorem boundary_iff_zero_or_drop {x : List α} {n : ℕ} {t : τ} (hl : A.LongestMatch x n t) {c : ℕ} :
    A.Boundary x c ↔ c = 0 ∨ (n ≤ c ∧ A.Boundary (x.drop n) (c - n)) := by
  constructor
  · rintro ⟨k, rfl⟩
    cases k with
    | zero => exact Or.inl (offs_zero x)
    | succ k =>
      rw [offs_succ hl]
      exact Or.inr ⟨Nat.le_add_right _ _, k, by omega⟩
  · rintro (rfl | ⟨hn, hb⟩)
    · exact boundary_zero x
    · have := hb.shift hl
      rwa [show n + (c - n) = c by omega] at this

/-- No boundary lies strictly inside a token. -/
theorem Boundary.le_or_ge {x : List α} {c : ℕ} (h : A.Boundary x c) (k : ℕ) :
    c ≤ A.offs x k ∨ A.offs x (k + 1) ≤ c := by
  obtain ⟨k', rfl⟩ := h
  rcases Nat.lt_or_ge k k' with hlt | hle
  · exact Or.inr (offs_mono x hlt)
  · exact Or.inl (offs_mono x hle)

/-- The cumulative lengths after the first `k` tokens are those of the rest of the input. -/
theorem offs_add_drop (x : List α) (k m : ℕ) :
    A.offs x (k + m) = A.offs x k + A.offs (x.drop (A.offs x k)) m := by
  have h := tok_drop (A := A) x k
  simp only [offs] at h ⊢
  rw [← h, List.take_add, lens_append]

/-- The committed offset splits at every boundary. -/
theorem con_eq_offs_add (x : List α) (k : ℕ) :
    A.con x = A.offs x k + A.con (x.drop (A.offs x k)) := by
  have h := tok_drop (A := A) x k
  simp only [con, offs] at h ⊢
  rw [← h, ← lens_append, List.take_append_drop]

/-- The scan restarts in `q₀` at every boundary: the boundaries of the rest of the input are the
later boundaries of the input. -/
theorem boundary_drop_iff_add {x : List α} {s : ℕ} (hs : A.Boundary x s) {c : ℕ} :
    A.Boundary (x.drop s) c ↔ A.Boundary x (s + c) := by
  obtain ⟨k, rfl⟩ := hs
  constructor
  · rintro ⟨m, rfl⟩
    exact ⟨k + m, offs_add_drop x k m⟩
  · rintro ⟨m, hm⟩
    rcases Nat.le_total k m with hkm | hmk
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
      rw [offs_add_drop] at hm
      exact ⟨d, by omega⟩
    · have := offs_mono (A := A) x hmk
      rw [show c = 0 by omega]
      exact boundary_zero _

/-- The rest of a completely tokenizable input after a boundary is completely tokenizable. -/
theorem Complete.drop_of_boundary {x : List α} (hx : A.Complete x) {s : ℕ} (hs : A.Boundary x s) :
    A.Complete (x.drop s) := by
  obtain ⟨k, rfl⟩ := hs
  have h1 := con_eq_offs_add (A := A) x k
  have h2 := offs_le_con (A := A) x k
  rw [Complete] at hx ⊢
  rw [List.length_drop]
  omega

/-- A token is the longest accepted word that begins where it does: at a boundary before the end of
a completely tokenizable input the scan emits the longest match of the rest, the token's end is a
boundary, and no boundary lies between. -/
theorem Complete.exists_longestMatch_of_boundary {x : List α} (hx : A.Complete x) {s : ℕ}
    (hs : A.Boundary x s) (hlt : s < x.length) :
    ∃ n t, A.LongestMatch (x.drop s) n t ∧ A.Boundary x (s + n) ∧ ∀ c,
      A.Boundary x c → c ≤ s ∨ s + n ≤ c := by
  have hd := hx.drop_of_boundary hs
  obtain ⟨k, rfl⟩ := hs
  rcases A.tok_cases (x.drop (A.offs x k)) with ⟨hnil, -⟩ | ⟨n, t, hl, -⟩
  · rw [Complete, con_of_tok_nil hnil, List.length_drop] at hd
    omega
  · have hk := offs_succ_of_longestMatch hl
    exact ⟨n, t, hl, ⟨k + 1, hk⟩, fun c hc ↦ hk ▸ hc.le_or_ge k⟩

/-! ### Cutting at boundaries -/

/-- The scan splits at a boundary, and the part before it is completely tokenizable. -/
theorem tok_eq_take_append_drop {x : List α} {e : ℕ} (he : A.Boundary x e) :
    A.tok x = A.tok (x.take e) ++ A.tok (x.drop e) ∧ A.Complete (x.take e) := by
  have hle : e ≤ x.length := he.le_con.trans (con_le_length x)
  have h := tok_append_of_boundary (A := A) (x := x.take e) (y := x.drop e)
    (by rw [List.take_append_drop, List.length_take, Nat.min_eq_left hle]; exact he)
  rwa [List.take_append_drop] at h

/-- The boundaries of the part of an input before one of its boundaries are the boundaries up to
there. -/
theorem boundary_take_iff {x : List α} {e : ℕ} (he : A.Boundary x e) {c : ℕ} :
    A.Boundary (x.take e) c ↔ c ≤ e ∧ A.Boundary x c := by
  have hle : e ≤ x.length := he.le_con.trans (con_le_length x)
  have hlen : (x.take e).length = e := by rw [List.length_take, Nat.min_eq_left hle]
  obtain ⟨htok, hcomp⟩ := tok_eq_take_append_drop he
  constructor
  · intro hc
    have hce : c ≤ e := by
      have := hc.le_con.trans (con_le_length _)
      omega
    refine ⟨hce, ?_⟩
    obtain ⟨l, rfl⟩ := hc
    rcases Nat.le_total l (A.tok (x.take e)).length with hl | hl
    · exact ⟨l, by rw [offs, htok, List.take_append_of_le_length hl]; rfl⟩
    · have : A.offs (x.take e) l = e := by
        rw [offs, List.take_of_length_le hl]
        exact hcomp.trans hlen
      rwa [this]
  · rintro ⟨hce, hc⟩
    obtain ⟨k, -, -, -, hk, -⟩ := prefix_stability hc (List.take_prefix e x) (by omega)
    exact ⟨k, hk⟩

/-- Cutting an input down to a range of whole tokens gives a completely tokenizable input. -/
theorem complete_slice {x : List α} {s e : ℕ} (hs : A.Boundary x s) (he : A.Boundary x e)
    (hse : s ≤ e) :
    A.Complete ((x.take e).drop s) :=
  (tok_eq_take_append_drop he).2.drop_of_boundary ((boundary_take_iff he).2 ⟨hse, hs⟩)

/-- Cutting an input down to a range of whole tokens keeps the boundaries of the range. -/
theorem boundary_slice_iff {x : List α} {s e : ℕ} (hs : A.Boundary x s) (he : A.Boundary x e)
    (hse : s ≤ e) {c : ℕ} :
    A.Boundary ((x.take e).drop s) c ↔ s + c ≤ e ∧ A.Boundary x (s + c) := by
  rw [boundary_drop_iff_add ((boundary_take_iff he).2 ⟨hse, hs⟩), boundary_take_iff he]

/-- Cutting an input down to a range of whole tokens keeps the tokens of the range. -/
theorem tok_slice {x : List α} {s e : ℕ} (hs : A.Boundary x s) (he : A.Boundary x e) (hse : s ≤ e) :
    ∃ k l, A.offs x k = s ∧ A.offs x l = e ∧
      A.tok ((x.take e).drop s) = ((A.tok x).take l).drop k := by
  have hle : e ≤ x.length := he.le_con.trans (con_le_length x)
  have hlen : (x.take e).length = e := by rw [List.length_take, Nat.min_eq_left hle]
  obtain ⟨l, hl⟩ := he
  obtain ⟨k, hk, hkl⟩ : ∃ k, A.offs x k = s ∧ k ≤ l := by
    obtain ⟨k, hk⟩ := hs
    rcases Nat.le_total k l with h | h
    · exact ⟨k, hk, h⟩
    · have := offs_mono (A := A) x h
      exact ⟨l, by omega, Nat.le_refl _⟩
  have htake : A.tok (x.take e) = (A.tok x).take l := by
    have h := tok_prefix (A := A) (List.take_prefix e x) l (by omega)
    rwa [hl, List.drop_eq_nil_of_le (Nat.le_of_eq hlen), tok_nil, List.append_nil] at h
  have hoffs : A.offs (x.take e) k = s := by
    rw [offs, htake, List.take_take, Nat.min_eq_left hkl]
    exact hk
  refine ⟨k, l, hk, hl, ?_⟩
  rw [← htake, tok_drop, hoffs]

/-! ### Replacing the bytes before a position inside the first token -/

/-- An accepted prefix that ends after `u`, read through the state `u` leads to. -/
theorem match_append_add {u r : List α} {m : ℕ} {t : τ} (hm : 0 < m) :
    A.Match (u ++ r) (u.length + m) t ↔
      m ≤ r.length ∧
        ∃ qa, (A.run A.init u).bind (fun q ↦ A.run q (r.take m)) =
        some qa ∧ A.accept qa = some t := by
  rw [Match, MatchFrom, List.take_length_add_append, run_append, List.length_append]
  constructor
  · rintro ⟨-, hle, h⟩
    exact ⟨by omega, h⟩
  · rintro ⟨hle, h⟩
    exact ⟨by omega, by omega, h⟩

/-- Replacing the bytes before a position inside the first token by another word that leads to the
same state keeps the first token's end. -/
theorem LongestMatch.replace_prefix {u u' r : List α} {d : ℕ} {t : τ}
    (h : A.run A.init u = A.run A.init u') (hl : A.LongestMatch (u ++ r) (u.length + d) t)
    (hd : 0 < d) :
    A.LongestMatch (u' ++ r) (u'.length + d) t := by
  refine ⟨?_, fun m t' hm ↦ ?_⟩
  · have := (match_append_add hd).1 hl.1
    rw [h] at this
    exact (match_append_add hd).2 this
  · rcases Nat.lt_or_ge u'.length m with hlt | hle
    swap
    · omega
    · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_lt hlt
      have he : 0 < e + 1 := Nat.succ_pos e
      rw [Nat.add_assoc] at hm
      have hm' := (match_append_add he).1 hm
      rw [← h] at hm'
      have := hl.2 _ _ ((match_append_add he).2 hm')
      omega

/-- After the first token the two inputs of `LongestMatch.replace_prefix` have the same boundaries,
counted from the end of the replaced bytes. -/
theorem boundary_replace_prefix {u u' r : List α} {d : ℕ} {t : τ}
    (h : A.run A.init u = A.run A.init u') (hl : A.LongestMatch (u ++ r) (u.length + d) t)
    (hd : 0 < d) {c : ℕ} (hc : 0 < c) :
    A.Boundary (u' ++ r) (u'.length + c) ↔ A.Boundary (u ++ r) (u.length + c) := by
  rw [boundary_iff_zero_or_drop hl, boundary_iff_zero_or_drop (hl.replace_prefix h hd),
    List.drop_length_add_append, List.drop_length_add_append,
    show u'.length + c - (u'.length + d) = c - d by omega,
      show u.length + c - (u.length + d) = c - d by omega]
  constructor
  · rintro (h0 | ⟨h1, h2⟩)
    · omega
    · exact Or.inr ⟨by omega, h2⟩
  · rintro (h0 | ⟨h1, h2⟩)
    · omega
    · exact Or.inr ⟨by omega, h2⟩

/-- Replacing the bytes before a position inside the first token by another word that leads to the
same state keeps the input completely tokenizable. -/
theorem Complete.replace_prefix {u u' r : List α} {d : ℕ} {t : τ}
    (h : A.run A.init u = A.run A.init u') (hl : A.LongestMatch (u ++ r) (u.length + d) t)
    (hd : 0 < d) (hx : A.Complete (u ++ r)) :
    A.Complete (u' ++ r) := by
  have h1 := con_of_longestMatch hl
  have h2 := con_of_longestMatch (hl.replace_prefix h hd)
  rw [List.drop_length_add_append] at h1 h2
  rw [Complete, List.length_append] at hx ⊢
  omega

/-- No boundary lies strictly inside the first token. -/
theorem not_boundary_of_lt_longestMatch {x : List α} {n : ℕ} {t : τ} (hl : A.LongestMatch x n t)
    {c : ℕ} (hc : 0 < c) (hcn : c < n) :
    ¬ A.Boundary x c := by
  rw [boundary_iff_zero_or_drop hl]
  omega

/-! ### Replacing the bytes after a position -/

/-- Let `s` be a boundary of `z v` inside `z`, and let `h` be such that the bytes of `z` from `s` on
followed by `h` are a word of `X`, while no accepted word that begins at an earlier boundary of
`z v` ends inside `h` when `h` is read in place of `v`. Then `z h` is completely tokenizable: its
tokens are the tokens of `z v` before `s` and one token from `s` to its end. -/
theorem complete_swap_tail {z v h : List α} {s : ℕ} (hs : A.Boundary (z ++ v) s)
    (hsz : s ≤ z.length) (hw : A.Word (z.drop s ++ h))
    (hno : ∀ s', A.Boundary (z ++ v) s' → s' < s → ∀ m t,
      A.Match (z.drop s' ++ h) m t → m ≤ z.length - s') :
    A.Complete (z ++ h) ∧
      ∀ c, A.Boundary (z ++ h) c ↔ (c ≤ s ∧ A.Boundary (z ++ v) c) ∨ c = (z ++ h).length := by
  obtain ⟨l, hl⟩ := hs
  induction l generalizing z s with
  | zero =>
    rw [offs_zero] at hl
    subst hl
    rw [List.drop_zero] at hw
    obtain ⟨hne, qa, hrun, t, hacc⟩ := hw
    have hlm : A.LongestMatch (z ++ h) (z ++ h).length t :=
      ⟨⟨List.length_pos_iff.2 hne, Nat.le_refl _, qa, by rwa [List.take_length],
        hacc⟩, fun m t' hm ↦ hm.le_length⟩
    have hpos := List.length_pos_iff.2 hne
    refine ⟨?_, fun c ↦ ?_⟩
    · have := con_of_longestMatch hlm
      rw [List.drop_length] at this
      rw [Complete, this]
      simp [con]
    · rw [boundary_iff_zero_or_drop hlm, List.drop_length, boundary_nil_iff]
      constructor
      · rintro (rfl | ⟨h1, h2⟩)
        · exact Or.inl ⟨Nat.le_refl _, boundary_zero _⟩
        · exact Or.inr (by omega)
      · rintro (⟨h1, -⟩ | h1)
        · exact Or.inl (by omega)
        · exact Or.inr ⟨by omega, by omega⟩
  | succ l ih =>
    rcases A.tok_cases (z ++ v) with ⟨hnil, -⟩ | ⟨n, t, hlm, -⟩
    · rw [offs_of_tok_nil hnil] at hl
      subst hl
      exact ih (Nat.zero_le _) hw
        (fun s' _ h0 ↦ absurd h0 (Nat.not_lt_zero _)) (offs_of_tok_nil hnil l)
    · rw [offs_succ hlm] at hl
      have hnpos := hlm.1.pos
      have hnz : n ≤ z.length := by omega
      have hdrop : (z ++ v).drop n = z.drop n ++ v := List.drop_append_of_le_length hnz
      have hdrop' : (z ++ h).drop n = z.drop n ++ h := List.drop_append_of_le_length hnz
      rw [hdrop] at hl
      have hzlen : (z.drop n).length = z.length - n := List.length_drop
      obtain ⟨hcomp, hbd⟩ := ih (z := z.drop n) (s := s - n) (by omega)
        (by rwa [List.drop_drop, show n + (s - n) = s by omega])
        (fun s' hs' hlt m t' hm ↦ by
          have hb : A.Boundary (z ++ v) (n + s') := (hdrop ▸ hs').shift hlm
          have := hno (n + s') hb (by omega) m t' (by rwa [List.drop_drop] at hm)
          omega)
        (by omega)
      have hlm' : A.LongestMatch (z ++ h) n t := by
        refine ⟨(hlm.1.to_prefix (List.prefix_append z v) hnz).of_prefix
          (List.prefix_append z h), fun m t' hm ↦ ?_⟩
        have hmz : m ≤ z.length := by
          have := hno 0 (boundary_zero _) (by omega) m t' (by rwa [List.drop_zero])
          omega
        exact hlm.2 m t'
          ((hm.to_prefix (List.prefix_append z h) hmz).of_prefix (List.prefix_append z v))
      refine ⟨?_, fun c ↦ ?_⟩
      · have := con_of_longestMatch hlm'
        rw [hdrop'] at this
        rw [Complete] at hcomp ⊢
        rw [this, hcomp]
        simp only [List.length_append, List.length_drop]
        omega
      · rw [boundary_iff_zero_or_drop hlm', boundary_iff_zero_or_drop hlm, hdrop, hdrop', hbd]
        simp only [List.length_append, List.length_drop]
        constructor
        · rintro (rfl | ⟨h1, ⟨h2, h3⟩ | h2⟩)
          · exact Or.inl ⟨Nat.zero_le _, Or.inl rfl⟩
          · exact Or.inl ⟨by omega, Or.inr ⟨h1, h3⟩⟩
          · exact Or.inr (by omega)
        · rintro (⟨h1, rfl | ⟨h2, h3⟩⟩ | h1)
          · exact Or.inl rfl
          · exact Or.inr ⟨h2, Or.inl ⟨by omega, h3⟩⟩
          · exact Or.inr ⟨by omega, Or.inr (by omega)⟩

/-! ### Completely tokenizable inputs as greedy factorizations -/

/-- The empty factorization is greedy. -/
@[simp] theorem greedy_nil : A.Greedy ([] : List (List α)) := trivial

/-- A factorization `f :: fs` is greedy exactly when `f` is a word of `X`, no accepted prefix of `f`
followed by the rest is longer than `f`, and `fs` is greedy. -/
theorem greedy_cons {f : List α} {fs : List (List α)} :
    A.Greedy (f :: fs) ↔
      A.Word f ∧ (∀ m t, A.Match (f ++ fs.flatten) m t → m ≤ f.length) ∧ A.Greedy fs :=
  Iff.rfl

/-- The factors of a greedy factorization are words of `X`. -/
theorem Greedy.factors {fs : List (List α)} (h : A.Greedy fs) : A.Factors fs := by
  induction fs with
  | nil => exact fun f hf ↦ absurd hf List.not_mem_nil
  | cons f fs ih =>
    intro g hg
    rcases List.mem_cons.1 hg with rfl | hg
    · exact h.1
    · exact ih h.2.2 g hg

/-- A factorization is greedy exactly when it is the scan of its word. -/
theorem greedy_iff_isScan {fs : List (List α)} : A.Greedy fs ↔ A.IsScan fs := by
  induction fs with
  | nil => simp [IsScan]
  | cons f fs ih =>
    rw [greedy_cons, ih]
    constructor
    · rintro ⟨⟨hf, qa, hrun, t, hacc⟩, hmax, hscan⟩
      have hl : A.LongestMatch (f ++ fs.flatten) f.length t :=
        ⟨⟨List.length_pos_iff.2 hf, by simp, qa, by rwa [List.take_left], hacc⟩, hmax⟩
      rw [IsScan, List.flatten_cons, tok_of_longestMatch hl, List.drop_left,
        List.map_cons, List.map_cons, hscan]
    · intro hscan
      rw [IsScan, List.flatten_cons] at hscan
      rcases A.tok_cases (f ++ fs.flatten) with ⟨hnil, -⟩ | ⟨n, t, hl, htok⟩
      · rw [hnil] at hscan
        cases hscan
      · rw [htok, List.map_cons, List.map_cons] at hscan
        obtain ⟨hn, hrest⟩ := List.cons.inj hscan
        subst hn
        rw [List.drop_left] at hrest
        obtain ⟨⟨hpos, -, qa, hrun, hacc⟩, hmax⟩ := hl
        rw [List.take_left] at hrun
        exact ⟨⟨List.length_pos_iff.1 hpos, qa, hrun, t, hacc⟩, hmax, hrest⟩

/-- The completely tokenizable inputs are the words that have a greedy factorization. -/
theorem complete_iff_exists_greedy {x : List α} :
    A.Complete x ↔ ∃ fs, A.Greedy fs ∧ fs.flatten = x := by
  constructor
  · intro hx
    obtain ⟨fs, -, hflat, hscan⟩ := hx.exists_isScan
    exact ⟨fs, greedy_iff_isScan.2 hscan, hflat⟩
  · rintro ⟨fs, hfs, rfl⟩
    exact (greedy_iff_isScan.1 hfs).complete

/-- The greedy factorization of a word is unique. -/
theorem Greedy.unique {fs fs' : List (List α)} (h : A.Greedy fs) (h' : A.Greedy fs')
    (hflat : fs.flatten = fs'.flatten) : fs = fs' := by
  refine eq_of_flatten_eq_of_lengths ?_ hflat
  rw [← greedy_iff_isScan.1 h, ← greedy_iff_isScan.1 h', hflat]

/-- The token boundaries of a greedy factorization are its factor boundaries. -/
theorem Greedy.boundary_iff {fs : List (List α)} (h : A.Greedy fs) {c : ℕ} :
    A.Boundary fs.flatten c ↔ ∃ k, (fs.take k).flatten.length = c := by
  simp only [Boundary, (greedy_iff_isScan.1 h).offs]

/-- A factorization is greedy exactly when the scan, as a relation, emits one token per factor, of
the factor's length. -/
theorem greedy_iff_tokenizes {fs : List (List α)} :
    A.Greedy fs ↔ ∃ ts, A.Tokenizes fs.flatten ts ∧ ts.map Prod.snd = fs.map List.length := by
  rw [greedy_iff_isScan, IsScan]
  constructor
  · intro h
    exact ⟨_, A.tokenizes_tok _, h⟩
  · rintro ⟨ts, hts, h⟩
    rwa [tokenizes_iff.1 hts]

/-- The rest of a greedy factorization is greedy, and so is a factorization that stops early. -/
theorem Greedy.drop {fs : List (List α)} (h : A.Greedy fs) (k : ℕ) : A.Greedy (fs.drop k) := by
  induction k generalizing fs with
  | zero => exact h
  | succ k ih =>
    cases fs with
    | nil => exact h
    | cons f fs => exact ih h.2.2

/-- The first `k` factors of a greedy factorization form a greedy factorization. -/
theorem Greedy.take {fs : List (List α)} (h : A.Greedy fs) (k : ℕ) : A.Greedy (fs.take k) := by
  induction k generalizing fs with
  | zero => exact trivial
  | succ k ih =>
    cases fs with
    | nil => exact h
    | cons f fs =>
      refine ⟨h.1, fun m t hm ↦ h.2.1 m t (hm.of_prefix ?_), ih h.2.2⟩
      exact (List.prefix_append_right_inj f).2 ⟨(fs.drop k).flatten, by rw [← List.flatten_append,
        List.take_append_drop]⟩

end Automaton

end SplitPoints
