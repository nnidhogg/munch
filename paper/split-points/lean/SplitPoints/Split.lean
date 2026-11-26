module

public import SplitPoints.Certificate

/-!
# Theorem 1, split invariance

Theorem 1 (Split invariance) and Corollary 1 (Malformed input).

Both are proved first for an input given as a first chunk followed by chunks that each begin with a
certified symbol, and then transferred to the paper's formulation with offsets
`0 = c₀ < c₁ < ⋯ < c_m = |w|`.
-/

@[expose] public section

namespace SplitPoints

universe u v w

variable {α : Type u} {σ : Type v} {τ : Type w}

/-- The chunks `w[c₀, c₁), w[c₁, c₂), …` cut by a list of offsets. -/
def slices (w : List α) : List ℕ → List (List α)
  | a :: b :: cs => (w.drop a).take (b - a) :: slices w (b :: cs)
  | _ => []

/-- Offsets `0 = c₀ < c₁ < ⋯ < c_m = |w|`. -/
def IsPartition (w : List α) (cs : List ℕ) : Prop :=
  cs.Pairwise (· < ·) ∧ cs.head? = some 0 ∧ cs.getLast? = some w.length

/-- When the offsets `a :: cs` strictly increase and end at `|w|`, the chunks they cut concatenate
to `w` with its first `a` symbols dropped. -/
theorem slices_flatten (w : List α) (a : ℕ) (cs : List ℕ) (hlt : (a :: cs).Pairwise (· < ·))
    (hlast : (a :: cs).getLast? = some w.length) : (slices w (a :: cs)).flatten = w.drop a := by
  induction cs generalizing a with
  | nil =>
    simp at hlast
    simp [slices, hlast]
  | cons b cs ih =>
    have hab : a < b := (List.pairwise_cons.1 hlt).1 b (List.mem_cons_self ..)
    rw [slices, List.flatten_cons, ih b (List.pairwise_cons.1 hlt).2 (by simpa using hlast)]
    have : w.drop b = (w.drop a).drop (b - a) := by rw [List.drop_drop]; congr 1; omega
    rw [this, List.take_append_drop]

namespace Automaton

variable (A : Automaton α σ τ)

/-- The chunk begins with a certified symbol. -/
def CertHead (y : List α) : Prop := ∃ b, y.head? = some b ∧ A.Certified b

variable {A}

/-- When the offsets `b :: cs` strictly increase and every one of them but the last holds a
certified symbol, every chunk they cut begins with a certified symbol. -/
theorem slices_certHead (w : List α) (b : ℕ) (cs : List ℕ) (hlt : (b :: cs).Pairwise (· < ·))
    (hcert : ∀ c ∈ (b :: cs).dropLast, ∃ s, w[c]? = some s ∧ A.Certified s) :
    ∀ y ∈ slices w (b :: cs), A.CertHead y := by
  induction cs generalizing b with
  | nil => simp [slices]
  | cons c cs ih =>
    have hbc : b < c := (List.pairwise_cons.1 hlt).1 c (List.mem_cons_self ..)
    intro y hy
    rw [slices] at hy
    rcases List.mem_cons.1 hy with rfl | hy
    · obtain ⟨s, hs, hcs⟩ := hcert b (by simp [List.dropLast])
      refine ⟨s, ?_, hcs⟩
      have hne : c - b ≠ 0 := by omega
      simp [List.head?_take, hne, hs]
    · exact ih c (List.pairwise_cons.1 hlt).2 (fun c' hc' ↦ hcert c' (by
        rw [List.dropLast_cons_cons]
        exact List.mem_cons_of_mem _ hc')) y hy

/-- The offsets formulation reduces to the chunk formulation. -/
theorem slices_spec {w : List α} {cs : List ℕ} (hcs : IsPartition w cs)
    (hcert : ∀ c ∈ cs.tail.dropLast, ∃ s, w[c]? = some s ∧ A.Certified s) :
    (w = [] ∧ slices w cs = []) ∨
      ∃ x rest, slices w cs = x :: rest ∧ x ++ rest.flatten = w ∧ ∀ y ∈ rest, A.CertHead y := by
  obtain ⟨hlt, hhead, hlast⟩ := hcs
  cases cs with
  | nil => simp at hhead
  | cons a cs =>
    obtain rfl : a = 0 := by simpa using hhead
    cases cs with
    | nil =>
      left
      have : w.length = 0 := by simpa using hlast.symm
      exact ⟨List.eq_nil_of_length_eq_zero this, rfl⟩
    | cons b cs =>
      right
      refine ⟨_, _, rfl, ?_, slices_certHead w b cs (List.pairwise_cons.1 hlt).2 hcert⟩
      have := slices_flatten w 0 (b :: cs) hlt hlast
      rwa [slices, List.flatten_cons, List.drop_zero] at this

/-- When `y` begins with `b`, offset `|x|` of `x` followed by the concatenation of `y :: rest` holds
`b`. -/
theorem getElem?_append_flatten_cons {x y : List α} {rest : List (List α)} {b : α}
    (h : y.head? = some b) :
    (x ++ (y :: rest).flatten)[x.length]? = some b := by
  obtain ⟨y', rfl⟩ := List.head?_eq_some_iff.1 h
  simp

/-- Theorem 1 over chunks: if every chunk after the first begins with a certified symbol and the
whole input is completely tokenizable, the scan of the whole is the concatenation of the scans of
the chunks. -/
theorem tok_chunks (x : List α) (rest : List (List α)) (hcert : ∀ y ∈ rest, A.CertHead y)
    (hw : A.Complete (x ++ rest.flatten)) :
    A.tok (x ++ rest.flatten) = A.tok x ++ (rest.map A.tok).flatten := by
  induction rest generalizing x with
  | nil => simp
  | cons y rest ih =>
    obtain ⟨b, hhead, hb⟩ := hcert y (List.mem_cons_self ..)
    obtain ⟨htok, hx⟩ :=
      tok_append_of_boundary (hb.boundary hw (getElem?_append_flatten_cons hhead))
    have hy : A.Complete (y ++ rest.flatten) := by
      rw [Complete, con, htok, lens_append, List.length_append] at hw
      rw [Complete, con] at hx
      rw [Complete, con, ← List.flatten_cons]
      omega
    rw [htok, List.flatten_cons, ih y (fun z hz ↦ hcert z (List.mem_cons_of_mem _ hz)) hy]
    simp

/-- When every word of `pre` is completely tokenizable, the lengths of all their tokens add up to
the length of their concatenation. -/
theorem lens_flatten_of_complete {pre : List (List α)} (h : ∀ y ∈ pre, A.Complete y) :
    lens (pre.map A.tok).flatten = pre.flatten.length := by
  induction pre with
  | nil => simp
  | cons y pre ih =>
    have hy : lens (A.tok y) = y.length := h y (List.mem_cons_self ..)
    simp [hy, ih fun z hz ↦ h z (List.mem_cons_of_mem _ hz)]

/-- Corollary 1 over chunks: when the serial scan fails, the chunks split as fully consumed chunks
`pre`, the chunk `z` containing the failure, and the chunks `post` after it; the serial stream is
the streams of `pre` followed by the stream of `z`, which halts short of its end. -/
theorem tok_chunks_malformed (x : List α) (rest : List (List α)) (hcert : ∀ y ∈ rest, A.CertHead y)
    (hw : A.con (x ++ rest.flatten) < (x ++ rest.flatten).length) :
    ∃ pre z post, x :: rest = pre ++ z :: post ∧ (∀ y ∈ pre, A.Complete y) ∧
      A.tok (x ++ rest.flatten) = (pre.map A.tok).flatten ++ A.tok z ∧ A.con z < z.length := by
  induction rest generalizing x with
  | nil => exact ⟨[], x, [], rfl, by simp, by simp, by simpa using hw⟩
  | cons y rest ih =>
    by_cases hlt : A.con (x ++ (y :: rest).flatten) < x.length
    · have htok :=
        tok_prefix_of_con_le (A := A) (List.prefix_append x (y :: rest).flatten) (Nat.le_of_lt hlt)
      exact ⟨[], x, y :: rest, rfl, by simp, by simp [htok], by rw [con, htok]; exact hlt⟩
    · obtain ⟨b, hhead, hb⟩ := hcert y (List.mem_cons_self ..)
      have hbd : A.Boundary (x ++ (y :: rest).flatten) x.length := by
        by_cases heq : A.con (x ++ (y :: rest).flatten) = x.length
        · exact heq ▸ boundary_con _
        · exact hb.boundary_of_lt_con (by omega) (getElem?_append_flatten_cons hhead)
      obtain ⟨htok, hx⟩ := tok_append_of_boundary hbd
      have hr : A.con (y ++ rest.flatten) < (y ++ rest.flatten).length := by
        rw [con, htok, lens_append, List.length_append] at hw
        rw [Complete, con] at hx
        rw [con, ← List.flatten_cons]
        omega
      obtain ⟨pre, z, post, hsplit, hpre, htokr, hz⟩ :=
        ih y (fun z hz ↦ hcert z (List.mem_cons_of_mem _ hz)) hr
      refine ⟨x :: pre, z, post, by rw [List.cons_append, hsplit], ?_, ?_, hz⟩
      · intro y' hy'
        rcases List.mem_cons.1 hy' with rfl | hy'
        · exact hx
        · exact hpre y' hy'
      · rw [htok, List.flatten_cons, htokr]
        simp

/-- Theorem 1 (Split invariance), with offsets. -/
theorem split_invariance {w : List α} (hw : A.Complete w) {cs : List ℕ} (hcs : IsPartition w cs)
    (hcert : ∀ c ∈ cs.tail.dropLast, ∃ b, w[c]? = some b ∧ A.Certified b) :
    A.tok w = ((slices w cs).map A.tok).flatten := by
  rcases slices_spec hcs hcert with ⟨rfl, hnil⟩ | ⟨x, rest, hsl, rfl, hrest⟩
  · simp [hnil]
  · rw [hsl, tok_chunks x rest hrest hw]
    simp

/-- Corollary 1 (Malformed input), with offsets. The chunks split as `pre`, the chunk `z` that
contains the offset `con(w)` of the first failure, and `post`. Every chunk of `pre` is fully
consumed, the serial stream is the streams of `pre` followed by the stream of `z`, the scan of `z`
halts at the offset where the serial scan halts, and the serial stream is a prefix of the
concatenation of all chunk streams. -/
theorem malformed_input {w : List α} (hw : A.con w < w.length) {cs : List ℕ}
    (hcs : IsPartition w cs) (hcert : ∀ c ∈ cs.tail.dropLast, ∃ b, w[c]? = some b ∧ A.Certified b) :
    ∃ pre z post, slices w cs = pre ++ z :: post ∧
      pre.flatten.length ≤ A.con w ∧ A.con w < pre.flatten.length + z.length ∧
      (∀ y ∈ pre, A.Complete y) ∧
      A.tok w = (pre.map A.tok).flatten ++ A.tok z ∧
      pre.flatten.length + A.con z = A.con w ∧
      A.tok w <+: ((slices w cs).map A.tok).flatten := by
  rcases slices_spec hcs hcert with ⟨rfl, _⟩ | ⟨x, rest, hsl, rfl, hrest⟩
  · simp at hw
  · obtain ⟨pre, z, post, hsplit, hpre, htok, hz⟩ := tok_chunks_malformed x rest hrest hw
    have hcon : pre.flatten.length + A.con z = A.con (x ++ rest.flatten) := by
      rw [con, con, htok, lens_append, lens_flatten_of_complete hpre]
    refine ⟨pre, z, post, by rw [hsl, hsplit], by omega, by omega, hpre, htok, hcon, ?_⟩
    rw [hsl, hsplit, htok]
    simp

end Automaton

end SplitPoints
