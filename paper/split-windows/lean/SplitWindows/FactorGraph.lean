module

public import SplitWindows.Examples
public import SplitWindows.MarkedGraph
public import SplitWindows.Semantics

/-!
# The factorization graph

Section 9.4: the factorization graph `Φ`, the second of the two marked graphs that carry the
decision of global completeness.

`A.phi` is a marked graph over the live states of the token automaton and a fresh boundary `⊥`
(`none`). It has an unmarked edge `p --b--> δ(p, b)` for every live transition and, for every byte
`b` with `δ(q₀, b)` live, a marked edge `p --b--> δ(q₀, b)` from every accepting live `p` and from
`⊥`. Its initial state is `⊥` and its final states are the accepting live states.

`factorMarks fs` marks the factor starts of a factorization `fs`. The accepting paths of `Φ` are
exactly the factorizations of the non-empty words of `X*` (`phi_accepts_iff`), its paths between
retained states are exactly the factors of those words with the factor starts they contain marked
(`phi_spelled_iff`), and a candidate `(W, o)` is in `Bad_Φ` exactly when some factorization of a
word of `X*` that contains `W` covers the last byte of the occurrence from somewhere other than `o`
(`phi_bad_iff`), which by Theorem 8 is a pair of the cloud of `W` with an origin other than `o`
(`phi_bad_iff_cloud`). The retained states number at most `n + 1`, for `n` live states.
-/

@[expose] public section

namespace SplitPoints

universe u v w

/-! ### The marks of a factorization -/

/-- The marks of one factor of `n` bytes: its first byte is marked and no other is. -/
def tokenMarks : ℕ → List Bool
  | 0 => []
  | n + 1 => true :: List.replicate n false

/-- The marks of a factorization: a byte is marked when a factor begins at it. -/
def factorMarks {α : Type u} (fs : List (List α)) : List Bool :=
  fs.flatMap fun f ↦ tokenMarks f.length

/-- The marks of one factor of `n` bytes form a list of length `n`. -/
@[simp] theorem length_tokenMarks (n : ℕ) : (tokenMarks n).length = n := by
  cases n <;> simp [tokenMarks]

/-- Among the marks of one factor of `n` bytes, the mark at an index `g < n` is set exactly when
`g = 0`. -/
theorem getElem?_tokenMarks {n g : ℕ} (hg : g < n) : (tokenMarks n)[g]? = some true ↔ g = 0 := by
  cases n with
  | zero => omega
  | succ n =>
    cases g with
    | zero => simp [tokenMarks]
    | succ g => simp [tokenMarks, List.getElem?_replicate]

section Marks

variable {α : Type u}

/-- The empty factorization has no marks. -/
@[simp] theorem factorMarks_nil : factorMarks ([] : List (List α)) = [] := rfl

/-- The marks of `f :: fs` are the marks of the factor `f` followed by the marks of `fs`. -/
theorem factorMarks_cons (f : List α) (fs : List (List α)) :
    factorMarks (f :: fs) = tokenMarks f.length ++ factorMarks fs := List.flatMap_cons

/-- The marks of a factorization that begins with the factor `b :: g` are a set mark, `|g|` unset
marks, and the marks of the remaining factors. -/
theorem factorMarks_cons_cons (b : α) (g : List α) (fs : List (List α)) :
    factorMarks ((b :: g) :: fs) = true :: (List.replicate g.length false ++ factorMarks fs) := by
  rw [factorMarks_cons]
  rfl

/-- A factorization has one mark per byte. -/
@[simp] theorem length_factorMarks (fs : List (List α)) :
    (factorMarks fs).length = fs.flatten.length := by
  induction fs with
  | nil => rfl
  | cons f fs ih => rw
      [factorMarks_cons, List.length_append, ih, length_tokenMarks, List.flatten_cons,
      List.length_append]

open Automaton in
/-- The factor that contains an offset, read off the first factor: the offset lies in the first
factor, which begins at `0`, or in a factor of the rest. -/
theorem factorAt_cons {f : List α} {fs : List (List α)} {s p : ℕ} :
    FactorAt (f :: fs) s p ↔
      (s = 0 ∧ p < f.length) ∨
        (f.length ≤ s ∧ f.length ≤ p ∧ FactorAt fs (s - f.length) (p - f.length)) := by
  constructor
  · rintro ⟨pre, g, post, heq, hs, h1, h2⟩
    cases pre with
    | nil =>
      obtain ⟨rfl, -⟩ := List.cons.inj heq
      exact Or.inl ⟨hs.symm, by simpa [← hs] using h2⟩
    | cons f' pre =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj heq
      rw [List.flatten_cons, List.length_append] at hs
      exact Or.inr ⟨by omega, by omega, pre, g, post, rfl, by omega, by omega, by omega⟩
  · rintro (⟨rfl, hp⟩ | ⟨hs, hp, pre, g, post, rfl, hs', h1, h2⟩)
    · exact ⟨[], f, fs, rfl, rfl, Nat.zero_le _, by simpa using hp⟩
    · exact ⟨f :: pre, g, post, rfl,
        by rw [List.flatten_cons, List.length_append]; omega, by omega, by omega⟩

open Automaton in
/-- In a factorization into non-empty factors, the marked bytes are the factor starts. -/
theorem getElem?_factorMarks {fs : List (List α)} (hne : ∀ f ∈ fs, f ≠ []) (g : ℕ) :
    (factorMarks fs)[g]? = some true ↔ FactorAt fs g g := by
  induction fs generalizing g with
  | nil =>
    simp only [factorMarks_nil, List.getElem?_nil, reduceCtorEq, false_iff]
    rintro ⟨pre, f, post, h, -⟩
    simp at h
  | cons f fs ih =>
    have hf : 0 < f.length := List.length_pos_iff.2 (hne f List.mem_cons_self)
    rw [factorMarks_cons, factorAt_cons]
    by_cases hg : g < f.length
    · rw [List.getElem?_append_left (by simpa using hg), getElem?_tokenMarks hg]
      constructor
      · rintro rfl
        exact Or.inl ⟨rfl, hf⟩
      · rintro (⟨h, -⟩ | ⟨h, -⟩)
        · exact h
        · omega
    · rw [List.getElem?_append_right (by simpa using hg), length_tokenMarks,
        ih (fun f' hf' ↦ hne f' (List.mem_cons_of_mem _ hf'))]
      constructor
      · exact fun h ↦ Or.inr ⟨by omega, by omega, h⟩
      · rintro (⟨-, h⟩ | ⟨-, -, h⟩)
        · omega
        · exact h

/-- Two lists of marks are equal exactly when they have the same length and the same marked bytes.
-/
theorem marks_eq_iff {l l' : List Bool} :
    l = l' ↔ l.length = l'.length ∧ ∀ g, g < l'.length →
      (l[g]? = some true ↔ l'[g]? = some true) := by
  constructor
  · rintro rfl
    exact ⟨rfl, fun _ _ ↦ Iff.rfl⟩
  · rintro ⟨hlen, hall⟩
    refine List.ext_getElem? fun g ↦ ?_
    by_cases hg : g < l'.length
    · have h₁ := hall g hg
      rw [List.getElem?_eq_getElem hg, List.getElem?_eq_getElem (hlen ▸ hg)] at h₁ ⊢
      simp only [Option.some.injEq] at h₁ ⊢
      rwa [Bool.eq_iff_iff]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-- The marks of a factorization of `u W v`, cut to the occurrence of `W`, are one per byte of `W`.
-/
theorem length_take_drop_factorMarks {fs : List (List α)} {u W v : List α}
    (hflat : fs.flatten = u ++ W ++ v) :
    (((factorMarks fs).drop u.length).take W.length).length = W.length := by
  rw [List.length_take, List.length_drop, length_factorMarks, hflat]
  simp only [List.length_append]
  omega

open Automaton in
/-- The marks of a factorization, cut to an occurrence of a window, mark the factor starts in it. -/
theorem getElem?_take_drop_factorMarks {fs : List (List α)} (hne : ∀ f ∈ fs, f ≠ []) (u : List α)
    {W : List α} {j : ℕ} (hj : j < W.length) :
    (((factorMarks fs).drop u.length).take W.length)[j]? = some true ↔
      FactorAt fs (u.length + j) (u.length + j) := by
  rw [List.getElem?_take_of_lt hj, List.getElem?_drop, getElem?_factorMarks hne]

open Automaton in
/-- The marks of a factorization, cut to an occurrence of a window, have origin `o` exactly when the
factor that contains the last byte of the occurrence begins `o` bytes into it. -/
theorem hasOrigin_factorMarks_iff {fs : List (List α)} (hne : ∀ f ∈ fs, f ≠ []) {u W v : List α}
    (hflat : fs.flatten = u ++ W ++ v) {o : ℕ} (ho : o < W.length) :
    HasOrigin (((factorMarks fs).drop u.length).take W.length) o ↔
      FactorAt fs (u.length + o) (u.length + W.length - 1) := by
  have hget : ∀ j, j < W.length →
      ((((factorMarks fs).drop u.length).take W.length)[j]? = some true ↔
        FactorAt fs (u.length + j) (u.length + j)) :=
    fun j hj ↦ getElem?_take_drop_factorMarks hne u hj
  have hlen := length_take_drop_factorMarks hflat
  rw [hasOrigin_iff, hlen, hget o ho]
  constructor
  · rintro ⟨hstart, hlater⟩
    have hp : u.length + W.length - 1 < fs.flatten.length := by
      rw [hflat]
      simp only [List.length_append]
      omega
    obtain ⟨s, hs⟩ := exists_factorAt hp
    obtain ⟨pre, f, post, rfl, rfl, h1, h2⟩ := id hs
    rcases Nat.lt_trichotomy pre.flatten.length (u.length + o) with hlt | heq | hgt
    · have h' : FactorAt (pre ++ f :: post) pre.flatten.length (u.length + o) :=
        ⟨pre, f, post, rfl, rfl, by omega, by omega⟩
      exact absurd (h'.unique hstart) (by omega)
    · exact heq ▸ hs
    · have h' : FactorAt (pre ++ f :: post) pre.flatten.length pre.flatten.length :=
        ⟨pre, f, post, rfl, rfl, le_rfl, by omega⟩
      have hj :=
        (hget (pre.flatten.length - u.length) (by omega)).2
          (by rwa [Nat.add_sub_cancel' (by omega)])
      exact absurd hj (hlater _ (by omega) (by omega))
  · rintro ⟨pre, f, post, rfl, hs, h1, h2⟩
    refine ⟨⟨pre, f, post, rfl, hs, le_rfl, by omega⟩, fun j hj hoj hmark ↦ ?_⟩
    have h' : FactorAt (pre ++ f :: post) pre.flatten.length (u.length + j) :=
      ⟨pre, f, post, rfl, rfl, by omega, by omega⟩
    exact absurd (h'.unique ((hget j hj).1 hmark)) (by omega)

/-- A list cut into three parts of given lengths. -/
theorem eq_take_append_take_drop_append_drop {β : Type*} (l : List β) (i k : ℕ) :
    l = l.take i ++ (l.drop i).take k ++ l.drop (i + k) := by
  rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]

end Marks

namespace Automaton

open MarkedGraph

variable {α : Type u} {σ : Type v} {τ : Type w} (A : Automaton α σ τ)

/-! ### The graph -/

/-- A state of `Φ` at which a factor may begin: the fresh boundary or an accepting live state. -/
def PhiStart (s : Option σ) : Prop := s = none ∨ ∃ p, s = some p ∧ A.Live p ∧ A.Accepting p

/-- The graph `Φ`. Its states are the live states and the fresh boundary `none`. An unmarked edge
goes from a live `p` on `b` to `δ(p, b)` when that is live, and for every byte `b` with `δ(q₀, b)`
live a marked edge goes to `δ(q₀, b)` from every accepting live state and from the fresh boundary.
The initial state is the fresh boundary and the final states are the accepting live states. -/
def phi : MarkedGraph α Bool (Option σ) where
  Edge s b m t := ∃ q, A.Live q ∧ t = some q ∧
    ((m = false ∧ ∃ p, s = some p ∧ A.Live p ∧ A.step p b = some q) ∨
      (m = true ∧ A.step A.init b = some q ∧ A.PhiStart s))
  Init s := s = none
  Final s := ∃ p, s = some p ∧ A.Live p ∧ A.Accepting p

variable {A}

/-- Every final state of `Φ` is a state at which a factor may begin. -/
theorem phi_final_start {s : Option σ} (h : A.phi.Final s) : A.PhiStart s := Or.inr h

/-- The unmarked edges are the live transitions. -/
theorem phi_edge_false_iff {s t : Option σ} {b : α} :
    A.phi.Edge s b false t ↔
      ∃ p q, s = some p ∧ t = some q ∧ A.Live p ∧ A.Live q ∧ A.step p b = some q := by
  constructor
  · rintro ⟨q, hq, rfl, ⟨-, p, rfl, hp, hstep⟩ | ⟨h, -⟩⟩
    · exact ⟨p, q, rfl, rfl, hp, hq, hstep⟩
    · exact absurd h (by simp)
  · rintro ⟨p, q, rfl, rfl, hp, hq, hstep⟩
    exact ⟨q, hq, rfl, Or.inl ⟨rfl, p, rfl, hp, hstep⟩⟩

/-- The marked edges begin a factor: they leave the fresh boundary or an accepting live state and
enter the live state `δ(q₀, b)`. -/
theorem phi_edge_true_iff {s t : Option σ} {b : α} :
    A.phi.Edge s b true t ↔
      ∃ q, t = some q ∧ A.Live q ∧ A.step A.init b = some q ∧ A.PhiStart s := by
  constructor
  · rintro ⟨q, hq, rfl, ⟨h, -⟩ | ⟨-, hstep, hs⟩⟩
    · exact absurd h (by simp)
    · exact ⟨q, rfl, hq, hstep, hs⟩
  · rintro ⟨q, rfl, hq, hstep, hs⟩
    exact ⟨q, hq, rfl, Or.inr ⟨rfl, hstep, hs⟩⟩

/-- A word of `X` is a live run from the initial state to an accepting live state. -/
theorem Word.liveRun {f : List α} (h : A.Word f) :
    ∃ q, A.LiveRun A.init f q ∧ A.Live q ∧ A.Accepting q := by
  obtain ⟨-, q, hrun, hacc⟩ := h
  exact ⟨q, liveRun_of_run A.reachable_init hrun hacc.coAcc, ⟨⟨f, hrun⟩, hacc.coAcc⟩, hacc⟩

/-! ### From factorizations to paths -/

/-- A live run from a live state is an unmarked path. -/
theorem phi_path_liveRun {p q : σ} {g : List α} (hp : A.Live p) (h : A.LiveRun p g q) :
    A.phi.Path (some p) g (List.replicate g.length false) (some q) := by
  induction g generalizing p with
  | nil =>
    obtain rfl : p = q := h
    rfl
  | cons b g ih =>
    obtain ⟨r, hstep, hr, hrest⟩ := h
    exact ⟨some r, phi_edge_false_iff.2 ⟨p, r, rfl, rfl, hp, hr, hstep⟩, ih hr hrest⟩

/-- A factor read in one go: from the fresh boundary or an accepting live state, a word of `X` is a
path that is marked at its first byte only and ends in a final state. -/
theorem phi_path_word {s : Option σ} {f : List α} (hs : A.PhiStart s) (hf : A.Word f) :
    ∃ t, A.phi.Final t ∧ A.phi.Path s f (tokenMarks f.length) t := by
  obtain ⟨q, hrun, hq, hacc⟩ := hf.liveRun
  cases f with
  | nil => exact absurd rfl hf.1
  | cons b g =>
    obtain ⟨r, hstep, hr, hrest⟩ := hrun
    exact ⟨some q, ⟨q, rfl, hq, hacc⟩, some r,
      phi_edge_true_iff.2 ⟨r, rfl, hr, hstep, hs⟩, phi_path_liveRun hr hrest⟩

/-- A factorization read from the fresh boundary or an accepting live state is a path with the
factor starts marked, and it ends in a final state when the factorization is not empty. -/
theorem phi_path_factors {s : Option σ} {fs : List (List α)} (hs : A.PhiStart s)
    (hfs : A.Factors fs) :
    ∃ t, (fs ≠ [] → A.phi.Final t) ∧ A.PhiStart t ∧ A.phi.Path s fs.flatten (factorMarks fs) t := by
  induction fs generalizing s with
  | nil => exact ⟨s, fun h ↦ absurd rfl h, hs, rfl⟩
  | cons f fs ih =>
    obtain ⟨r, hr, hpath⟩ := phi_path_word hs (hfs f List.mem_cons_self)
    obtain ⟨t, ht, hst, hrest⟩ := ih (phi_final_start hr) fun f' hf' ↦
      hfs f' (List.mem_cons_of_mem _ hf')
    refine ⟨t, fun _ ↦ ?_, hst, ?_⟩
    · by_cases hnil : fs = []
      · subst hnil
        obtain rfl : r = t := hrest
        exact hr
      · exact ht hnil
    · rw [List.flatten_cons, factorMarks_cons]
      exact hpath.append hrest

/-! ### From paths to factorizations -/

/-- A path from a live state to a final state finishes the factor in progress, unmarked, and then
reads a factorization with its factor starts marked. -/
theorem phi_path_some {p : σ} {w : List α} {ms : List Bool} {t : Option σ}
    (h : A.phi.Path (some p) w ms t) (ht : A.phi.Final t) :
    ∃ g fs p', w = g ++ fs.flatten ∧
      ms = List.replicate g.length false ++ factorMarks fs ∧ A.Factors fs ∧
      A.LiveRun p g p' ∧ A.Live p' ∧ A.Accepting p' := by
  induction w generalizing p ms with
  | nil =>
    obtain ⟨rfl, rfl⟩ := path_nil_iff.1 h
    obtain ⟨p', hp', hlive, hacc⟩ := ht
    obtain rfl : p = p' := Option.some.inj hp'
    exact ⟨[], [], p, rfl, rfl, fun f hf ↦ by simp at hf, rfl, hlive, hacc⟩
  | cons b w ih =>
    obtain ⟨m, ms', r, rfl, he, hr⟩ := path_cons_iff.1 h
    cases m with
    | false =>
      obtain ⟨p₀, q, hp₀, rfl, -, hq, hstep⟩ := phi_edge_false_iff.1 he
      obtain rfl : p = p₀ := Option.some.inj hp₀
      obtain ⟨g, fs, p', rfl, rfl, hfs, hrun, hlive, hacc⟩ := ih hr
      exact ⟨b :: g, fs, p', rfl, rfl, hfs, ⟨q, hstep, hq, hrun⟩, hlive, hacc⟩
    | true =>
      obtain ⟨q, rfl, hq, hstep, hs⟩ := phi_edge_true_iff.1 he
      obtain ⟨g, fs, p', rfl, rfl, hfs, hrun, hlive, hacc⟩ := ih hr
      have hp : A.Live p ∧ A.Accepting p := by
        rcases hs with hs | ⟨p₀, hp₀, h₁, h₂⟩
        · exact absurd hs (by simp)
        · obtain rfl : p = p₀ := Option.some.inj hp₀
          exact ⟨h₁, h₂⟩
      have hword : A.Word (b :: g) :=
        ⟨List.cons_ne_nil _ _, p', A.run_cons_eq_some.2 ⟨q, hstep, hrun.run⟩, hacc⟩
      refine ⟨[], (b :: g) :: fs, p, by simp,
        by rw [factorMarks_cons_cons]; rfl, ?_, rfl, hp.1, hp.2⟩
      intro f hf
      rcases List.mem_cons.1 hf with rfl | hf
      · exact hword
      · exact hfs f hf

/-- A path from the fresh boundary to a final state reads a non-empty factorization with its factor
starts marked. -/
theorem phi_path_none {w : List α} {ms : List Bool} {t : Option σ} (h : A.phi.Path none w ms t)
    (ht : A.phi.Final t) : ∃ fs, fs ≠ [] ∧ A.Factors fs ∧ fs.flatten = w ∧ ms = factorMarks fs := by
  cases w with
  | nil =>
    obtain ⟨-, rfl⟩ := path_nil_iff.1 h
    obtain ⟨p, hp, -⟩ := ht
    exact absurd hp (by simp)
  | cons b w =>
    obtain ⟨m, ms', r, rfl, he, hr⟩ := path_cons_iff.1 h
    cases m with
    | false =>
      obtain ⟨p₀, q, hp₀, -⟩ := phi_edge_false_iff.1 he
      exact absurd hp₀ (by simp)
    | true =>
      obtain ⟨q, rfl, hq, hstep, -⟩ := phi_edge_true_iff.1 he
      obtain ⟨g, fs, p', rfl, rfl, hfs, hrun, hlive, hacc⟩ := phi_path_some hr ht
      have hword : A.Word (b :: g) :=
        ⟨List.cons_ne_nil _ _, p', A.run_cons_eq_some.2 ⟨q, hstep, hrun.run⟩, hacc⟩
      refine ⟨(b :: g) :: fs, List.cons_ne_nil _ _, ?_, by simp, by rw [factorMarks_cons_cons]⟩
      intro f hf
      rcases List.mem_cons.1 hf with rfl | hf
      · exact hword
      · exact hfs f hf

/-! ### The language of `Φ` -/

/-- Every factor of a factorization into words of `X` is non-empty. -/
theorem Factors.ne_nil {fs : List (List α)} (h : A.Factors fs) : ∀ f ∈ fs, f ≠ [] :=
  fun f hf ↦ (h f hf).1

/-- A factorization into words of `X` is empty exactly when the word it spells is. -/
theorem Factors.flatten_eq_nil_iff {fs : List (List α)} (h : A.Factors fs) :
    fs.flatten = [] ↔ fs = [] := by
  cases fs with
  | nil => simp
  | cons f fs =>
    have := h.ne_nil f List.mem_cons_self
    simp [this]

/-- The accepting paths of `Φ` are exactly the non-empty factorizations into words of `X`, with the
factor starts marked. -/
theorem phi_accepts_iff_ne_nil {x : List α} {ms : List Bool} :
    A.phi.Accepts x ms ↔ ∃ fs, fs ≠ [] ∧ A.Factors fs ∧ fs.flatten = x ∧ ms = factorMarks fs := by
  constructor
  · rintro ⟨s, t, hs, ht, h⟩
    obtain rfl : s = none := hs
    exact phi_path_none h ht
  · rintro ⟨fs, hne, hfs, rfl, rfl⟩
    obtain ⟨t, ht, -, h⟩ := phi_path_factors (Or.inl rfl) hfs
    exact ⟨none, t, rfl, ht hne, h⟩

/-- The accepting paths of `Φ` are exactly the factorizations of the non-empty words of `X*`: an
accepting path spells `x` with the marks `ms` exactly when `x` is not empty and some factorization
of `x` into words of `X` has its factor starts at the marked bytes. -/
theorem phi_accepts_iff {x : List α} {ms : List Bool} :
    A.phi.Accepts x ms ↔ x ≠ [] ∧ ∃ fs, A.Factors fs ∧ fs.flatten = x ∧ ms = factorMarks fs := by
  rw [phi_accepts_iff_ne_nil]
  constructor
  · rintro ⟨fs, hne, hfs, rfl, rfl⟩
    exact ⟨fun h ↦ hne (hfs.flatten_eq_nil_iff.1 h), fs, hfs, rfl, rfl⟩
  · rintro ⟨hx, fs, hfs, rfl, rfl⟩
    exact ⟨fs, fun h ↦ hx (hfs.flatten_eq_nil_iff.2 h), hfs, rfl, rfl⟩

/-- The accepting paths with the marks read byte by byte: `ms` has one mark per byte of `x`, and the
mark at a byte is set exactly when a factor of the factorization begins there. -/
theorem phi_accepts_iff_forall {x : List α} {ms : List Bool} :
    A.phi.Accepts x ms ↔ x ≠ [] ∧ ∃ fs, A.Factors fs ∧ fs.flatten = x ∧ ms.length = x.length ∧
      ∀ g, g < x.length → (ms[g]? = some true ↔ FactorAt fs g g) := by
  rw [phi_accepts_iff]
  refine and_congr_right fun _ ↦ exists_congr fun fs ↦ and_congr_right fun hfs ↦
    and_congr_right fun hflat ↦ ?_
  rw [marks_eq_iff, length_factorMarks, hflat]
  exact and_congr_right fun _ ↦ forall_congr' fun g ↦ imp_congr_right fun _ ↦
    iff_congr Iff.rfl (getElem?_factorMarks hfs.ne_nil g)

/-- The words `Φ` accepts are the non-empty words of `X*`. -/
theorem phi_acceptsWord_iff {x : List α} : A.phi.AcceptsWord x ↔ x ≠ [] ∧ A.InStar x := by
  constructor
  · rintro ⟨ms, h⟩
    obtain ⟨hx, fs, hfs, hflat, -⟩ := phi_accepts_iff.1 h
    exact ⟨hx, fs, hfs, hflat⟩
  · rintro ⟨hx, fs, hfs, hflat⟩
    exact ⟨_, phi_accepts_iff.2 ⟨hx, fs, hfs, hflat, rfl⟩⟩

/-- The paths of `Φ` between retained states are exactly the factors of the non-empty words of `X*`,
with the factor starts they contain marked: such a path spells `W` with the marks `ms` exactly when
some non-empty factorization of a word `u W v` into words of `X` has the marks `ms` on the bytes of
the occurrence. -/
theorem phi_spelled_iff {W : List α} {ms : List Bool} :
    A.phi.Spelled W ms ↔ ∃ (u v : List α) (fs : List (List α)), fs ≠ [] ∧ A.Factors fs ∧
      fs.flatten = u ++ W ++ v ∧ ms = ((factorMarks fs).drop u.length).take W.length := by
  rw [spelled_iff]
  constructor
  · rintro ⟨u, v, mu, mv, hmu, hms, hacc⟩
    obtain ⟨fs, hne, hfs, hflat, heq⟩ := phi_accepts_iff_ne_nil.1 hacc
    refine ⟨u, v, fs, hne, hfs, hflat, ?_⟩
    rw [← heq, ← hmu, List.append_assoc, List.drop_left, ← hms, List.take_left]
  · rintro ⟨u, v, fs, hne, hfs, hflat, rfl⟩
    have hlen : (factorMarks fs).length = u.length + W.length + v.length := by
      rw [length_factorMarks, hflat]
      simp only [List.length_append]
    refine ⟨u, v, (factorMarks fs).take u.length,
      (factorMarks fs).drop (u.length + W.length), ?_, ?_, ?_⟩
    · rw [List.length_take]
      omega
    · rw [List.length_take, List.length_drop]
      omega
    · rw [← eq_take_append_take_drop_append_drop]
      exact phi_accepts_iff_ne_nil.2 ⟨fs, hne, hfs, hflat, rfl⟩

/-- The paths between retained states with the marks read byte by byte: `ms` has one mark per byte
of `W`, and the mark at a byte is set exactly when a factor of the factorization begins there. -/
theorem phi_spelled_iff_forall {W : List α} {ms : List Bool} :
    A.phi.Spelled W ms ↔ ∃ (u v : List α) (fs : List (List α)), fs ≠ [] ∧ A.Factors fs ∧
      fs.flatten = u ++ W ++ v ∧ ms.length = W.length ∧
      ∀ g, g < W.length → (ms[g]? = some true ↔ FactorAt fs (u.length + g) (u.length + g)) := by
  rw [phi_spelled_iff]
  refine exists_congr fun u ↦ exists_congr fun v ↦ exists_congr fun fs ↦ and_congr_right fun _ ↦
    and_congr_right fun hfs ↦ and_congr_right fun hflat ↦ ?_
  rw [marks_eq_iff, length_take_drop_factorMarks hflat]
  exact and_congr_right fun _ ↦ forall_congr' fun g ↦ imp_congr_right fun hg ↦
    iff_congr Iff.rfl (getElem?_take_drop_factorMarks hfs.ne_nil u hg)

/-- A factorization of a word that contains a non-empty window is not empty. -/
theorem ne_nil_of_flatten_eq {fs : List (List α)} {u W v : List α}
    (hflat : fs.flatten = u ++ W ++ v) (hW : W ≠ []) :
    fs ≠ [] := by
  rintro rfl
  simp only [List.flatten_nil, List.append_assoc, List.nil_eq, List.append_eq_nil_iff] at hflat
  exact hW hflat.2.1

/-- The candidates of `Occ_Φ` are the factors of words of `X*`, with an offset of the window. -/
theorem phi_occ_iff {W : List α} {o : ℕ} : A.phi.Occ W o ↔ o < W.length ∧ A.FactorOfStar W := by
  refine and_congr_right fun ho ↦ ?_
  have hW : W ≠ [] := List.length_pos_iff.1 (by omega)
  constructor
  · rintro ⟨ms, h⟩
    obtain ⟨u, v, fs, -, hfs, hflat, -⟩ := phi_spelled_iff.1 h
    exact ⟨u, v, fs, hfs, hflat⟩
  · rintro ⟨u, v, fs, hfs, hflat⟩
    exact ⟨_, phi_spelled_iff.2 ⟨u, v, fs, ne_nil_of_flatten_eq hflat hW, hfs, hflat, rfl⟩⟩

/-- The candidates of `Bad_Φ`: some factorization of a word of `X*` that contains the window covers
the last byte of the occurrence by a factor that does not begin `o` bytes into it. -/
theorem phi_bad_iff {W : List α} {o : ℕ} :
    A.phi.Bad W o ↔ o < W.length ∧ ∃ (u v : List α) (fs : List (List α)), A.Factors fs ∧
      fs.flatten = u ++ W ++ v ∧ ¬ FactorAt fs (u.length + o) (u.length + W.length - 1) := by
  refine and_congr_right fun ho ↦ ?_
  have hW : W ≠ [] := List.length_pos_iff.1 (by omega)
  constructor
  · rintro ⟨ms, h, hno⟩
    obtain ⟨u, v, fs, -, hfs, hflat, rfl⟩ := phi_spelled_iff.1 h
    exact ⟨u, v, fs, hfs, hflat, fun hf ↦
      hno ((hasOrigin_factorMarks_iff hfs.ne_nil hflat ho).2 hf)⟩
  · rintro ⟨u, v, fs, hfs, hflat, hno⟩
    exact ⟨_, phi_spelled_iff.2 ⟨u, v, fs, ne_nil_of_flatten_eq hflat hW, hfs, hflat, rfl⟩,
      fun h ↦ hno ((hasOrigin_factorMarks_iff hfs.ne_nil hflat ho).1 h)⟩

/-- A factorization that covers the last byte of an occurrence of the window from somewhere other
than `o` is a pair of `F(W)` with an origin other than `o`, and conversely. -/
theorem exists_inF_ne_iff {W : List α} (hW : W ≠ []) {o : ℕ} :
    (∃ p, A.InF W p ∧ p.2 ≠ some o) ↔ ∃ (u v : List α) (fs : List (List α)), A.Factors fs ∧
      fs.flatten = u ++ W ++ v ∧ ¬ FactorAt fs (u.length + o) (u.length + W.length - 1) := by
  have hWpos : 0 < W.length := List.length_pos_iff.2 hW
  constructor
  · rintro ⟨p, ⟨u, v, pre, f, post, hwords, hflat, h1, h2, -, hω⟩, hne⟩
    refine ⟨u, v, pre ++ f :: post, hwords, hflat, fun hf ↦ hne ?_⟩
    have hs : pre.flatten.length = u.length + o :=
      FactorAt.unique ⟨pre, f, post, rfl, rfl, h1, h2⟩ hf
    rw [hω, ite_eq_right (by omega), hs, Nat.add_sub_cancel_left]
  · rintro ⟨u, v, fs, hfs, hflat, hno⟩
    have hp : u.length + W.length - 1 < fs.flatten.length := by
      rw [hflat]
      simp only [List.length_append]
      omega
    obtain ⟨s, hs⟩ := exists_factorAt hp
    obtain ⟨ρ, -, hmem⟩ := mem_cloud_of_factorAt hW hfs hflat hs
    refine ⟨_, (mem_cloud_iff_inF hW).1 hmem, ?_⟩
    by_cases hlt : s < u.length
    · rw [ite_eq_left hlt]
      simp
    · rw [ite_eq_right hlt]
      intro h
      have : s = u.length + o := by
        have := Option.some.inj h
        omega
      exact hno (this ▸ hs)

/-- `Bad_Φ` in the vocabulary of Theorem 8: `o` is an offset of the window and some factorization of
a word of `X*` that contains the window covers the last byte of the occurrence from another origin.
-/
theorem phi_bad_iff_inF {W : List α} {o : ℕ} :
    A.phi.Bad W o ↔ o < W.length ∧ ∃ p, A.InF W p ∧ p.2 ≠ some o := by
  rw [phi_bad_iff]
  refine and_congr_right fun ho ↦ ?_
  rw [exists_inF_ne_iff (List.length_pos_iff.1 (by omega))]

/-- `Bad_Φ` by the cloud: `o` is an offset of the window and the cloud of the window carries an
origin other than `o`. -/
theorem phi_bad_iff_cloud {W : List α} {o : ℕ} :
    A.phi.Bad W o ↔ o < W.length ∧ ∃ p ∈ A.cloud W, p.2 ≠ some o := by
  rw [phi_bad_iff_inF]
  refine and_congr_right fun ho ↦ exists_congr fun p ↦ ?_
  rw [mem_cloud_iff_inF (List.length_pos_iff.1 (by omega))]

/-! ### The states -/

variable (A)

/-- The states of `Φ`: the live states and the fresh boundary. -/
def phiStates : Set (Option σ) := insert none (some '' {q | A.Live q})

variable {A}

/-- There are exactly `n + 1` of them, for `n` live states. -/
theorem ncard_phiStates [Finite σ] : A.phiStates.ncard = {q | A.Live q}.ncard + 1 := by
  rw [phiStates, Set.ncard_insert_of_notMem (by simp) (Set.toFinite _),
    Set.ncard_image_of_injective _ (Option.some_injective σ)]

/-- Every edge enters one of them. -/
theorem phi_edge_mem {s t : Option σ} {b : α} {m : Bool} (h : A.phi.Edge s b m t) :
    t ∈ A.phiStates := by
  obtain ⟨q, hq, rfl, -⟩ := h
  exact Or.inr ⟨q, hq, rfl⟩

/-- The set is closed under the edges. -/
theorem phiStates_closed ⦃s : Option σ⦄ ⦃b : α⦄ ⦃m : Bool⦄ ⦃t : Option σ⦄ (_ : s ∈ A.phiStates)
    (h : A.phi.Edge s b m t) : t ∈ A.phiStates :=
  phi_edge_mem h

/-- Every state reached from the initial state is one of them. -/
theorem phi_reach_mem {s : Option σ} (h : A.phi.Reach s) : s ∈ A.phiStates :=
  h.mem_of_closed (fun _ hs ↦ Or.inl hs) phiStates_closed

/-- The trimmed `Φ` has at most `n + 1` states, for `n` live states. -/
theorem ncard_phi_retained_le [Finite σ] :
    {s | A.phi.Retained s}.ncard ≤ {q | A.Live q}.ncard + 1 :=
  (Set.ncard_le_ncard (show {s | A.phi.Retained s} ⊆ A.phiStates from fun _ h ↦ phi_reach_mem h.1)
    (Set.toFinite _)).trans ncard_phiStates.le

end Automaton

end SplitPoints
