module

public import Mathlib.Data.Fintype.Card
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.Tactic.Group

/-!
# Lemma 8, output equality

Section 5.4, Lemma 8 (Output equality on a finite graph): on a directed multigraph whose edges carry
two words, every accepting path has equal outputs exactly when the delays of chosen paths, read in
the free group, satisfy one condition on every retained edge and one at every retained final vertex.
When some accepting path has unequal outputs, one with at most `2N - 1` edges does, `N` being the
number of vertices.
-/

@[expose] public section

namespace SplitPoints

universe u v w

/-- A word read as an element of the free group on its letters. -/
def toFG {γ : Type w} (x : List γ) : FreeGroup γ := FreeGroup.mk (x.map fun c ↦ (c, true))

/-- The empty word is the identity of the free group. -/
@[simp] theorem toFG_nil {γ : Type w} : toFG ([] : List γ) = 1 := rfl

/-- A concatenation of words is the product of the words in the free group. -/
@[simp] theorem toFG_append {γ : Type w} (x y : List γ) : toFG (x ++ y) = toFG x * toFG y := by
  simp [toFG]

/-- A positive word is its own reduced form, so two positive words equal in the group are equal as
words. -/
theorem toFG_injective {γ : Type w} : Function.Injective (toFG : List γ → FreeGroup γ) := by
  intro x y h
  have hred : ∀ z : List γ, FreeGroup.IsReduced (z.map fun c ↦ (c, true)) := by
    intro z
    induction z with
    | nil => exact FreeGroup.IsReduced.nil
    | cons a z ih =>
      cases z with
      | nil => exact FreeGroup.IsReduced.singleton
      | cons c z => exact FreeGroup.isReduced_cons_cons.2 ⟨fun _ ↦ rfl, ih⟩
  obtain ⟨L, hx, hy⟩ := FreeGroup.Red.exact.1 h
  have h₁ := (hred x).red_iff_eq.1 hx
  have h₂ := (hred y).red_iff_eq.1 hy
  exact List.map_injective_iff.2 (fun a c h ↦ (Prod.mk.inj h).1) (h₁.symm.trans h₂)

/-- A directed multigraph with an initial vertex, final vertices, and two words `h(e)`, `g(e)` on
every edge. -/
structure OutGraph (V : Type u) (E : Type v) (γ : Type w) where
  /-- The source of an edge. -/
  src : E → V
  /-- The target of an edge. -/
  dst : E → V
  /-- The first output word of an edge. -/
  h : E → List γ
  /-- The second output word of an edge. -/
  g : E → List γ
  /-- The initial vertex. -/
  init : V
  /-- The final vertices. -/
  Final : V → Prop

namespace OutGraph

variable {V : Type u} {E : Type v} {γ : Type w} (G : OutGraph V E γ)

/-- `es` is a path from `p` to `q`. -/
def IsPath : V → List E → V → Prop
  | p, [], q => p = q
  | p, e :: es, q => G.src e = p ∧ IsPath (G.dst e) es q

/-- `h` extended to paths by concatenation. -/
def hw (es : List E) : List γ := es.flatMap G.h

/-- `g` extended to paths by concatenation. -/
def gw (es : List E) : List γ := es.flatMap G.g

/-- An accepting path: from the initial vertex to a final one. -/
def Accepting (es : List E) : Prop := ∃ q, G.IsPath G.init es q ∧ G.Final q

/-- A vertex on an accepting path: reachable from the initial vertex, with a path to a final vertex.
-/
def Retained (q : V) : Prop := (∃ es, G.IsPath G.init es q) ∧ ∃ es q', G.IsPath q es q' ∧ G.Final q'

/-- The delay of a path, `h(π)⁻¹ g(π)` in the free group. -/
def delay (es : List E) : FreeGroup γ := (toFG (G.hw es))⁻¹ * toFG (G.gw es)

variable {G}

/-- The empty path has the empty word under `h`. -/
@[simp] theorem hw_nil : G.hw [] = [] := rfl

/-- The empty path has the empty word under `g`. -/
@[simp] theorem gw_nil : G.gw [] = [] := rfl

/-- The word of `e :: es` under `h` is `h(e)` followed by the word of `es`. -/
@[simp] theorem hw_cons (e : E) (es : List E) : G.hw (e :: es) = G.h e ++ G.hw es := rfl

/-- The word of `e :: es` under `g` is `g(e)` followed by the word of `es`. -/
@[simp] theorem gw_cons (e : E) (es : List E) : G.gw (e :: es) = G.g e ++ G.gw es := rfl

/-- The word of a concatenation of edge lists under `h` is the concatenation of their words. -/
@[simp] theorem hw_append (es es' : List E) : G.hw (es ++ es') = G.hw es ++ G.hw es' :=
  List.flatMap_append

/-- The word of a concatenation of edge lists under `g` is the concatenation of their words. -/
@[simp] theorem gw_append (es es' : List E) : G.gw (es ++ es') = G.gw es ++ G.gw es' :=
  List.flatMap_append

/-- `es ++ es'` is a path from `p` to `q` exactly when `es` is a path from `p` to some `r` and `es'`
is a path from `r` to `q`. -/
theorem isPath_append {p q : V} {es es' : List E} :
    G.IsPath p (es ++ es') q ↔ ∃ r, G.IsPath p es r ∧ G.IsPath r es' q := by
  induction es generalizing p with
  | nil => exact ⟨fun h ↦ ⟨p, rfl, h⟩, fun ⟨r, hr, h⟩ ↦ hr ▸ h⟩
  | cons e es ih =>
    constructor
    · rintro ⟨hs, h⟩
      obtain ⟨r, h₁, h₂⟩ := ih.1 h
      exact ⟨r, ⟨hs, h₁⟩, h₂⟩
    · rintro ⟨r, ⟨hs, h₁⟩, h₂⟩
      exact ⟨hs, ih.2 ⟨r, h₁, h₂⟩⟩

/-- The empty path has delay `1`. -/
theorem delay_nil : G.delay [] = 1 := by simp [delay]

/-- Appending an edge `e` carries the delay `d` to `h(e)⁻¹ d g(e)`. -/
theorem delay_snoc (es : List E) (e : E) :
    G.delay (es ++ [e]) = (toFG (G.h e))⁻¹ * G.delay es * toFG (G.g e) := by
  simp only [delay, hw_append, gw_append, hw_cons, gw_cons, hw_nil,
    gw_nil, List.append_nil, toFG_append]
  group

/-- If a path followed by `β` has equal outputs, its delay is `h(β) g(β)⁻¹`, whatever the path. -/
theorem delay_of_suffix {es β : List E} (h : G.hw (es ++ β) = G.gw (es ++ β)) :
    G.delay es = toFG (G.hw β) * (toFG (G.gw β))⁻¹ := by
  have h' := congrArg toFG h
  rw [hw_append, gw_append, toFG_append, toFG_append] at h'
  rw [delay, inv_mul_eq_iff_eq_mul, ← mul_assoc, eq_mul_inv_iff_mul_eq]
  exact h'.symm

/-- Under condition (E) the delay is carried along every path between retained vertices. -/
theorem delay_transport {d : V → FreeGroup γ}
    (hE : ∀ e, G.Retained (G.src e) → G.Retained (G.dst e) →
      d (G.dst e) = (toFG (G.h e))⁻¹ * d (G.src e) * toFG (G.g e)) :
    ∀ (es : List E) (p q : V), G.IsPath p es q → G.Retained p →
      (∃ es' q', G.IsPath q es' q' ∧ G.Final q') →
      d q = (toFG (G.hw es))⁻¹ * d p * toFG (G.gw es) := by
  intro es
  induction es with
  | nil =>
    rintro p q rfl - -
    simp
  | cons e es ih =>
    rintro p q ⟨rfl, hp⟩ hret ⟨es', q', hq, hf⟩
    have hdst : G.Retained (G.dst e) := by
      obtain ⟨es₀, h₀⟩ := hret.1
      exact ⟨⟨es₀ ++ [e], isPath_append.2 ⟨_, h₀, rfl, rfl⟩⟩, es ++ es', q',
        isPath_append.2 ⟨q, hp, hq⟩, hf⟩
    rw [ih _ q hp hdst ⟨es', q', hq, hf⟩, hE e hret hdst, hw_cons,
      gw_cons, toFG_append, toFG_append]
    group

/-- The characterization of Lemma 8: with a path `α q` chosen from the initial vertex to every
retained `q`, the empty path at the initial vertex, every accepting path has equal outputs exactly
when (E) the delays of the chosen paths satisfy `d_q = h(e)⁻¹ d_p g(e)` on every retained edge `e`
from `p` to `q`, and (F) `d_q = 1` at every retained final `q`. -/
theorem equal_iff (α : V → List E) (hα : ∀ q, G.Retained q → G.IsPath G.init (α q) q)
    (h₀ : α G.init = []) :
    (∀ es, G.Accepting es → G.hw es = G.gw es) ↔
      (∀ e, G.Retained (G.src e) → G.Retained (G.dst e) →
        G.delay (α (G.dst e)) = (toFG (G.h e))⁻¹ * G.delay (α (G.src e)) * toFG (G.g e)) ∧
      ∀ q, G.Retained q → G.Final q → G.delay (α q) = 1 := by
  constructor
  · intro hall
    refine ⟨fun e hp hq ↦ ?_, fun q hq hf ↦ ?_⟩
    · obtain ⟨β, q', hβ, hf⟩ := hq.2
      have h₁ :=
        delay_of_suffix (hall (α (G.dst e) ++ β) ⟨q', isPath_append.2 ⟨_, hα _ hq, hβ⟩, hf⟩)
      have h₂ := delay_of_suffix (hall ((α (G.src e) ++ [e]) ++ β)
        ⟨q', isPath_append.2 ⟨_, isPath_append.2 ⟨_, hα _ hp, rfl, rfl⟩, hβ⟩, hf⟩)
      rw [h₁, ← h₂, delay_snoc]
    · rw [delay, hall (α q) ⟨q, hα q hq, hf⟩, inv_mul_cancel]
  · rintro ⟨hE, hF⟩ es ⟨q, hp, hf⟩
    have hinit : G.Retained G.init := ⟨⟨[], rfl⟩, es, q, hp, hf⟩
    have hq : G.Retained q := ⟨⟨es, hp⟩, [], q, rfl, hf⟩
    have := delay_transport (d := fun q ↦ G.delay (α q)) hE es G.init q hp hinit hq.2
    simp only [hF q hq hf, h₀, delay_nil, mul_one] at this
    exact toFG_injective (inv_mul_eq_one.1 this.symm)

/-- A path that does not end where it starts leaves its start for the last time: some edge out of
`p` is followed by a path that visits only vertices of the given path and never `p`. -/
theorem exists_last_visit {p q : V} (hpq : p ≠ q) :
    ∀ (es : List E) (r : V), G.IsPath r es q → (p = r ∨ p ∈ es.map G.dst) →
      ∃ e es', G.src e = p ∧ G.IsPath (G.dst e) es' q ∧
        (∀ x ∈ (e :: es').map G.dst, x ∈ es.map G.dst) ∧
        p ∉ (e :: es').map G.dst := by
  intro es
  induction es with
  | nil =>
    rintro r rfl (h | h)
    · exact absurd h hpq
    · simp at h
  | cons e es ih =>
    rintro r ⟨hs, hp⟩ hmem
    by_cases hin : p ∈ (e :: es).map G.dst
    · obtain ⟨e₁, es', h₁, h₂, h₃, h₄⟩ := ih (G.dst e) hp (by simpa using hin)
      exact ⟨e₁, es', h₁, h₂, fun x hx ↦ List.mem_cons_of_mem _ (h₃ x hx), h₄⟩
    · exact ⟨e, es, hs.trans (hmem.resolve_right hin).symm, hp, fun x hx ↦ hx, hin⟩

/-- A path from a vertex `p ∈ U` to `q` that enters only vertices of `U` can be replaced by a path
from `p` to `q` with fewer than `|U|` edges. -/
theorem exists_short_path_in :
    ∀ (n : ℕ) (U : Finset V), U.card = n → ∀ (p q : V) (es : List E), G.IsPath p es q → p ∈ U →
      (∀ x ∈ es.map G.dst, x ∈ U) → ∃ es', G.IsPath p es' q ∧ es'.length < U.card := by
  classical
  intro n
  induction n with
  | zero =>
    intro U hU p q es _ hp _
    rw [Finset.card_eq_zero] at hU
    simp [hU] at hp
  | succ n ih =>
    intro U hU p q es hpath hp hall
    by_cases hpq : p = q
    · exact ⟨[], hpq, by rw [hU]; exact Nat.succ_pos n⟩
    · obtain ⟨e, es', hs, hpath', hsub, hnot⟩ := exists_last_visit hpq es p hpath (Or.inl rfl)
      have hcard : (U.erase p).card = n := by
        rw [Finset.card_erase_of_mem hp, hU, Nat.add_sub_cancel]
      obtain ⟨es₂, h₂, hlen⟩ := ih (U.erase p) hcard (G.dst e) q es' hpath'
        (Finset.mem_erase.2 ⟨fun h ↦ hnot (by simp [h]), hall _ (hsub _ (by simp))⟩)
        (fun x hx ↦ Finset.mem_erase.2
          ⟨fun h ↦ hnot (h ▸ List.mem_cons_of_mem _ hx),
            hall _ (hsub _ (List.mem_cons_of_mem _ hx))⟩)
      exact ⟨e :: es₂, ⟨hs, h₂⟩, by rw [List.length_cons]; omega⟩

/-- Whenever a path from `p` to `q` exists, one with fewer edges than there are vertices does. -/
theorem exists_short_path [Fintype V] {p q : V} {es : List E} (h : G.IsPath p es q) :
    ∃ es', G.IsPath p es' q ∧ es'.length < Fintype.card V := by
  classical
  exact exists_short_path_in _ Finset.univ rfl p q es h
    (Finset.mem_univ _) fun x _ ↦ Finset.mem_univ x

/-- The length bound of Lemma 8: when some accepting path has unequal outputs, one with at most
`2N - 1` edges does, where `N` is the number of vertices. -/
theorem exists_short_unequal [Fintype V] (hne : ∃ es, G.Accepting es ∧ G.hw es ≠ G.gw es) :
    ∃ es, G.Accepting es ∧ G.hw es ≠ G.gw es ∧ es.length ≤ 2 * Fintype.card V - 1 := by
  classical
  have hN : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨G.init⟩
  have hchoice : ∀ q, ∃ es, (G.Retained q → G.IsPath G.init es q ∧ es.length < Fintype.card V) ∧
      (q = G.init → es = []) := by
    intro q
    by_cases hq : q = G.init
    · exact ⟨[], fun _ ↦ ⟨hq.symm, hN⟩, fun _ ↦ rfl⟩
    · by_cases hr : G.Retained q
      · obtain ⟨es, hes⟩ := hr.1
        obtain ⟨es', h₁, h₂⟩ := exists_short_path hes
        exact ⟨es', fun _ ↦ ⟨h₁, h₂⟩, fun h ↦ absurd h hq⟩
      · exact ⟨[], fun h ↦ absurd h hr, fun _ ↦ rfl⟩
  choose α hα hα₀ using hchoice
  obtain ⟨es₀, hacc₀, hne₀⟩ := hne
  have hnot : ¬ ∀ es, G.Accepting es → G.hw es = G.gw es := fun h ↦ hne₀ (h es₀ hacc₀)
  rw [equal_iff α (fun q hq ↦ (hα q hq).1) (hα₀ _ rfl), not_and_or] at hnot
  rcases hnot with hE | hF
  · push Not at hE
    obtain ⟨e, hp, hq, hd⟩ := hE
    obtain ⟨es', q', hes', hf⟩ := hq.2
    obtain ⟨β, hβ, hβlen⟩ := exists_short_path hes'
    have hlp := (hα _ hp).2
    have hlq := (hα _ hq).2
    by_cases h₁ : G.hw (α (G.dst e) ++ β) = G.gw (α (G.dst e) ++ β)
    · refine ⟨(α (G.src e) ++ [e]) ++ β,
        ⟨q', isPath_append.2
          ⟨_, isPath_append.2 ⟨_, (hα _ hp).1, rfl, rfl⟩, hβ⟩, hf⟩, fun h₂ ↦ hd ?_, ?_⟩
      · rw [delay_of_suffix h₁, ← delay_of_suffix h₂, delay_snoc]
      · simp only [List.length_append, List.length_cons, List.length_nil]
        omega
    · refine ⟨α (G.dst e) ++ β, ⟨q', isPath_append.2 ⟨_, (hα _ hq).1, hβ⟩, hf⟩, h₁, ?_⟩
      rw [List.length_append]
      omega
  · push Not at hF
    obtain ⟨q, hq, hf, hd⟩ := hF
    have hlq := (hα _ hq).2
    refine ⟨α q, ⟨q, (hα _ hq).1, hf⟩, fun h ↦ hd ?_, by omega⟩
    rw [delay, h, inv_mul_cancel]

/-- **Lemma 8** (Output equality on a finite graph). Let the graph have `N` vertices, and choose a
path `α q` from the initial vertex to every retained vertex `q`, the empty path at the initial
vertex, with delay `d_q`. Every accepting path has `h = g` exactly when (E) `d_q = h(e)⁻¹ d_p g(e)`
on every retained edge `e` from `p` to `q` and (F) `d_q = 1` at every retained final `q`. When some
accepting path has `h ≠ g`, one with at most `2N - 1` edges does. -/
theorem output_equality [Fintype V] (G : OutGraph V E γ) :
    (∀ α : V → List E, (∀ q, G.Retained q → G.IsPath G.init (α q) q) → α G.init = [] →
      ((∀ es, G.Accepting es → G.hw es = G.gw es) ↔
        (∀ e, G.Retained (G.src e) → G.Retained (G.dst e) →
          G.delay (α (G.dst e)) = (toFG (G.h e))⁻¹ * G.delay (α (G.src e)) * toFG (G.g e)) ∧
        ∀ q, G.Retained q → G.Final q → G.delay (α q) = 1)) ∧
    ((∃ es, G.Accepting es ∧ G.hw es ≠ G.gw es) →
      ∃ es, G.Accepting es ∧ G.hw es ≠ G.gw es ∧ es.length ≤ 2 * Fintype.card V - 1) :=
  ⟨fun α hα h₀ ↦ equal_iff α hα h₀, exists_short_unequal⟩

/-! ### Two small graphs -/

/-- One edge with outputs `a` and `b`: its accepting path has unequal outputs. -/
def unequal : OutGraph Bool Unit Bool where
  src _ := false
  dst _ := true
  h _ := [true]
  g _ := [false]
  init := false
  Final q := q = true

/-- The single edge of `unequal` is an accepting path whose outputs `h` and `g` differ. -/
theorem unequal_path : unequal.Accepting [()] ∧ unequal.hw [()] ≠ unequal.gw [()] :=
  ⟨⟨true, ⟨rfl, rfl⟩, rfl⟩, by decide⟩

/-- Two edges in a row, the first with outputs `a` and the empty word, the second with the empty
word and `a`: the outputs differ after the first edge and agree at the final vertex. -/
def delayed : OutGraph (Fin 3) Bool Unit where
  src e := if e then 1 else 0
  dst e := if e then 2 else 1
  h e := if e then [] else [()]
  g e := if e then [()] else []
  init := 0
  Final q := q = 2

/-- The chosen paths of `delayed`. -/
def delayedPaths : Fin 3 → List Bool
  | 0 => []
  | 1 => [false]
  | 2 => [false, true]

/-- Conditions (E) and (F) hold on `delayed` although the delay at the middle vertex is not `1`, so
every accepting path has equal outputs. -/
theorem delayed_equal :
    (∀ es, delayed.Accepting es → delayed.hw es = delayed.gw es) ∧
      delayed.delay (delayedPaths 1) ≠ 1 := by
  constructor
  · have hα : ∀ q, delayed.IsPath delayed.init (delayedPaths q) q
      | 0 => rfl
      | 1 => ⟨rfl, rfl⟩
      | 2 => ⟨rfl, rfl, rfl⟩
    rw [equal_iff delayedPaths (fun q _ ↦ hα q) rfl]
    constructor
    · intro e _ _
      cases e <;> simp [delayed, delayedPaths, delay]
    · rintro q - rfl
      simp [delayed, delayedPaths, delay]
  · intro h
    have h' : (toFG [()])⁻¹ * toFG ([] : List Unit) = 1 := h
    rw [toFG_nil, mul_one, inv_eq_one] at h'
    have := toFG_injective (h'.trans toFG_nil.symm)
    simp at this

end OutGraph

end SplitPoints
