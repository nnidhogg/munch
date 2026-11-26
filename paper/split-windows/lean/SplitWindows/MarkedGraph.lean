module

public import Mathlib.Basic.Finite.Prod
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.List.Basic
public import Mathlib.Data.Set.Card

/-!
# Marked graphs

Marked graphs: nondeterministic automata without silent moves whose edges carry a byte and a mark.
Sections 9.3 and 9.4 read the armed-run automaton `Z` and the graph `Φ` as such graphs, with a
Boolean mark that says that a token begins just before the edge's byte.

A graph over bytes `α` with marks `μ` and states `ι` is an edge relation with a set of initial and a
set of final states. `G.Path s W ms t` is a path from `s` to `t` that spells the word `W` with the
marks `ms`, one per byte, and `G.Accepts W ms` is such a path from an initial to a final state. A
state is retained when it is reached from an initial state and reaches a final one; `G.trim` keeps
the retained states and the edges between them, and `G.fact` is the trimmed graph with every
retained state initial and final. `G.Spelled W ms` says that a path between retained states spells
`W` with the marks `ms`, and `spelled_iff` is the general form of Lemma 6: those are the factors of
the accepted words, with the marks of the middle of an accepting path. For Boolean marks,
`HasOrigin ms o` is the paper's "the path has origin `o`", and `G.Occ` and `G.Bad` are the sets of
Section 9.4, read over the paths between retained states. The product of two graphs reads one word
in both, a path that stays inside a finite set of states closed under the edges can be shortened
below the size of the set, and the same holds for two or three paths that spell one word.
-/

@[expose] public section

namespace SplitPoints

universe u v w x

/-- A marked graph: an edge goes from a state to a state and carries a byte and a mark. -/
structure MarkedGraph (α : Type u) (μ : Type v) (ι : Type w) where
  /-- `Edge s b m t`: an edge from `s` to `t` that reads the byte `b` and carries the mark `m`. -/
  Edge : ι → α → μ → ι → Prop
  /-- The initial states. -/
  Init : ι → Prop
  /-- The final states. -/
  Final : ι → Prop

/-- A list of Boolean marks has origin `o`: the mark at `o` is set and no later mark is. -/
def HasOrigin (ms : List Bool) (o : ℕ) : Prop :=
  ms[o]? = some true ∧ ∀ j, o < j → ms[j]? ≠ some true

/-- An origin of a list of marks is below its length. -/
theorem HasOrigin.lt_length {ms : List Bool} {o : ℕ} (h : HasOrigin ms o) : o < ms.length := by
  obtain ⟨i, -⟩ := List.getElem?_eq_some_iff.1 h.1
  exact i

/-- A list of marks has at most one origin. -/
theorem HasOrigin.unique {ms : List Bool} {o o' : ℕ} (h : HasOrigin ms o) (h' : HasOrigin ms o') :
    o = o' := by
  rcases Nat.lt_trichotomy o o' with hlt | heq | hlt
  · exact absurd h'.1 (h.2 o' hlt)
  · exact heq
  · exact absurd h.1 (h'.2 o hlt)

/-- The origin, read below the length of the list. -/
theorem hasOrigin_iff {ms : List Bool} {o : ℕ} :
    HasOrigin ms o ↔ ms[o]? = some true ∧ ∀ j, j < ms.length → o < j → ms[j]? ≠ some true := by
  refine ⟨fun h ↦ ⟨h.1, fun j _ ↦ h.2 j⟩, fun h ↦ ⟨h.1, fun j hj ↦ ?_⟩⟩
  rcases Nat.lt_or_ge j ms.length with hlt | hge
  · exact h.2 j hlt hj
  · rw [List.getElem?_eq_none hge]
    simp

/-- Having origin `o` is decidable for a list of Boolean marks. -/
instance (ms : List Bool) (o : ℕ) : Decidable (HasOrigin ms o) :=
  decidable_of_iff _ hasOrigin_iff.symm

/-- Marks none of which is set have no origin. -/
theorem not_hasOrigin_of_forall_false {ms : List Bool} (h : ∀ m ∈ ms, m = false) (o : ℕ) :
    ¬ HasOrigin ms o := by
  intro ho
  have := h true (List.mem_of_getElem? ho.1)
  exact Bool.noConfusion this

/-- The marks `true, false, false` have origin `0` and no other, and `true, false, true` have origin
`2`. -/
example :
    HasOrigin [true, false, false] 0 ∧ ¬ HasOrigin [true, false, false] 1 ∧
      HasOrigin [true, false, true] 2 ∧ ¬ HasOrigin [true, false, true] 0 := by
  decide

namespace MarkedGraph

variable {α : Type u} {μ : Type v} {ι : Type w} (G : MarkedGraph α μ ι)

/-! ### Paths -/

/-- A path from `s` to `t` that spells `W` with the marks `ms`, one mark per byte. -/
def Path : ι → List α → List μ → ι → Prop
  | s, [], [], t => s = t
  | s, b :: W, m :: ms, t => ∃ r, G.Edge s b m r ∧ Path r W ms t
  | _, _, _, _ => False

/-- An accepting path: from an initial state to a final state. -/
def Accepts (W : List α) (ms : List μ) : Prop := ∃ s t, G.Init s ∧ G.Final t ∧ G.Path s W ms t

/-- The word `W` is accepted, with some marks. -/
def AcceptsWord (W : List α) : Prop := ∃ ms, G.Accepts W ms

variable {G}

/-- A path that spells the empty word with no marks goes from `s` to `t` exactly when `s = t`. -/
@[simp] theorem path_nil {s t : ι} : G.Path s [] [] t ↔ s = t := Iff.rfl

/-- A path from `s` to `t` spells `b W` with the marks `m ms` exactly when an edge from `s` reads
`b` with the mark `m` to a state `r` from which a path to `t` spells `W` with the marks `ms`. -/
@[simp] theorem path_cons {s t : ι} {b : α} {W : List α} {m : μ} {ms : List μ} :
    G.Path s (b :: W) (m :: ms) t ↔ ∃ r, G.Edge s b m r ∧ G.Path r W ms t := Iff.rfl

/-- The empty path goes from a state to itself. -/
theorem Path.refl (s : ι) : G.Path s [] [] s := rfl

/-- A path has one mark per byte. -/
theorem Path.length_eq {s t : ι} {W : List α} {ms : List μ} (h : G.Path s W ms t) :
    ms.length = W.length := by
  induction W generalizing s ms with
  | nil =>
    cases ms with
    | nil => rfl
    | cons m ms => exact h.elim
  | cons b W ih =>
    cases ms with
    | nil => exact h.elim
    | cons m ms =>
      obtain ⟨r, -, hr⟩ := h
      rw [List.length_cons, List.length_cons, ih hr]

/-- The empty word is spelled only by the empty path. -/
theorem path_nil_iff {s t : ι} {ms : List μ} : G.Path s [] ms t ↔ ms = [] ∧ s = t := by
  cases ms with
  | nil => simp
  | cons m ms => exact ⟨fun h ↦ h.elim, fun h ↦ by simp at h⟩

/-- A path that spells `b W` is an edge that reads `b` followed by a path that spells `W`. -/
theorem path_cons_iff {s t : ι} {b : α} {W : List α} {ms : List μ} :
    G.Path s (b :: W) ms t ↔ ∃ m ms' r, ms = m :: ms' ∧ G.Edge s b m r ∧ G.Path r W ms' t := by
  cases ms with
  | nil => exact ⟨fun h ↦ h.elim, fun ⟨_, _, _, h, _⟩ ↦ by simp at h⟩
  | cons m ms =>
    constructor
    · rintro ⟨r, he, hr⟩
      exact ⟨m, ms, r, rfl, he, hr⟩
    · rintro ⟨m', ms', r, heq, he, hr⟩
      obtain ⟨rfl, rfl⟩ := List.cons.inj heq
      exact ⟨r, he, hr⟩

/-- One edge is a path of one byte. -/
theorem path_singleton {s t : ι} {b : α} {m : μ} : G.Path s [b] [m] t ↔ G.Edge s b m t := by
  simp

/-- Paths compose. -/
theorem Path.append {s r t : ι} {W₁ W₂ : List α} {ms₁ ms₂ : List μ} (h₁ : G.Path s W₁ ms₁ r)
    (h₂ : G.Path r W₂ ms₂ t) : G.Path s (W₁ ++ W₂) (ms₁ ++ ms₂) t := by
  induction W₁ generalizing s ms₁ with
  | nil =>
    obtain ⟨rfl, rfl⟩ := path_nil_iff.1 h₁
    exact h₂
  | cons b W ih =>
    obtain ⟨m, ms', q, rfl, he, hq⟩ := path_cons_iff.1 h₁
    exact ⟨q, he, ih hq⟩

/-- A path that spells `W₁ W₂` splits after `W₁`. -/
theorem Path.split {s t : ι} {W₁ W₂ : List α} {ms : List μ} (h : G.Path s (W₁ ++ W₂) ms t) :
    ∃ r, G.Path s W₁ (ms.take W₁.length) r ∧ G.Path r W₂ (ms.drop W₁.length) t := by
  induction W₁ generalizing s ms with
  | nil => exact ⟨s, rfl, h⟩
  | cons b W ih =>
    obtain ⟨m, ms', q, rfl, he, hq⟩ := path_cons_iff.1 h
    obtain ⟨r, h₁, h₂⟩ := ih hq
    exact ⟨r, ⟨q, he, h₁⟩, h₂⟩

/-- A path that spells `W₁ W₂` with the marks `ms₁ ms₂`, where `ms₁` has the length of `W₁`, is a
path over `W₁` followed by a path over `W₂`. -/
theorem path_append_iff {s t : ι} {W₁ W₂ : List α} {ms₁ ms₂ : List μ}
    (hlen : ms₁.length = W₁.length) :
    G.Path s (W₁ ++ W₂) (ms₁ ++ ms₂) t ↔ ∃ r, G.Path s W₁ ms₁ r ∧ G.Path r W₂ ms₂ t := by
  constructor
  · intro h
    obtain ⟨r, h₁, h₂⟩ := h.split
    rw [← hlen, List.take_left] at h₁
    rw [← hlen, List.drop_left] at h₂
    exact ⟨r, h₁, h₂⟩
  · rintro ⟨r, h₁, h₂⟩
    exact h₁.append h₂

/-- A path splits after any number of bytes. -/
theorem Path.take_drop {s t : ι} {W : List α} {ms : List μ} (h : G.Path s W ms t) (i : ℕ) :
    ∃ r, G.Path s (W.take i) (ms.take i) r ∧ G.Path r (W.drop i) (ms.drop i) t := by
  rcases Nat.le_total i W.length with hi | hi
  · have h' := h
    rw [← List.take_append_drop i W] at h'
    obtain ⟨r, h₁, h₂⟩ := h'.split
    rw [List.length_take, Nat.min_eq_left hi] at h₁ h₂
    exact ⟨r, h₁, h₂⟩
  · rw [List.take_of_length_le hi,
      List.take_of_length_le (h.length_eq ▸ hi), List.drop_eq_nil_of_le hi,
      List.drop_eq_nil_of_le (h.length_eq ▸ hi)]
    exact ⟨t, h, rfl⟩

/-- A set of states closed under the edges contains the end of every path that begins in it. -/
theorem Path.mem_of_closed {C : Set ι} (hcl : ∀ ⦃s b m t⦄, s ∈ C → G.Edge s b m t → t ∈ C) {s t : ι}
    {W : List α} {ms : List μ} (h : G.Path s W ms t) (hs : s ∈ C) : t ∈ C := by
  induction W generalizing s ms with
  | nil =>
    obtain ⟨-, rfl⟩ := path_nil_iff.1 h
    exact hs
  | cons b W ih =>
    obtain ⟨m, ms', q, rfl, he, hq⟩ := path_cons_iff.1 h
    exact ih hq (hcl hs he)

/-! ### The trim -/

variable (G)

/-- The state is reached from an initial state. -/
def Reach (s : ι) : Prop := ∃ i W ms, G.Init i ∧ G.Path i W ms s

/-- The state reaches a final state. -/
def CoReach (s : ι) : Prop := ∃ f W ms, G.Final f ∧ G.Path s W ms f

/-- The states the trim retains: reached from an initial state and co-accessible to a final state.
-/
def Retained (s : ι) : Prop := G.Reach s ∧ G.CoReach s

/-- The trimmed graph: the retained states and the edges between them. -/
def trim : MarkedGraph α μ ι where
  Edge s b m t := G.Retained s ∧ G.Edge s b m t ∧ G.Retained t
  Init s := G.Init s ∧ G.Retained s
  Final s := G.Final s ∧ G.Retained s

/-- `Fact(G)`: the trimmed graph with every retained state initial and final. -/
def fact : MarkedGraph α μ ι where
  Edge := G.trim.Edge
  Init := G.Retained
  Final := G.Retained

/-- Some path between retained states spells `W` with the marks `ms`. -/
def Spelled (W : List α) (ms : List μ) : Prop :=
  ∃ s t, G.Retained s ∧ G.Retained t ∧ G.Path s W ms t

variable {G}

/-- An initial state is reached. -/
theorem Reach.of_init {s : ι} (h : G.Init s) : G.Reach s := ⟨s, [], [], h, rfl⟩

/-- A final state is co-accessible. -/
theorem CoReach.of_final {s : ι} (h : G.Final s) : G.CoReach s := ⟨s, [], [], h, rfl⟩

/-- The end of a path from a reached state is reached. -/
theorem Reach.path {s t : ι} {W : List α} {ms : List μ} (hs : G.Reach s) (h : G.Path s W ms t) :
    G.Reach t := by
  obtain ⟨i, U, mu, hi, hU⟩ := hs
  exact ⟨i, U ++ W, mu ++ ms, hi, hU.append h⟩

/-- The start of a path to a co-accessible state is co-accessible. -/
theorem CoReach.of_path {s t : ι} {W : List α} {ms : List μ} (h : G.Path s W ms t)
    (ht : G.CoReach t) :
    G.CoReach s := by
  obtain ⟨f, V, mv, hf, hV⟩ := ht
  exact ⟨f, W ++ V, ms ++ mv, hf, h.append hV⟩

/-- The end of an edge from a reached state is reached. -/
theorem Reach.edge {s t : ι} {b : α} {m : μ} (hs : G.Reach s) (h : G.Edge s b m t) : G.Reach t :=
  hs.path (path_singleton.2 h)

/-- The start of an edge to a co-accessible state is co-accessible. -/
theorem CoReach.of_edge {s t : ι} {b : α} {m : μ} (h : G.Edge s b m t) (ht : G.CoReach t) :
    G.CoReach s :=
  CoReach.of_path (path_singleton.2 h) ht

/-- The reached states lie in every set that holds the initial states and is closed under the edges.
-/
theorem Reach.mem_of_closed {C : Set ι} (hinit : ∀ s, G.Init s → s ∈ C)
    (hcl : ∀ ⦃s b m t⦄, s ∈ C → G.Edge s b m t → t ∈ C) {s : ι} (h : G.Reach s) : s ∈ C := by
  obtain ⟨i, W, ms, hi, hp⟩ := h
  exact hp.mem_of_closed hcl (hinit i hi)

/-- A path of the trimmed graph is a path of the graph. -/
theorem Path.of_trim {s t : ι} {W : List α} {ms : List μ} (h : G.trim.Path s W ms t) :
    G.Path s W ms t := by
  induction W generalizing s ms with
  | nil =>
    obtain ⟨rfl, rfl⟩ := path_nil_iff.1 h
    rfl
  | cons b W ih =>
    obtain ⟨m, ms', q, rfl, he, hq⟩ := path_cons_iff.1 h
    exact ⟨q, he.2.1, ih hq⟩

/-- A path from a reached state to a co-accessible state visits retained states only: it is a path
of the trimmed graph. -/
theorem Path.trim {s t : ι} {W : List α} {ms : List μ} (h : G.Path s W ms t) (hs : G.Reach s)
    (ht : G.CoReach t) : G.trim.Path s W ms t := by
  induction W generalizing s ms with
  | nil =>
    obtain ⟨rfl, rfl⟩ := path_nil_iff.1 h
    rfl
  | cons b W ih =>
    obtain ⟨m, ms', q, rfl, he, hq⟩ := path_cons_iff.1 h
    have hq' : G.CoReach q := CoReach.of_path hq ht
    exact ⟨q, ⟨⟨hs, CoReach.of_edge he hq'⟩, he, hs.edge he, hq'⟩, ih hq (hs.edge he)⟩

/-- A path of the trimmed graph from a retained state ends in a retained state. -/
theorem Path.retained_of_trim {s t : ι} {W : List α} {ms : List μ} (h : G.trim.Path s W ms t)
    (hs : G.Retained s) : G.Retained t := by
  exact h.mem_of_closed (G := G.trim) (C := {s | G.Retained s}) (fun s b m t _ he ↦ he.2.2) hs

/-- The paths of the trimmed graph from a retained state are the paths of the graph between retained
states. -/
theorem trim_path_iff {s t : ι} {W : List α} {ms : List μ} :
    G.trim.Path s W ms t ∧ G.Retained s ↔ G.Path s W ms t ∧ G.Retained s ∧ G.Retained t :=
  ⟨fun ⟨h, hs⟩ ↦ ⟨h.of_trim, hs, h.retained_of_trim hs⟩, fun ⟨h, hs, ht⟩ ↦ ⟨h.trim hs.1 ht.2, hs⟩⟩

/-- The paths of `Fact(G)` are those of the trimmed graph. -/
theorem fact_path_iff {s t : ι} {W : List α} {ms : List μ} :
    G.fact.Path s W ms t ↔ G.trim.Path s W ms t := by
  induction W generalizing s ms with
  | nil => simp only [path_nil_iff]
  | cons b W ih =>
    simp only [path_cons_iff, ih]
    rfl

/-- The initial state of an accepting path is retained, and so is its final state. -/
theorem retained_of_accepting {s t : ι} {W : List α} {ms : List μ} (hs : G.Init s) (ht : G.Final t)
    (h : G.Path s W ms t) : G.Retained s ∧ G.Retained t :=
  ⟨⟨.of_init hs, .of_path h (.of_final ht)⟩, ⟨(Reach.of_init hs).path h, .of_final ht⟩⟩

/-- The trim removes no accepting path and adds none: the trimmed graph accepts the same words with
the same marks. -/
theorem trim_accepts {W : List α} {ms : List μ} : G.trim.Accepts W ms ↔ G.Accepts W ms := by
  constructor
  · rintro ⟨s, t, hs, ht, h⟩
    exact ⟨s, t, hs.1, ht.1, h.of_trim⟩
  · rintro ⟨s, t, hs, ht, h⟩
    obtain ⟨hs', ht'⟩ := retained_of_accepting hs ht h
    exact ⟨s, t, ⟨hs, hs'⟩, ⟨ht, ht'⟩, h.trim hs'.1 ht'.2⟩

/-- The retained states of the trimmed graph are the retained states of the graph. -/
theorem trim_retained {s : ι} : G.trim.Retained s ↔ G.Retained s := by
  constructor
  · rintro ⟨⟨i, W, ms, hi, hp⟩, -⟩
    exact hp.retained_of_trim hi.2
  · rintro ⟨⟨i, U, mu, hi, hU⟩, ⟨f, V, mv, hf, hV⟩⟩
    have hs : G.Retained s := ⟨⟨i, U, mu, hi, hU⟩, ⟨f, V, mv, hf, hV⟩⟩
    obtain ⟨hi', -⟩ := retained_of_accepting hi hf (hU.append hV)
    have hf' : G.Retained f := ⟨hs.1.path hV, .of_final hf⟩
    exact ⟨⟨i, U, mu, ⟨hi, hi'⟩, hU.trim hi'.1 hs.2⟩, ⟨f, V, mv, ⟨hf, hf'⟩, hV.trim hs.1 hf'.2⟩⟩

/-- The trim gives every path between retained states a stem from an initial state and a suffix to a
final state, and the three together are an accepting path. -/
theorem exists_stem_suffix {s t : ι} {W : List α} {ms : List μ} (h : G.Path s W ms t)
    (hs : G.Reach s) (ht : G.CoReach t) :
    ∃ i f U mu V mv, G.Init i ∧ G.Final f ∧ G.Path i U mu s ∧ G.Path t V mv f ∧
      G.Path i (U ++ W ++ V) (mu ++ ms ++ mv) f := by
  obtain ⟨i, U, mu, hi, hU⟩ := hs
  obtain ⟨f, V, mv, hf, hV⟩ := ht
  exact ⟨i, f, U, mu, V, mv, hi, hf, hU, hV, (hU.append h).append hV⟩

/-- An accepting path that spells `U W V` passes through retained states before and after `W`. -/
theorem Path.split_middle {i f : ι} {U W V : List α} {ms : List μ} (hi : G.Init i) (hf : G.Final f)
    (h : G.Path i (U ++ W ++ V) ms f) :
    ∃ s t, G.Retained s ∧ G.Retained t ∧ G.Path i U (ms.take U.length) s ∧
      G.Path s W ((ms.drop U.length).take W.length) t ∧
        G.Path t V (ms.drop (U.length + W.length)) f := by
  rw [List.append_assoc] at h
  obtain ⟨s, hU, hrest⟩ := h.split
  obtain ⟨t, hW, hV⟩ := hrest.split
  rw [List.drop_drop] at hV
  have hs : G.Reach s := (Reach.of_init hi).path hU
  have ht : G.CoReach t := .of_path hV (.of_final hf)
  exact ⟨s, t, ⟨hs, .of_path hW ht⟩, ⟨hs.path hW, ht⟩, hU, hW, hV⟩

/-- `Fact(G)` accepts exactly what the paths between retained states spell. -/
theorem fact_accepts {W : List α} {ms : List μ} : G.fact.Accepts W ms ↔ G.Spelled W ms := by
  constructor
  · rintro ⟨s, t, hs, ht, h⟩
    exact ⟨s, t, hs, ht, (fact_path_iff.1 h).of_trim⟩
  · rintro ⟨s, t, hs, ht, h⟩
    exact ⟨s, t, hs, ht, fact_path_iff.2 (h.trim hs.1 ht.2)⟩

/-- The general form of Lemma 6, with marks: the paths between retained states spell exactly the
factors of the accepted words, with the marks of the middle of an accepting path. -/
theorem spelled_iff {W : List α} {ms : List μ} :
    G.Spelled W ms ↔
      ∃ U V mu mv, mu.length = U.length ∧ ms.length = W.length ∧
        G.Accepts (U ++ W ++ V) (mu ++ ms ++ mv) := by
  constructor
  · rintro ⟨s, t, hs, ht, h⟩
    obtain ⟨i, f, U, mu, V, mv, hi, hf, hU, -, hp⟩ := exists_stem_suffix h hs.1 ht.2
    exact ⟨U, V, mu, mv, hU.length_eq, h.length_eq, i, f, hi, hf, hp⟩
  · rintro ⟨U, V, mu, mv, hmu, hms, i, f, hi, hf, hp⟩
    obtain ⟨s, t, hs, ht, -, hW, -⟩ := hp.split_middle hi hf
    rw [← hmu, List.append_assoc, List.drop_left, ← hms, List.take_left] at hW
    exact ⟨s, t, hs, ht, hW⟩

/-- Lemma 6 in general, for words: `Fact(G)` accepts exactly the factors of the words `G` accepts.
-/
theorem fact_acceptsWord_iff {W : List α} :
    G.fact.AcceptsWord W ↔ ∃ U V, G.AcceptsWord (U ++ W ++ V) := by
  constructor
  · rintro ⟨ms, h⟩
    obtain ⟨U, V, mu, mv, -, -, hp⟩ := spelled_iff.1 (fact_accepts.1 h)
    exact ⟨U, V, _, hp⟩
  · rintro ⟨U, V, ms, i, f, hi, hf, hp⟩
    obtain ⟨s, t, hs, ht, -, hW, -⟩ := hp.split_middle hi hf
    exact ⟨_, fact_accepts.2 ⟨s, t, hs, ht, hW⟩⟩

/-- A factor of a spelled word is spelled, with the marks of its bytes. -/
theorem Spelled.factor {U W V : List α} {ms : List μ} (h : G.Spelled (U ++ W ++ V) ms) :
    G.Spelled W ((ms.drop U.length).take W.length) := by
  obtain ⟨s, t, hs, ht, hp⟩ := h
  rw [List.append_assoc] at hp
  obtain ⟨r, hU, hrest⟩ := hp.split
  obtain ⟨r', hW, hV⟩ := hrest.split
  have hr : G.Reach r := hs.1.path hU
  have hr' : G.CoReach r' := .of_path hV ht.2
  exact ⟨r, r', ⟨hr, .of_path hW hr'⟩, ⟨hr.path hW, hr'⟩, hW⟩

/-! ### Origins, `Occ` and `Bad` -/

section Origin

variable (J : MarkedGraph α Bool ι)

/-- `Occ_J`: the candidates `(W, o)`, with `o` an offset of `W`, such that some path of the trimmed
`J` spells `W`. -/
def Occ (W : List α) (o : ℕ) : Prop := o < W.length ∧ ∃ ms, J.Spelled W ms

/-- `Bad_J`: the candidates `(W, o)` such that some path of the trimmed `J` spells `W` without
having origin `o`. -/
def Bad (W : List α) (o : ℕ) : Prop := o < W.length ∧ ∃ ms, J.Spelled W ms ∧ ¬ HasOrigin ms o

variable {J}

/-- A candidate in `Bad_J` is in `Occ_J`. -/
theorem Bad.occ {W : List α} {o : ℕ} (h : J.Bad W o) : J.Occ W o := ⟨h.1, h.2.imp fun _ h ↦ h.1⟩

/-- A candidate is in `Occ_J` and outside `Bad_J` exactly when some path spells its window and every
path that does has its origin. -/
theorem occ_and_not_bad_iff {W : List α} {o : ℕ} :
    J.Occ W o ∧ ¬ J.Bad W o ↔ (∃ ms, J.Spelled W ms) ∧ ∀ ms, J.Spelled W ms → HasOrigin ms o := by
  constructor
  · rintro ⟨⟨ho, hex⟩, hbad⟩
    refine ⟨hex, fun ms hms ↦ ?_⟩
    by_contra hno
    exact hbad ⟨ho, ms, hms, hno⟩
  · rintro ⟨⟨ms, hms⟩, hall⟩
    have ho : o < W.length := by
      have hlt := (hall ms hms).lt_length
      obtain ⟨s, t, -, -, hp⟩ := hms
      rwa [hp.length_eq] at hlt
    exact ⟨⟨ho, ms, hms⟩, fun ⟨_, ms', hms', hno⟩ ↦ hno (hall ms' hms')⟩

end Origin

/-! ### Products -/

section Product

variable {ν : Type x} {κ : Type*} (G) (H : MarkedGraph α ν κ)

/-- The product of two graphs: both read the same byte, and the edge carries the pair of their
marks. -/
def prod : MarkedGraph α (μ × ν) (ι × κ) where
  Edge s b m t := G.Edge s.1 b m.1 t.1 ∧ H.Edge s.2 b m.2 t.2
  Init s := G.Init s.1 ∧ H.Init s.2
  Final s := G.Final s.1 ∧ H.Final s.2

/-- The same graph with every mark `m` replaced by `f m`. -/
def mapMark (f : μ → ν) : MarkedGraph α ν ι where
  Edge s b n t := ∃ m, f m = n ∧ G.Edge s b m t
  Init := G.Init
  Final := G.Final

variable {G H}

/-- A path of the product is a pair of paths that spell the same word. -/
theorem prod_path_iff {s t : ι × κ} {W : List α} {ms : List (μ × ν)} :
    (G.prod H).Path s W ms t ↔
      G.Path s.1 W (ms.map Prod.fst) t.1 ∧ H.Path s.2 W (ms.map Prod.snd) t.2 := by
  induction W generalizing s ms with
  | nil =>
    cases ms with
    | nil => simp [Prod.ext_iff]
    | cons m ms => exact ⟨fun h ↦ h.elim, fun h ↦ h.1.elim⟩
  | cons b W ih =>
    cases ms with
    | nil => exact ⟨fun h ↦ h.elim, fun h ↦ h.1.elim⟩
    | cons m ms =>
      simp only [path_cons, List.map_cons, ih]
      constructor
      · rintro ⟨r, ⟨h₁, h₂⟩, h₃, h₄⟩
        exact ⟨⟨r.1, h₁, h₃⟩, ⟨r.2, h₂, h₄⟩⟩
      · rintro ⟨⟨r₁, h₁, h₃⟩, ⟨r₂, h₂, h₄⟩⟩
        exact ⟨(r₁, r₂), ⟨h₁, h₂⟩, h₃, h₄⟩

/-- Two paths that spell the same word are a path of the product, with the marks paired. -/
theorem Path.prod {s t : ι} {s' t' : κ} {W : List α} {ms : List μ} {ns : List ν}
    (h : G.Path s W ms t) (h' : H.Path s' W ns t') :
    (G.prod H).Path (s, s') W (ms.zip ns) (t, t') := by
  have hlen : ms.length = ns.length := h.length_eq.trans h'.length_eq.symm
  rw [prod_path_iff, ← List.unzip_fst, ← List.unzip_snd, List.unzip_zip hlen]
  exact ⟨h, h'⟩

/-- The product accepts a word with paired marks exactly when both graphs accept it with their
marks. -/
theorem prod_accepts_iff {W : List α} {ms : List (μ × ν)} :
    (G.prod H).Accepts W ms ↔ G.Accepts W (ms.map Prod.fst) ∧ H.Accepts W (ms.map Prod.snd) := by
  constructor
  · rintro ⟨s, t, hs, ht, h⟩
    obtain ⟨h₁, h₂⟩ := prod_path_iff.1 h
    exact ⟨⟨s.1, t.1, hs.1, ht.1, h₁⟩, ⟨s.2, t.2, hs.2, ht.2, h₂⟩⟩
  · rintro ⟨⟨s, t, hs, ht, h⟩, ⟨s', t', hs', ht', h'⟩⟩
    exact ⟨(s, s'), (t, t'), ⟨hs, hs'⟩, ⟨ht, ht'⟩, prod_path_iff.2 ⟨h, h'⟩⟩

/-- A path of the graph with marks mapped is a path of the graph, with its marks mapped. -/
theorem mapMark_path_iff {f : μ → ν} {s t : ι} {W : List α} {ns : List ν} :
    (G.mapMark f).Path s W ns t ↔ ∃ ms, ms.map f = ns ∧ G.Path s W ms t := by
  induction W generalizing s ns with
  | nil =>
    simp only [path_nil_iff]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨[], rfl, rfl, rfl⟩
    · rintro ⟨ms, hms, rfl, rfl⟩
      exact ⟨hms.symm, rfl⟩
  | cons b W ih =>
    constructor
    · intro h
      obtain ⟨n, ns', r, rfl, ⟨m, rfl, he⟩, hr⟩ := path_cons_iff.1 h
      obtain ⟨ms, rfl, hp⟩ := ih.1 hr
      exact ⟨m :: ms, rfl, r, he, hp⟩
    · rintro ⟨ms, rfl, h⟩
      obtain ⟨m, ms', r, rfl, he, hr⟩ := path_cons_iff.1 h
      exact ⟨r, ⟨m, rfl, he⟩, ih.2 ⟨ms', rfl, hr⟩⟩

/-- The graph with marks mapped accepts a word with the mapped marks of the accepting paths. -/
theorem mapMark_accepts_iff {f : μ → ν} {W : List α} {ns : List ν} :
    (G.mapMark f).Accepts W ns ↔ ∃ ms, ms.map f = ns ∧ G.Accepts W ms := by
  constructor
  · rintro ⟨s, t, hs, ht, h⟩
    obtain ⟨ms, hms, hp⟩ := mapMark_path_iff.1 h
    exact ⟨ms, hms, s, t, hs, ht, hp⟩
  · rintro ⟨ms, hms, s, t, hs, ht, hp⟩
    exact ⟨s, t, hs, ht, mapMark_path_iff.2 ⟨ms, hms, hp⟩⟩

end Product

/-! ### Short paths -/

/-- A path that repeats a state can be cut: a path of at least as many bytes as a finite set of
states that is closed under the edges and holds its first state has a shorter path between the same
two states. -/
theorem Path.exists_shorter {C : Set ι} (hfin : C.Finite)
    (hcl : ∀ ⦃s b m t⦄, s ∈ C → G.Edge s b m t → t ∈ C) {s t : ι} {W : List α} {ms : List μ}
    (h : G.Path s W ms t) (hs : s ∈ C) (hlen : C.ncard ≤ W.length) :
    ∃ W' ms', G.Path s W' ms' t ∧ W'.length < W.length := by
  choose f hf₁ hf₂ using h.take_drop
  have hcard : C.ncard < (↑(Finset.range (W.length + 1)) : Set ℕ).ncard := by
    rw [Set.ncard_coe_finset, Finset.card_range]
    omega
  obtain ⟨i, hi, i', hi', hne, heq⟩ := Set.exists_ne_map_eq_of_ncard_lt_of_maps_to hcard
    (f := f) (fun i _ ↦ (hf₁ i).mem_of_closed hcl hs) hfin
  have key : ∀ i i' : ℕ, i < i' → i' ≤ W.length → f i = f i' →
      ∃ W' ms', G.Path s W' ms' t ∧ W'.length < W.length := by
    intro i i' hlt hle heq
    have h₂ := hf₂ i'
    rw [← heq] at h₂
    refine ⟨W.take i ++ W.drop i', ms.take i ++ ms.drop i', (hf₁ i).append h₂, ?_⟩
    rw [List.length_append, List.length_take, List.length_drop]
    omega
  rw [Finset.mem_coe, Finset.mem_range] at hi hi'
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact key i i' hlt (by omega) heq
  · exact key i' i hgt (by omega) heq.symm

/-- A shortest path repeats no state: inside a finite set of states closed under the edges, two
states joined by a path are joined by a path of fewer bytes than the set has states. -/
theorem Path.exists_length_lt {C : Set ι} (hfin : C.Finite)
    (hcl : ∀ ⦃s b m t⦄, s ∈ C → G.Edge s b m t → t ∈ C) {s t : ι} {W : List α} {ms : List μ}
    (h : G.Path s W ms t) (hs : s ∈ C) :
    ∃ W' ms', G.Path s W' ms' t ∧ W'.length < C.ncard := by
  induction hn : W.length using Nat.strong_induction_on generalizing W ms with
  | _ n ih =>
    rcases Nat.lt_or_ge W.length C.ncard with hlt | hge
    · exact ⟨W, ms, h, hlt⟩
    · obtain ⟨W', ms', h', hlen⟩ := h.exists_shorter hfin hcl hs hge
      exact ih W'.length (hn ▸ hlen) h' rfl

/-- Over finitely many states, two states joined by a path are joined by a path of fewer bytes than
there are states. -/
theorem Path.exists_length_lt_card [Finite ι] {s t : ι} {W : List α} {ms : List μ}
    (h : G.Path s W ms t) :
    ∃ W' ms', G.Path s W' ms' t ∧ W'.length < Nat.card ι := by
  obtain ⟨W', ms', h', hlen⟩ := h.exists_length_lt
    (C := Set.univ) Set.finite_univ (fun _ _ _ _ _ _ ↦ trivial)
    trivial
  exact ⟨W', ms', h', by rwa [Set.ncard_univ] at hlen⟩

section ShortProduct

variable {ν : Type x} {κ : Type*} {H : MarkedGraph α ν κ}

/-- Two paths that spell one word, each inside a finite set of states closed under the edges of its
graph, can be replaced by two paths between the same states that spell one word of fewer bytes than
the product of the sizes of the two sets. -/
theorem Path.exists_length_lt_mul {C : Set ι} {D : Set κ} (hC : C.Finite) (hD : D.Finite)
    (hclC : ∀ ⦃s b m t⦄, s ∈ C → G.Edge s b m t → t ∈ C)
    (hclD : ∀ ⦃s b m t⦄, s ∈ D → H.Edge s b m t → t ∈ D) {s t : ι} {s' t' : κ} {W : List α}
    {ms : List μ} {ns : List ν} (h : G.Path s W ms t) (h' : H.Path s' W ns t') (hs : s ∈ C)
    (hs' : s' ∈ D) :
    ∃ W' ms' ns', G.Path s W' ms' t ∧ H.Path s' W' ns' t' ∧ W'.length < C.ncard * D.ncard := by
  obtain ⟨W', mns, hp, hlen⟩ := (h.prod h').exists_length_lt
    (G := G.prod H) (C := C ×ˢ D) (hC.prod hD)
    (fun p b m q hp he ↦ ⟨hclC hp.1 he.1, hclD hp.2 he.2⟩) ⟨hs, hs'⟩
  obtain ⟨h₁, h₂⟩ := prod_path_iff.1 hp
  exact ⟨W', _, _, h₁, h₂, by rwa [Set.ncard_prod] at hlen⟩

/-- Over finitely many states, two paths that spell one word can be replaced by two paths between
the same states that spell one word of fewer bytes than the product of the two state counts. -/
theorem Path.exists_length_lt_card_mul [Finite ι] [Finite κ] {s t : ι} {s' t' : κ} {W : List α}
    {ms : List μ} {ns : List ν} (h : G.Path s W ms t) (h' : H.Path s' W ns t') :
    ∃ W' ms' ns', G.Path s W' ms' t ∧ H.Path s' W' ns' t' ∧
      W'.length < Nat.card ι * Nat.card κ := by
  obtain ⟨W', mns, hp, hlen⟩ := (h.prod h').exists_length_lt_card
  obtain ⟨h₁, h₂⟩ := prod_path_iff.1 hp
  exact ⟨W', _, _, h₁, h₂, by rwa [Nat.card_prod] at hlen⟩

variable {ξ : Type*} {ρ : Type*} {K : MarkedGraph α ξ ρ}

/-- Three paths that spell one word, each inside a finite set of states closed under the edges of
its graph, can be replaced by three paths between the same states that spell one word of fewer bytes
than the product of the sizes of the three sets. The third graph can be a finite component run
beside the other two, such as a counter with a bit. -/
theorem Path.exists_length_lt_mul_mul {C : Set ι} {D : Set κ} {E : Set ρ} (hC : C.Finite)
    (hD : D.Finite) (hE : E.Finite) (hclC : ∀ ⦃s b m t⦄, s ∈ C → G.Edge s b m t → t ∈ C)
    (hclD : ∀ ⦃s b m t⦄, s ∈ D → H.Edge s b m t → t ∈ D)
    (hclE : ∀ ⦃s b m t⦄, s ∈ E → K.Edge s b m t → t ∈ E) {s t : ι} {s' t' : κ} {s'' t'' : ρ}
    {W : List α} {ms : List μ} {ns : List ν} {ks : List ξ} (h : G.Path s W ms t)
    (h' : H.Path s' W ns t') (h'' : K.Path s'' W ks t'') (hs : s ∈ C) (hs' : s' ∈ D)
    (hs'' : s'' ∈ E) :
    ∃ W' ms' ns' ks', G.Path s W' ms' t ∧ H.Path s' W' ns' t' ∧ K.Path s'' W' ks' t'' ∧
      W'.length < C.ncard * D.ncard * E.ncard := by
  obtain ⟨W', mns, ks', hp, hk, hlen⟩ := (h.prod h').exists_length_lt_mul
    (G := G.prod H) (C := C ×ˢ D) (D := E)
    (hC.prod hD) hE (fun p b m q hp he ↦ ⟨hclC hp.1 he.1, hclD hp.2 he.2⟩) hclE h'' ⟨hs, hs'⟩ hs''
  obtain ⟨h₁, h₂⟩ := prod_path_iff.1 hp
  exact ⟨W', _, _, ks', h₁, h₂, hk, by rwa [Set.ncard_prod] at hlen⟩

/-- Over finitely many states, three paths that spell one word can be replaced by three paths
between the same states that spell one word of fewer bytes than the product of the three state
counts. -/
theorem Path.exists_length_lt_card_mul_mul [Finite ι] [Finite κ] [Finite ρ] {s t : ι} {s' t' : κ}
    {s'' t'' : ρ} {W : List α} {ms : List μ} {ns : List ν} {ks : List ξ} (h : G.Path s W ms t)
    (h' : H.Path s' W ns t') (h'' : K.Path s'' W ks t'') :
    ∃ W' ms' ns' ks', G.Path s W' ms' t ∧ H.Path s' W' ns' t' ∧ K.Path s'' W' ks' t'' ∧
      W'.length < Nat.card ι * Nat.card κ * Nat.card ρ := by
  obtain ⟨W', mns, ks', hp, hk, hlen⟩ := (h.prod h').exists_length_lt_card_mul h''
  obtain ⟨h₁, h₂⟩ := prod_path_iff.1 hp
  exact ⟨W', _, _, ks', h₁, h₂, hk, by rwa [Nat.card_prod] at hlen⟩

end ShortProduct

/-- An accepted word can be replaced by an accepted word of fewer bytes than a finite set of states
that holds the initial states and is closed under the edges. -/
theorem Accepts.exists_length_lt {C : Set ι} (hfin : C.Finite) (hinit : ∀ s, G.Init s → s ∈ C)
    (hcl : ∀ ⦃s b m t⦄, s ∈ C → G.Edge s b m t → t ∈ C) {W : List α} {ms : List μ}
    (h : G.Accepts W ms) :
    ∃ W' ms', G.Accepts W' ms' ∧ W'.length < C.ncard := by
  obtain ⟨s, t, hs, ht, hp⟩ := h
  obtain ⟨W', ms', hp', hlen⟩ := hp.exists_length_lt hfin hcl (hinit s hs)
  exact ⟨W', ms', ⟨s, t, hs, ht, hp'⟩, hlen⟩

/-!
### A graph of three states in a row

The states `0`, `1`, `2` in a row over one byte, the first edge marked, with a fourth state `3` that
leads nowhere: the definitions above hold where they should and fail where they should.
-/

/-- The graph `0 → 1 → 2` over the byte `()`, with the edge from `0` marked, initial state `0` and
final state `2`, and an edge `0 → 3` into a state from which no final state is reached. -/
def row : MarkedGraph Unit Bool ℕ where
  Edge s _ m t := (s = 0 ∧ m = true ∧ (t = 1 ∨ t = 3)) ∨ (s = 1 ∧ m = false ∧ t = 2)
  Init s := s = 0
  Final s := s = 2

/-- The graph `row` accepts `() ()` with the marks `true, false`. -/
theorem row_accepts : row.Accepts [(), ()] [true, false] :=
  ⟨0, 2, rfl, rfl, 1, Or.inl ⟨rfl, rfl, Or.inl rfl⟩, 2, Or.inr ⟨rfl, rfl, rfl⟩, rfl⟩

/-- The state `3` of `row` reaches no final state. -/
theorem row_not_coReach : ¬ row.CoReach 3 := by
  rintro ⟨f, W, ms, hf, hp⟩
  cases W with
  | nil =>
    obtain ⟨-, rfl⟩ := path_nil_iff.1 hp
    exact absurd (show (3 : ℕ) = 2 from hf) (by decide)
  | cons b W =>
    obtain ⟨m, ms', r, -, he, -⟩ := path_cons_iff.1 hp
    rcases he with ⟨h, -⟩ | ⟨h, -⟩ <;> exact absurd h (by decide)

/-- The state `1` is retained and the state `3` is reached and not retained; the path from `0` to
`3` is a path of the graph and not of its trim, and the byte from `1` to `2` is spelled between
retained states, unmarked. -/
theorem row_trim :
    row.Retained 1 ∧ row.Reach 3 ∧ ¬ row.Retained 3 ∧ row.Path 0 [()] [true] 3 ∧
      ¬ row.trim.Path 0 [()] [true] 3 ∧
      row.Spelled [()] [false] ∧ ¬ row.Spelled [()] [true, false] := by
  have h01 : row.Path 0 [()] [true] 1 := ⟨1, Or.inl ⟨rfl, rfl, Or.inl rfl⟩, rfl⟩
  have h03 : row.Path 0 [()] [true] 3 := ⟨3, Or.inl ⟨rfl, rfl, Or.inr rfl⟩, rfl⟩
  have h12 : row.Path 1 [()] [false] 2 := ⟨2, Or.inr ⟨rfl, rfl, rfl⟩, rfl⟩
  have r1 : row.Retained 1 := ⟨⟨0, _, _, rfl, h01⟩, ⟨2, _, _, rfl, h12⟩⟩
  have r2 : row.Retained 2 := ⟨r1.1.path h12, .of_final rfl⟩
  refine ⟨r1, ⟨0, _, _, rfl, h03⟩, fun h ↦
    row_not_coReach h.2, h03, fun h ↦ ?_, ⟨1, 2, r1, r2, h12⟩, ?_⟩
  · obtain ⟨r, he, hr⟩ := h
    obtain rfl : r = 3 := hr
    exact row_not_coReach he.2.2.2
  · rintro ⟨s, t, -, -, hp⟩
    exact absurd hp.length_eq (by decide)

/-- Over the row, the candidate `(()(), 0)` is in `Occ` and not in `Bad`, and `(()(), 1)` is in
`Bad`: the one path that spells two bytes has origin `0`. -/
theorem row_occ_bad : row.Occ [(), ()] 0 ∧ ¬ row.Bad [(), ()] 0 ∧ row.Bad [(), ()] 1 := by
  obtain ⟨i, f, hi, hf, hp⟩ := row_accepts
  obtain ⟨hi', hf'⟩ := retained_of_accepting hi hf hp
  have hsp : row.Spelled [(), ()] [true, false] := ⟨i, f, hi', hf', hp⟩
  have hall : ∀ ms, row.Spelled [(), ()] ms → ms = [true, false] := by
    rintro ms ⟨s, t, -, -, h⟩
    obtain ⟨m, ms', r, rfl, he, hr⟩ := path_cons_iff.1 h
    obtain ⟨m', ms'', r', rfl, he', hr'⟩ := path_cons_iff.1 hr
    obtain ⟨rfl, -⟩ := path_nil_iff.1 hr'
    rcases he with ⟨rfl, rfl, hr1 | hr1⟩ | ⟨rfl, -, rfl⟩
    · subst hr1
      rcases he' with ⟨h, -⟩ | ⟨-, rfl, -⟩
      · exact absurd h (by decide)
      · rfl
    · subst hr1
      rcases he' with ⟨h, -⟩ | ⟨h, -⟩ <;> exact absurd h (by decide)
    · rcases he' with ⟨h, -⟩ | ⟨h, -⟩ <;> exact absurd h (by decide)
  refine ⟨⟨by decide, _, hsp⟩, ?_, ⟨by decide, _, hsp, by decide⟩⟩
  rintro ⟨-, ms, hms, hno⟩
  rw [hall ms hms] at hno
  exact hno (by decide)

end MarkedGraph

end SplitPoints
