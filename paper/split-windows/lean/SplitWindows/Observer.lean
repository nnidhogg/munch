module

public import Mathlib.Data.Set.Finite.Powerset
public import SplitWindows.Armed
public import SplitWindows.FactorGraph
public import SplitWindows.SmallExamples

/-!
# Theorem 11, global completeness

Section 9.4, Theorem 11 (Global completeness): the characterization of the certificates the model
misses through the two marked graphs `Z` and `Φ`, the observer with its state count, and the
decision of global completeness with a shortest missed window.

The model misses `(W, o)` exactly when `(W, o)` is in `Occ_Z`, in `Bad_Φ` and outside `Bad_Z`
(`missed_iff_occ_bad`).

The observer is defined for any two marked graphs `G` and `H` with Boolean marks. It reads a window
with one byte marked. Before the mark its state is one set per graph, the ends of the paths of the
trimmed graph that spell the prefix read so far, initially every retained state. At the marked byte
each set is split into the right set, the ends of the marked edges from it, and the wrong set, the
ends of the unmarked ones. After the mark, the new right set is the set of ends of the unmarked
edges from the right set, and the new wrong set holds the ends of all edges from the wrong set and
of the marked edges from the right set. `observe_of_le` and `observe_of_lt` say that these sets are
what they are meant to be: before the mark the ends of the paths that spell the prefix, after it the
ends of the paths that have origin `o` and the ends of those that do not. The observer accepts when
the right set of `G` is not empty, the wrong set of `G` is empty and the wrong set of `H` is not
empty, which for `Z` and `Φ` says that the candidate is missed (`observer_accepts_iff`). Its states
are one subset or two subsets of the retained states of each graph, `2 ^ (N + f) + 4 ^ (N + f)` in
all (`ncard_obsStates`), and since its run is a fold of a deterministic step, a window whose run
repeats a state before the mark or after it can be cut, so every accepted window has an accepted
window of fewer bytes than there are states (`exists_short_observe`).

For the token automaton this gives the decision: the model is globally complete exactly when it
misses no window of length below the bound, and when it is not, a shortest missed window exists, has
at least two bytes and fewer than the bound, and comes with its origin, a completely tokenizable
input that contains it and a factorization of a word of `X*` that covers the last byte of the
occurrence from another origin.
-/

@[expose] public section

namespace SplitPoints

universe u v w x

/-! ### Lists -/

/-- An offset of a list splits it into the bytes before it, its byte and the bytes after it. -/
theorem exists_split_of_lt {β : Type*} {W : List β} {o : ℕ} (ho : o < W.length) :
    ∃ w₁ b w₂, W = w₁ ++ b :: w₂ ∧ w₁.length = o :=
  ⟨W.take o, W[o], W.drop (o + 1), by rw [← List.drop_eq_getElem_cons ho, List.take_append_drop],
    by rw [List.length_take]; omega⟩

/-- Marks that continue past an offset have that offset as origin exactly when its mark is set and
no later one is. -/
theorem hasOrigin_append_cons {ms₁ ms₂ : List Bool} {m : Bool} :
    HasOrigin (ms₁ ++ m :: ms₂) ms₁.length ↔ m = true ∧ ∀ m' ∈ ms₂, m' = false := by
  unfold HasOrigin
  rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
  constructor
  · rintro ⟨hm, hlater⟩
    refine ⟨Option.some.inj hm, fun m' hm' ↦ ?_⟩
    obtain ⟨k, hk⟩ := List.getElem?_of_mem hm'
    have := hlater (ms₁.length + 1 + k) (by omega)
    rw [List.getElem?_append_right (by omega),
      show ms₁.length + 1 + k - ms₁.length = k + 1 by omega,
      List.getElem?_cons_succ, hk] at this
    cases m' with
    | false => rfl
    | true => exact absurd rfl this
  · rintro ⟨rfl, hall⟩
    refine ⟨rfl, fun j hj h ↦ ?_⟩
    rw [List.getElem?_append_right (by omega)] at h
    obtain ⟨k, hk⟩ : ∃ k, j - ms₁.length = k + 1 := ⟨j - ms₁.length - 1, by omega⟩
    rw [hk, List.getElem?_cons_succ] at h
    exact Bool.noConfusion (hall true (List.mem_of_getElem? h))

namespace MarkedGraph

/-! ### Folds of a deterministic step -/

section Fold

variable {S : Type*} {β : Type*} (f : S → β → S)

/-- The graph of a deterministic step: one unmarked edge per state and byte. -/
def ofStep : MarkedGraph β Unit S where
  Edge s b _ t := t = f s b
  Init _ := True
  Final _ := True

variable {f}

/-- A path of the graph of a deterministic step from `s` that spells `w` ends at `w.foldl f s`. -/
theorem ofStep_path {s t : S} {w : List β} {ms : List Unit} (h : (ofStep f).Path s w ms t) :
    t = w.foldl f s := by
  induction w generalizing s ms with
  | nil =>
    obtain ⟨-, rfl⟩ := path_nil_iff.1 h
    rfl
  | cons b w ih =>
    obtain ⟨m, ms', r, rfl, he, hr⟩ := path_cons_iff.1 h
    obtain rfl : r = f s b := he
    exact ih hr

/-- The graph of a deterministic step has a path from `s` that spells `w`, with one unit mark per
byte, to `w.foldl f s`. -/
theorem ofStep_path_foldl (s : S) (w : List β) :
    (ofStep f).Path s w (List.replicate w.length ()) (w.foldl f s) := by
  induction w generalizing s with
  | nil => rfl
  | cons b w ih => exact ⟨f s b, rfl, ih (f s b)⟩

/-- A fold that stays inside a finite set of states closed under the step is the fold of a list of
fewer bytes than the set has states: a list whose fold repeats a state can be cut. -/
theorem exists_short_foldl {C : Set S} (hfin : C.Finite) (hcl : ∀ s ∈ C, ∀ b, f s b ∈ C) {s : S}
    (hs : s ∈ C) (w : List β) :
    ∃ w' : List β, w'.foldl f s = w.foldl f s ∧ w'.length < C.ncard := by
  obtain ⟨w', ms', hp, hlen⟩ := (ofStep_path_foldl s w).exists_length_lt (G := ofStep f) hfin
    (fun s b _ t hs he ↦ by obtain rfl : t = f s b := he; exact hcl s hs b) hs
  exact ⟨w', (ofStep_path hp).symm, hlen⟩

/-- The fold of the step that doubles a number is not a constant: the graph of a step has the paths
it should. -/
example : (ofStep fun (s : ℕ) (_ : Unit) ↦ 2 * s).Path 1 [(), ()] [(), ()] 4 ∧
    ¬ (ofStep fun (s : ℕ) (_ : Unit) ↦ 2 * s).Path 1 [(), ()] [(), ()] 3 :=
  ⟨ofStep_path_foldl 1 [(), ()], fun h ↦ absurd (ofStep_path h) (by decide)⟩

end Fold

/-! ### The sets one graph contributes -/

section One

variable {α : Type u} {μ : Type v} {ι : Type w}

/-- A path that spells `w₁ b w₂` is a path over `w₁`, an edge that reads `b` and a path over `w₂`.
-/
theorem path_append_cons_iff {G : MarkedGraph α μ ι} {s t : ι} {w₁ w₂ : List α} {b : α}
    {ms : List μ} :
    G.Path s (w₁ ++ b :: w₂) ms t ↔
      ∃ ms₁ m ms₂ r r', ms = ms₁ ++ m :: ms₂ ∧ ms₁.length = w₁.length ∧
      G.Path s w₁ ms₁ r ∧ G.Edge r b m r' ∧ G.Path r' w₂ ms₂ t := by
  constructor
  · intro h
    obtain ⟨r, h₁, h₂⟩ := h.split
    obtain ⟨m, ms', r', heq, he, hr'⟩ := path_cons_iff.1 h₂
    exact ⟨_, m, ms', r, r', by rw [← heq, List.take_append_drop], h₁.length_eq, h₁, he, hr'⟩
  · rintro ⟨ms₁, m, ms₂, r, r', rfl, -, h₁, he, h₂⟩
    exact h₁.append ⟨r', he, h₂⟩

variable (J : MarkedGraph α Bool ι)

/-- The ends of the edges of the trimmed graph that leave the set `S`, read `b` and carry the mark
`m`. -/
def stepMark (S : Set ι) (b : α) (m : Bool) : Set ι := {t | ∃ s ∈ S, J.trim.Edge s b m t}

/-- The ends of the edges of the trimmed graph that leave the set `S` and read `b`. -/
def stepAll (S : Set ι) (b : α) : Set ι := {t | ∃ s ∈ S, ∃ m, J.trim.Edge s b m t}

/-- The split at the marked byte: an edge from the set goes to the right set when marked and to the
wrong set otherwise. -/
def markSplit (S : Set ι) (b : α) : Set ι × Set ι := (J.stepMark S b true, J.stepMark S b false)

/-- The step after the mark on a pair of a right and a wrong set: the new right set is the set of
ends of the unmarked edges from the right set, and the new wrong set is the set of ends of all edges
from the wrong set together with the ends of the marked edges from the right set. -/
def stepSplit (P : Set ι × Set ι) (b : α) : Set ι × Set ι :=
  (J.stepMark P.1 b false, J.stepAll P.2 b ∪ J.stepMark P.1 b true)

/-- The ends of the paths between retained states that spell `w`. -/
def ends (w : List α) : Set ι := {t | ∃ s ms, J.Retained s ∧ J.Retained t ∧ J.Path s w ms t}

/-- The ends of the paths between retained states that spell `W` and have origin `o`. -/
def rightEnds (W : List α) (o : ℕ) : Set ι :=
  {t | ∃ s ms, J.Retained s ∧ J.Retained t ∧ J.Path s W ms t ∧ HasOrigin ms o}

/-- The ends of the paths between retained states that spell `W` and do not have origin `o`. -/
def wrongEnds (W : List α) (o : ℕ) : Set ι :=
  {t | ∃ s ms, J.Retained s ∧ J.Retained t ∧ J.Path s W ms t ∧ ¬ HasOrigin ms o}

variable {J}

/-- The ends of the edges of the trimmed graph that leave a set with a given byte and mark are
retained. -/
theorem stepMark_subset (S : Set ι) (b : α) (m : Bool) : J.stepMark S b m ⊆ {s | J.Retained s} :=
  fun _ ⟨_, _, he⟩ ↦ he.2.2

/-- The ends of the edges of the trimmed graph that leave a set with a given byte are retained. -/
theorem stepAll_subset (S : Set ι) (b : α) : J.stepAll S b ⊆ {s | J.Retained s} :=
  fun _ ⟨_, _, _, he⟩ ↦ he.2.2

/-- The fold of the step before the mark holds the ends of the paths of the trimmed graph from the
set. -/
theorem mem_foldl_stepAll {S : Set ι} {w : List α} {t : ι} :
    t ∈ w.foldl J.stepAll S ↔ ∃ s ∈ S, ∃ ms, J.trim.Path s w ms t := by
  induction w generalizing S with
  | nil =>
    simp only [List.foldl_nil, path_nil_iff]
    exact ⟨fun h ↦ ⟨t, h, [], rfl, rfl⟩, fun ⟨s, hs, _, _, h⟩ ↦ h ▸ hs⟩
  | cons b w ih =>
    rw [List.foldl_cons, ih]
    constructor
    · rintro ⟨r, ⟨s, hs, m, he⟩, ms, hp⟩
      exact ⟨s, hs, m :: ms, r, he, hp⟩
    · rintro ⟨s, hs, ms, hp⟩
      obtain ⟨m, ms', r, rfl, he, hr⟩ := path_cons_iff.1 hp
      exact ⟨r, ⟨s, hs, m, he⟩, ms', hr⟩

/-- The right set of the fold of the step after the mark holds the ends of the unmarked paths from
the right set. -/
theorem mem_foldl_stepSplit_fst {P : Set ι × Set ι} {w : List α} {t : ι} :
    t ∈ (w.foldl J.stepSplit P).1 ↔
      ∃ s ∈ P.1, ∃ ms, J.trim.Path s w ms t ∧ ∀ m ∈ ms, m = false := by
  induction w generalizing P with
  | nil =>
    simp only [List.foldl_nil, path_nil_iff]
    exact ⟨fun h ↦ ⟨t, h, [], ⟨rfl, rfl⟩, by simp⟩, fun ⟨s, hs, _, ⟨_, h⟩, _⟩ ↦ h ▸ hs⟩
  | cons b w ih =>
    rw [List.foldl_cons, ih]
    constructor
    · rintro ⟨r, ⟨s, hs, he⟩, ms, hp, hall⟩
      refine ⟨s, hs, false :: ms, ⟨r, he, hp⟩, fun m hm ↦ ?_⟩
      rcases List.mem_cons.1 hm with rfl | hm
      · rfl
      · exact hall m hm
    · rintro ⟨s, hs, ms, hp, hall⟩
      obtain ⟨m, ms', r, rfl, he, hr⟩ := path_cons_iff.1 hp
      obtain rfl : m = false := hall m List.mem_cons_self
      exact ⟨r, ⟨s, hs, he⟩, ms', hr, fun m hm ↦ hall m (List.mem_cons_of_mem _ hm)⟩

/-- The wrong set of the fold of the step after the mark holds the ends of the paths from the wrong
set and of the paths from the right set that carry a mark. -/
theorem mem_foldl_stepSplit_snd {P : Set ι × Set ι} {w : List α} {t : ι} :
    t ∈ (w.foldl J.stepSplit P).2 ↔ (∃ s ∈ P.2, ∃ ms, J.trim.Path s w ms t) ∨
      ∃ s ∈ P.1, ∃ ms, J.trim.Path s w ms t ∧ ∃ m ∈ ms, m = true := by
  induction w generalizing P with
  | nil =>
    simp only [List.foldl_nil, path_nil_iff]
    constructor
    · exact fun h ↦ Or.inl ⟨t, h, [], rfl, rfl⟩
    · rintro (⟨s, hs, _, _, h⟩ | ⟨s, hs, ms, ⟨rfl, _⟩, m, hm, _⟩)
      · exact h ▸ hs
      · simp at hm
  | cons b w ih =>
    rw [List.foldl_cons, ih]
    constructor
    · rintro (⟨r, (⟨s, hs, m, he⟩ | ⟨s, hs, he⟩), ms, hp⟩ | ⟨r, ⟨s, hs, he⟩, ms, hp, m, hm, hmt⟩)
      · exact Or.inl ⟨s, hs, m :: ms, r, he, hp⟩
      · exact Or.inr ⟨s, hs, true :: ms, ⟨r, he, hp⟩, true, List.mem_cons_self, rfl⟩
      · exact Or.inr ⟨s, hs, false :: ms, ⟨r, he, hp⟩, m, List.mem_cons_of_mem _ hm, hmt⟩
    · rintro (⟨s, hs, ms, hp⟩ | ⟨s, hs, ms, hp, m', hm', rfl⟩)
      · obtain ⟨m, ms', r, rfl, he, hr⟩ := path_cons_iff.1 hp
        exact Or.inl ⟨r, Or.inl ⟨s, hs, m, he⟩, ms', hr⟩
      · obtain ⟨m, ms', r, rfl, he, hr⟩ := path_cons_iff.1 hp
        cases m with
        | true => exact Or.inl ⟨r, Or.inr ⟨s, hs, he⟩, ms', hr⟩
        | false =>
          rcases List.mem_cons.1 hm' with h | h
          · exact absurd h (by simp)
          · exact Or.inr ⟨r, ⟨s, hs, he⟩, ms', hr, true, h, rfl⟩

/-- Before the mark the observer holds, for the graph, the ends of the paths that spell the prefix
read so far. -/
theorem foldl_stepAll_retained (w : List α) : w.foldl J.stepAll {s | J.Retained s} = J.ends w := by
  ext t
  rw [mem_foldl_stepAll]
  constructor
  · rintro ⟨s, hs, ms, hp⟩
    exact ⟨s, ms, hs, hp.retained_of_trim hs, hp.of_trim⟩
  · rintro ⟨s, ms, hs, ht, hp⟩
    exact ⟨s, hs, ms, hp.trim hs.1 ht.2⟩

/-- Initially the observer holds every retained state. -/
theorem ends_nil : J.ends [] = {s | J.Retained s} := by
  rw [← foldl_stepAll_retained]
  rfl

/-- A path of the trimmed graph from the end of an edge that reads the byte after `w₁` out of the
ends of `w₁` is the tail of a path between retained states. -/
theorem path_of_stepMark {w₁ w₂ : List α} {b : α} {m : Bool} {r t : ι} {ms₂ : List Bool}
    (hr : r ∈ J.stepMark (J.ends w₁) b m) (hp : J.trim.Path r w₂ ms₂ t) :
    ∃ s ms₁, J.Retained s ∧ J.Retained t ∧ ms₁.length = w₁.length ∧
      J.Path s (w₁ ++ b :: w₂) (ms₁ ++ m :: ms₂) t := by
  obtain ⟨r₀, ⟨s, ms₁, hs, -, hp₁⟩, he⟩ := hr
  exact ⟨s, ms₁, hs, hp.retained_of_trim he.2.2, hp₁.length_eq, hp₁.append ⟨r, he.2.1, hp.of_trim⟩⟩

/-- A path between retained states that spells `w₁ b w₂` passes, after the byte `b`, through the end
of an edge out of the ends of `w₁`. -/
theorem stepMark_of_path {w₁ w₂ : List α} {b : α} {s t : ι} {ms : List Bool} (hs : J.Retained s)
    (ht : J.Retained t) (hp : J.Path s (w₁ ++ b :: w₂) ms t) :
    ∃ ms₁ m ms₂, ms = ms₁ ++ m :: ms₂ ∧ ms₁.length = w₁.length ∧
      ∃ r ∈ J.stepMark (J.ends w₁) b m, J.trim.Path r w₂ ms₂ t := by
  obtain ⟨ms₁, m, ms₂, r, r', rfl, hlen, hp₁, he, hp₂⟩ := path_append_cons_iff.1 (hp.trim hs.1 ht.2)
  exact ⟨ms₁, m, ms₂, rfl, hlen, r',
    ⟨r, ⟨s, ms₁, hs, hp₁.retained_of_trim hs, hp₁.of_trim⟩, he⟩, hp₂⟩

/-- After the mark the observer holds, for the graph, the right set and the wrong set: the ends of
the paths that spell the prefix read so far and have the marked byte as origin, and the ends of
those that do not. -/
theorem foldl_stepSplit_markSplit (w₁ : List α) (b : α) (w₂ : List α) :
    w₂.foldl J.stepSplit (J.markSplit (J.ends w₁) b) =
      (J.rightEnds (w₁ ++ b :: w₂) w₁.length, J.wrongEnds (w₁ ++ b :: w₂) w₁.length) := by
  refine Prod.ext (Set.ext fun t ↦ ?_) (Set.ext fun t ↦ ?_)
  · rw [mem_foldl_stepSplit_fst]
    constructor
    · rintro ⟨r, hr, ms₂, hp, hall⟩
      obtain ⟨s, ms₁, hs, ht, hlen, hpath⟩ := path_of_stepMark hr hp
      exact ⟨s, _, hs, ht, hpath, hlen ▸ hasOrigin_append_cons.2 ⟨rfl, hall⟩⟩
    · rintro ⟨s, ms, hs, ht, hp, ho⟩
      obtain ⟨ms₁, m, ms₂, rfl, hlen, r, hr, hp₂⟩ := stepMark_of_path hs ht hp
      rw [← hlen] at ho
      obtain ⟨rfl, hall⟩ := hasOrigin_append_cons.1 ho
      exact ⟨r, hr, ms₂, hp₂, hall⟩
  · rw [mem_foldl_stepSplit_snd]
    constructor
    · rintro (⟨r, hr, ms₂, hp⟩ | ⟨r, hr, ms₂, hp, m, hm, rfl⟩)
      · obtain ⟨s, ms₁, hs, ht, hlen, hpath⟩ := path_of_stepMark hr hp
        refine ⟨s, _, hs, ht, hpath, fun ho ↦ ?_⟩
        rw [← hlen] at ho
        exact absurd (hasOrigin_append_cons.1 ho).1 (by simp)
      · obtain ⟨s, ms₁, hs, ht, hlen, hpath⟩ := path_of_stepMark hr hp
        refine ⟨s, _, hs, ht, hpath, fun ho ↦ ?_⟩
        rw [← hlen] at ho
        exact absurd ((hasOrigin_append_cons.1 ho).2 true hm) (by simp)
    · rintro ⟨s, ms, hs, ht, hp, hno⟩
      obtain ⟨ms₁, m, ms₂, rfl, hlen, r, hr, hp₂⟩ := stepMark_of_path hs ht hp
      rw [← hlen, hasOrigin_append_cons] at hno
      cases m with
      | false => exact Or.inl ⟨r, hr, ms₂, hp₂⟩
      | true =>
        refine Or.inr ⟨r, hr, ms₂, hp₂, ?_⟩
        by_contra hcon
        refine hno ⟨rfl, fun m' hm' ↦ ?_⟩
        cases m' with
        | false => rfl
        | true => exact absurd ⟨true, hm', rfl⟩ hcon

/-- Some path between retained states spells the window with origin `o` exactly when the right set
is not empty. -/
theorem rightEnds_nonempty_iff {W : List α} {o : ℕ} :
    (J.rightEnds W o).Nonempty ↔ ∃ ms, J.Spelled W ms ∧ HasOrigin ms o :=
  ⟨fun ⟨t, s, ms, hs, ht, hp, ho⟩ ↦ ⟨ms, ⟨s, t, hs, ht, hp⟩, ho⟩,
    fun ⟨ms, ⟨s, t, hs, ht, hp⟩, ho⟩ ↦ ⟨t, s, ms, hs, ht, hp, ho⟩⟩

/-- Some path between retained states spells the window without origin `o` exactly when the wrong
set is not empty. -/
theorem wrongEnds_nonempty_iff {W : List α} {o : ℕ} :
    (J.wrongEnds W o).Nonempty ↔ ∃ ms, J.Spelled W ms ∧ ¬ HasOrigin ms o :=
  ⟨fun ⟨t, s, ms, hs, ht, hp, ho⟩ ↦ ⟨ms, ⟨s, t, hs, ht, hp⟩, ho⟩,
    fun ⟨ms, ⟨s, t, hs, ht, hp⟩, ho⟩ ↦ ⟨t, s, ms, hs, ht, hp, ho⟩⟩

/-- For an offset of the window, the wrong set is not empty exactly on `Bad_J`. -/
theorem wrongEnds_nonempty_iff_bad {W : List α} {o : ℕ} (ho : o < W.length) :
    (J.wrongEnds W o).Nonempty ↔ J.Bad W o := by
  rw [wrongEnds_nonempty_iff, Bad, and_iff_right ho]

/-- The right set is not empty and the wrong set is empty exactly on `Occ_J` outside `Bad_J`. -/
theorem rightEnds_wrongEnds_iff {W : List α} {o : ℕ} :
    (J.rightEnds W o).Nonempty ∧ J.wrongEnds W o = ∅ ↔ J.Occ W o ∧ ¬ J.Bad W o := by
  rw [occ_and_not_bad_iff, rightEnds_nonempty_iff,
    ← Set.not_nonempty_iff_eq_empty, wrongEnds_nonempty_iff]
  constructor
  · rintro ⟨⟨ms, hms, ho⟩, hall⟩
    refine ⟨⟨ms, hms⟩, fun ms' hms' ↦ ?_⟩
    by_contra hno
    exact hall ⟨ms', hms', hno⟩
  · rintro ⟨⟨ms, hms⟩, hall⟩
    exact ⟨⟨ms, hms, hall ms hms⟩, fun ⟨ms', hms', hno⟩ ↦ hno (hall ms' hms')⟩

end One

/-! ### The observer -/

section Observer

variable {α : Type u} {ι : Type w} {κ : Type x}

/-- The states of the observer of two graphs: before the mark one set of states per graph, after it
a right set and a wrong set per graph. -/
abbrev ObsState (ι : Type w) (κ : Type x) : Type (max w x) :=
  (Set ι × Set κ) ⊕ ((Set ι × Set ι) × (Set κ × Set κ))

variable (G : MarkedGraph α Bool ι) (H : MarkedGraph α Bool κ)

/-- The step before the mark, on one set per graph. -/
def obsBefore (S : Set ι × Set κ) (b : α) : Set ι × Set κ := (G.stepAll S.1 b, H.stepAll S.2 b)

/-- The step at the marked byte: each set is split into its right and its wrong set. -/
def obsMark (S : Set ι × Set κ) (b : α) : (Set ι × Set ι) × (Set κ × Set κ) :=
  (G.markSplit S.1 b, H.markSplit S.2 b)

/-- The step after the mark, on a right and a wrong set per graph. -/
def obsAfter (P : (Set ι × Set ι) × (Set κ × Set κ)) (b : α) : (Set ι × Set ι) × (Set κ × Set κ) :=
  (G.stepSplit P.1 b, H.stepSplit P.2 b)

/-- The initial state of the observer: every retained state of each graph. -/
def obsInit : ObsState ι κ := .inl ({s | G.Retained s}, {s | H.Retained s})

/-- The transition of the observer on a byte, which is the marked byte or not as the Boolean says. A
window has one marked byte, so after the mark the Boolean is not read. -/
def obsStep : ObsState ι κ → α → Bool → ObsState ι κ
  | .inl S, b, false => .inl (obsBefore G H S b)
  | .inl S, b, true => .inr (obsMark G H S b)
  | .inr P, b, _ => .inr (obsAfter G H P b)

/-- The run of the observer from a state on a word with its byte `o` marked, and with no byte marked
when `o` is not an offset of the word. -/
def obsRun : ObsState ι κ → List α → ℕ → ObsState ι κ
  | st, [], _ => st
  | st, b :: w, 0 => w.foldl (fun st b ↦ obsStep G H st b false) (obsStep G H st b true)
  | st, b :: w, o + 1 => obsRun (obsStep G H st b false) w o

/-- The state of the observer after it has read the window `W` with its byte `o` marked. -/
def observe (W : List α) (o : ℕ) : ObsState ι κ := obsRun G H (obsInit G H) W o

/-- The acceptance condition of the observer: after the mark, with the right set of the first graph
not empty, its wrong set empty and the wrong set of the second graph not empty. -/
def ObsAccepts (st : ObsState ι κ) : Prop :=
  ∃ P : (Set ι × Set ι) × (Set κ × Set κ), st = .inr P ∧ P.1.1.Nonempty ∧ P.1.2 = ∅ ∧ P.2.2.Nonempty

/-- The states of the observer: one subset of the retained states of each graph, or two of each. -/
def obsStates : Set (ObsState ι κ) :=
  Sum.inl '' (𝒫 {s | G.Retained s} ×ˢ 𝒫 {s | H.Retained s}) ∪
    Sum.inr ''
      ((𝒫 {s | G.Retained s} ×ˢ 𝒫 {s | G.Retained s}) ×ˢ
      (𝒫 {s | H.Retained s} ×ˢ 𝒫 {s | H.Retained s}))

variable {G H}

/-- Before the mark, the observer's unmarked steps over `w` act on the one set per graph as the fold
of the step before the mark. -/
theorem foldl_obsStep_inl (S : Set ι × Set κ) (w : List α) :
    w.foldl (fun st b ↦ obsStep G H st b false) (.inl S) = .inl (w.foldl (obsBefore G H) S) := by
  induction w generalizing S with
  | nil => rfl
  | cons b w ih => exact ih _

/-- After the mark, the observer's unmarked steps over `w` act on the right and wrong sets as the
fold of the step after the mark. -/
theorem foldl_obsStep_inr (P : (Set ι × Set ι) × (Set κ × Set κ)) (w : List α) :
    w.foldl (fun st b ↦ obsStep G H st b false) (.inr P) = .inr (w.foldl (obsAfter G H) P) := by
  induction w generalizing P with
  | nil => rfl
  | cons b w ih => exact ih _

/-- The fold of the step before the mark over `w` is the fold of `stepAll` over `w` in each
graph. -/
theorem foldl_obsBefore (S : Set ι × Set κ) (w : List α) :
    w.foldl (obsBefore G H) S = (w.foldl G.stepAll S.1, w.foldl H.stepAll S.2) := by
  induction w generalizing S with
  | nil => rfl
  | cons b w ih => exact ih _

/-- The fold of the step after the mark over `w` is the fold of `stepSplit` over `w` in each
graph. -/
theorem foldl_obsAfter (P : (Set ι × Set ι) × (Set κ × Set κ)) (w : List α) :
    w.foldl (obsAfter G H) P = (w.foldl G.stepSplit P.1, w.foldl H.stepSplit P.2) := by
  induction w generalizing P with
  | nil => rfl
  | cons b w ih => exact ih _

/-- With no byte marked the run is the fold of the unmarked step. -/
theorem obsRun_of_le (st : ObsState ι κ) {w : List α} {o : ℕ} (h : w.length ≤ o) :
    obsRun G H st w o = w.foldl (fun st b ↦ obsStep G H st b false) st := by
  induction w generalizing st o with
  | nil => rfl
  | cons b w ih =>
    cases o with
    | zero => simp at h
    | succ o => exact ih _ (by simpa using h)

/-- The run on `w₁ b w₂` with the byte `b` marked: the unmarked step over `w₁`, the marked step on
`b`, and the unmarked step over `w₂`. -/
theorem obsRun_append_cons (st : ObsState ι κ) (w₁ : List α) (b : α) (w₂ : List α) :
    obsRun G H st (w₁ ++ b :: w₂) w₁.length =
      w₂.foldl (fun st b ↦ obsStep G H st b false)
        (obsStep G H (w₁.foldl (fun st b ↦ obsStep G H st b false) st) b true) := by
  induction w₁ generalizing st with
  | nil => rfl
  | cons c w₁ ih => exact ih _

/-- The run of the observer on a window with a marked byte, as the three folds of its steps. -/
theorem observe_append_cons (w₁ : List α) (b : α) (w₂ : List α) :
    observe G H (w₁ ++ b :: w₂) w₁.length =
      .inr (w₂.foldl (obsAfter G H)
        (obsMark G H (w₁.foldl (obsBefore G H) ({s | G.Retained s}, {s | H.Retained s})) b)) := by
  rw [observe, obsRun_append_cons, obsInit, foldl_obsStep_inl]
  exact foldl_obsStep_inr _ _

/-- The invariant before the mark: the observer holds, for each graph, the ends of the paths between
retained states that spell the word read so far. -/
theorem observe_of_le {W : List α} {o : ℕ} (h : W.length ≤ o) :
    observe G H W o = .inl (G.ends W, H.ends W) := by
  rw [observe, obsRun_of_le _ h, obsInit, foldl_obsStep_inl,
    foldl_obsBefore, foldl_stepAll_retained,
    foldl_stepAll_retained]

/-- The invariant after the mark: the observer holds, for each graph, the right set, the ends of the
paths between retained states that spell the word read so far and have origin `o`, and the wrong
set, the ends of those that do not. -/
theorem observe_of_lt {W : List α} {o : ℕ} (h : o < W.length) :
    observe G H W o =
      .inr ((G.rightEnds W o, G.wrongEnds W o), (H.rightEnds W o, H.wrongEnds W o)) := by
  obtain ⟨w₁, b, w₂, rfl, rfl⟩ := exists_split_of_lt h
  rw [observe_append_cons, foldl_obsBefore, foldl_obsAfter,
    foldl_stepAll_retained, foldl_stepAll_retained]
  exact congrArg Sum.inr
    (Prod.ext (foldl_stepSplit_markSplit _ _ _) (foldl_stepSplit_markSplit _ _ _))

/-- The acceptance condition at the end of the window, restated: the observer accepts `(W, o)`
exactly when the candidate is in `Occ` of the first graph, outside its `Bad` and in `Bad` of the
second graph. -/
theorem obsAccepts_observe_iff {W : List α} {o : ℕ} :
    ObsAccepts (observe G H W o) ↔ G.Occ W o ∧ H.Bad W o ∧ ¬ G.Bad W o := by
  rcases Nat.lt_or_ge o W.length with h | h
  · rw [observe_of_lt h]
    constructor
    · rintro ⟨P, hP, h₁, h₂, h₃⟩
      obtain rfl := Sum.inr.inj hP
      obtain ⟨hocc, hnb⟩ := rightEnds_wrongEnds_iff.1 ⟨h₁, h₂⟩
      exact ⟨hocc, (wrongEnds_nonempty_iff_bad h).1 h₃, hnb⟩
    · rintro ⟨hocc, hbad, hnb⟩
      obtain ⟨h₁, h₂⟩ := rightEnds_wrongEnds_iff.2 ⟨hocc, hnb⟩
      exact ⟨_, rfl, h₁, h₂, (wrongEnds_nonempty_iff_bad h).2 hbad⟩
  · rw [observe_of_le h]
    constructor
    · rintro ⟨P, hP, -⟩
      exact absurd hP (by simp)
    · rintro ⟨⟨ho, -⟩, -⟩
      omega

/-! ### The states of the observer -/

/-- The step before the mark gives a subset of the retained states of each graph. -/
theorem obsBefore_mem (S : Set ι × Set κ) (b : α) :
    obsBefore G H S b ∈ 𝒫 {s | G.Retained s} ×ˢ 𝒫 {s | H.Retained s} :=
  ⟨stepAll_subset _ _, stepAll_subset _ _⟩

/-- The step at the marked byte gives a pair of subsets of the retained states of each graph. -/
theorem obsMark_mem (S : Set ι × Set κ) (b : α) :
    obsMark G H S b ∈
      (𝒫 {s | G.Retained s} ×ˢ 𝒫 {s | G.Retained s}) ×ˢ
        (𝒫 {s | H.Retained s} ×ˢ 𝒫 {s | H.Retained s}) :=
  ⟨⟨stepMark_subset _ _ _, stepMark_subset _ _ _⟩, ⟨stepMark_subset _ _ _, stepMark_subset _ _ _⟩⟩

/-- The step after the mark gives a pair of subsets of the retained states of each graph. -/
theorem obsAfter_mem (P : (Set ι × Set ι) × (Set κ × Set κ)) (b : α) :
    obsAfter G H P b ∈
      (𝒫 {s | G.Retained s} ×ˢ 𝒫 {s | G.Retained s}) ×ˢ
        (𝒫 {s | H.Retained s} ×ˢ 𝒫 {s | H.Retained s}) :=
  ⟨⟨stepMark_subset _ _ _, Set.union_subset (stepAll_subset _ _) (stepMark_subset _ _ _)⟩,
    ⟨stepMark_subset _ _ _, Set.union_subset (stepAll_subset _ _) (stepMark_subset _ _ _)⟩⟩

/-- The initial state of the observer is one of its states. -/
theorem obsInit_mem : obsInit G H ∈ obsStates G H :=
  Or.inl ⟨_, ⟨Set.Subset.rfl, Set.Subset.rfl⟩, rfl⟩

/-- Every transition of the observer enters one of its states. -/
theorem obsStep_mem (st : ObsState ι κ) (b : α) (m : Bool) :
    obsStep G H st b m ∈ obsStates G H := by
  rcases st with S | P
  · cases m with
    | false => exact Or.inl ⟨_, obsBefore_mem S b, rfl⟩
    | true => exact Or.inr ⟨_, obsMark_mem S b, rfl⟩
  · exact Or.inr ⟨_, obsAfter_mem P b, rfl⟩

/-- A run of the observer from one of its states ends in one of its states. -/
theorem obsRun_mem {st : ObsState ι κ} (hst : st ∈ obsStates G H) (w : List α) (o : ℕ) :
    obsRun G H st w o ∈ obsStates G H := by
  have hfold : ∀ (w : List α) (st : ObsState ι κ), st ∈ obsStates G H →
      w.foldl (fun st b ↦ obsStep G H st b false) st ∈ obsStates G H := by
    intro w
    induction w with
    | nil => exact fun st hst ↦ hst
    | cons b w ih => exact fun st _ ↦ ih _ (obsStep_mem st b false)
  induction w generalizing st o with
  | nil => exact hst
  | cons b w ih =>
    cases o with
    | zero => exact hfold w _ (obsStep_mem st b true)
    | succ o => exact ih (obsStep_mem st b false) o

/-- Every state the observer reaches on a window with a marked byte is one of its states. -/
theorem observe_mem (W : List α) (o : ℕ) : observe G H W o ∈ obsStates G H :=
  obsRun_mem obsInit_mem W o

/-- When the two graphs have finitely many retained states, `N` and `f`, there are `2 ^ (N + f)`
choices of one subset of the retained states of each graph. -/
theorem ncard_before (hG : {s | G.Retained s}.Finite) (hH : {s | H.Retained s}.Finite) :
    (𝒫 {s | G.Retained s} ×ˢ 𝒫 {s | H.Retained s}).ncard =
      2 ^ ({s | G.Retained s}.ncard + {s | H.Retained s}.ncard) := by
  rw [Set.ncard_prod, Set.ncard_powerset _ hG, Set.ncard_powerset _ hH, pow_add]

/-- When the two graphs have finitely many retained states, `N` and `f`, there are `4 ^ (N + f)`
choices of two subsets of the retained states of each graph. -/
theorem ncard_after (hG : {s | G.Retained s}.Finite) (hH : {s | H.Retained s}.Finite) :
    ((𝒫 {s | G.Retained s} ×ˢ 𝒫 {s | G.Retained s}) ×ˢ
      (𝒫 {s | H.Retained s} ×ˢ 𝒫 {s | H.Retained s})).ncard =
      4 ^ ({s | G.Retained s}.ncard + {s | H.Retained s}.ncard) := by
  rw [Set.ncard_prod, Set.ncard_prod, Set.ncard_prod,
    Set.ncard_powerset _ hG, Set.ncard_powerset _ hH,
    show (4 : ℕ) = 2 * 2 from rfl, Nat.mul_pow, pow_add]
  exact Nat.mul_mul_mul_comm _ _ _ _

/-- The observer has exactly `2 ^ (N + f) + 4 ^ (N + f)` states, for `N` and `f` retained states of
the two graphs: one subset of each before the mark, two of each after it. -/
theorem ncard_obsStates (hG : {s | G.Retained s}.Finite) (hH : {s | H.Retained s}.Finite) :
    (obsStates G H).ncard = 2 ^ ({s | G.Retained s}.ncard + {s | H.Retained s}.ncard) +
      4 ^ ({s | G.Retained s}.ncard + {s | H.Retained s}.ncard) := by
  have hb := hG.powerset.prod hH.powerset
  have ha := (hG.powerset.prod hG.powerset).prod (hH.powerset.prod hH.powerset)
  rw [obsStates, Set.ncard_union_eq ?_ (hb.image _) (ha.image _),
    Set.ncard_image_of_injective _ Sum.inl_injective,
      Set.ncard_image_of_injective _ Sum.inr_injective,
    ncard_before hG hH, ncard_after hG hH]
  rw [Set.disjoint_left]
  rintro _ ⟨S, -, rfl⟩ ⟨P, -, h⟩
  exact absurd h (by simp)

/-- The observer has finitely many states when both graphs have finitely many retained states. -/
theorem obsStates_finite (hG : {s | G.Retained s}.Finite) (hH : {s | H.Retained s}.Finite) :
    (obsStates G H).Finite :=
  ((hG.powerset.prod hH.powerset).image _).union
    (((hG.powerset.prod hG.powerset).prod (hH.powerset.prod hH.powerset)).image _)

/-- The states the observer can be in number at most `2 ^ (N + f) + 4 ^ (N + f)`. -/
theorem ncard_observe_le (hG : {s | G.Retained s}.Finite) (hH : {s | H.Retained s}.Finite) :
    {st | ∃ W o, observe G H W o = st}.ncard ≤
      2 ^ ({s | G.Retained s}.ncard + {s | H.Retained s}.ncard) +
      4 ^ ({s | G.Retained s}.ncard + {s | H.Retained s}.ncard) := by
  rw [← ncard_obsStates hG hH]
  refine Set.ncard_le_ncard ?_ (obsStates_finite hG hH)
  rintro st ⟨W, o, rfl⟩
  exact observe_mem W o

/-- A shortest window with a given final state repeats no state of the observer before the mark and
none after it: every window with a marked byte has a window with a marked byte and the same final
state of the observer that is shorter than the number of the observer's states. A repeated state
before the mark is cut with the origin moved back, one after the mark is cut with the origin kept,
and the marked byte is never cut. -/
theorem exists_short_observe (hG : {s | G.Retained s}.Finite) (hH : {s | H.Retained s}.Finite)
    {W : List α} {o : ℕ} (ho : o < W.length) :
    ∃ W' o', o' < W'.length ∧ observe G H W' o' = observe G H W o ∧
      W'.length < 2 ^ ({s | G.Retained s}.ncard + {s | H.Retained s}.ncard) +
        4 ^ ({s | G.Retained s}.ncard + {s | H.Retained s}.ncard) := by
  obtain ⟨w₁, b, w₂, rfl, rfl⟩ := exists_split_of_lt ho
  obtain ⟨w₁', h₁, hlen₁⟩ := exists_short_foldl (f := obsBefore G H) (hG.powerset.prod hH.powerset)
    (fun S _ b ↦ obsBefore_mem S b) (s := ({s | G.Retained s}, {s | H.Retained s}))
      ⟨Set.Subset.rfl, Set.Subset.rfl⟩ w₁
  obtain ⟨w₂', h₂, hlen₂⟩ := exists_short_foldl (f := obsAfter G H)
    ((hG.powerset.prod hG.powerset).prod (hH.powerset.prod hH.powerset))
      (fun P _ b ↦ obsAfter_mem P b)
    (obsMark_mem (w₁.foldl (obsBefore G H) ({s | G.Retained s}, {s | H.Retained s})) b) w₂
  rw [ncard_before hG hH] at hlen₁
  rw [ncard_after hG hH] at hlen₂
  refine ⟨w₁' ++ b :: w₂', w₁'.length, by simp, ?_, ?_⟩
  · rw [observe_append_cons, observe_append_cons, h₁, h₂]
  · rw [List.length_append, List.length_cons]
    omega

end Observer

end MarkedGraph

namespace Automaton

open MarkedGraph

variable {α : Type u} {σ : Type v} {τ : Type w} (A : Automaton α σ τ)

/-! ### Theorem 11 -/

variable {A} in
/-- **Theorem 11** (Global completeness), the characterization: the model misses `(W, o)`, a
witnessed certificate it refuses, exactly when `(W, o)` is in `Occ_Z`, in `Bad_Φ` and outside
`Bad_Z`. -/
theorem missed_iff_occ_bad {W : List α} {o : ℕ} :
    A.Missed W o ↔ A.armed.Occ W o ∧ A.phi.Bad W o ∧ ¬ A.armed.Bad W o := by
  constructor
  · intro hm
    obtain ⟨hocc, hnb⟩ := armed_occ_and_not_bad_iff.2 hm.1
    exact ⟨hocc, phi_bad_iff_inF.2 ⟨hm.1.1.1, (missed_iff.1 hm).2.2⟩, hnb⟩
  · rintro ⟨hocc, hbad, hnb⟩
    have hw := armed_occ_and_not_bad_iff.1 ⟨hocc, hnb⟩
    exact missed_iff.2 ⟨hw.2, hw.1, (phi_bad_iff_inF.1 hbad).2⟩

variable {A} in
/-- The acceptance condition of the observer of `Z` and `Φ`: at the end of the window, `(W, o)` is
missed exactly when the right set of `Z` is not empty, the wrong set of `Z` is empty and the wrong
set of `Φ` is not empty. -/
theorem observer_accepts_iff {W : List α} {o : ℕ} :
    ObsAccepts (observe A.armed A.phi W o) ↔ A.Missed W o := by
  rw [obsAccepts_observe_iff, missed_iff_occ_bad]

variable {A} in
/-- The acceptance condition with the three sets written out. -/
theorem missed_iff_ends {W : List α} {o : ℕ} :
    A.Missed W o ↔ o < W.length ∧ (A.armed.rightEnds W o).Nonempty ∧ A.armed.wrongEnds W o = ∅ ∧
      (A.phi.wrongEnds W o).Nonempty := by
  rw [missed_iff_occ_bad,
    ← and_assoc (a := (A.armed.rightEnds W o).Nonempty), rightEnds_wrongEnds_iff]
  constructor
  · rintro ⟨hocc, hbad, hnb⟩
    exact ⟨hocc.1, ⟨hocc, hnb⟩, (wrongEnds_nonempty_iff_bad hocc.1).2 hbad⟩
  · rintro ⟨ho, ⟨hocc, hnb⟩, hbad⟩
    exact ⟨hocc, (wrongEnds_nonempty_iff_bad ho).1 hbad, hnb⟩

/-- The number of states of the observer of `Z` and `Φ`: `2 ^ (N + f) + 4 ^ (N + f)`, for `N`
retained states of `Z` and `f` retained states of `Φ`. -/
noncomputable def observerBound : ℕ :=
  2 ^ ({s | A.armed.Retained s}.ncard + {s | A.phi.Retained s}.ncard) +
    4 ^ ({s | A.armed.Retained s}.ncard + {s | A.phi.Retained s}.ncard)

/-- The bound with `N ≤ (n + 1) 2 ^ n` and `f ≤ n + 1` put in, for `n` live states. -/
noncomputable def liveBound : ℕ :=
  2 ^ (({q | A.Live q}.ncard + 1) * 2 ^ {q | A.Live q}.ncard + ({q | A.Live q}.ncard + 1)) +
    4 ^ (({q | A.Live q}.ncard + 1) * 2 ^ {q | A.Live q}.ncard + ({q | A.Live q}.ncard + 1))

variable {A}

/-- The observer bound is at most the bound in the number of live states. -/
theorem observerBound_le [Finite σ] : A.observerBound ≤ A.liveBound := by
  have h : {s | A.armed.Retained s}.ncard + {s | A.phi.Retained s}.ncard ≤
      ({q | A.Live q}.ncard + 1) * 2 ^ {q | A.Live q}.ncard + ({q | A.Live q}.ncard + 1) :=
    Nat.add_le_add ncard_armed_retained_le ncard_phi_retained_le
  exact Nat.add_le_add (Nat.pow_le_pow_right (by decide) h) (Nat.pow_le_pow_right (by decide) h)

/-- The observer of `Z` and `Φ` has `2 ^ (N + f) + 4 ^ (N + f)` states, and it is in one of them
after every window with every marked byte. -/
theorem ncard_observer_states [Finite σ] :
    (obsStates A.armed A.phi).ncard = A.observerBound ∧
      ∀ W o, observe A.armed A.phi W o ∈ obsStates A.armed A.phi :=
  ⟨ncard_obsStates (Set.toFinite _) (Set.toFinite _), observe_mem⟩

/-- The states the observer of `Z` and `Φ` can be in number at most `2 ^ (N + f) + 4 ^ (N + f)`. -/
theorem ncard_observer_le [Finite σ] :
    {st | ∃ W o, observe A.armed A.phi W o = st}.ncard ≤ A.observerBound :=
  ncard_observe_le (Set.toFinite _) (Set.toFinite _)

/-- A missed window has a missed window of fewer bytes than the observer has states. -/
theorem Missed.exists_short [Finite σ] {W : List α} {o : ℕ} (h : A.Missed W o) :
    ∃ W' o', A.Missed W' o' ∧ W'.length < A.observerBound := by
  obtain ⟨W', o', -, heq, hlen⟩ := exists_short_observe (G := A.armed) (H := A.phi) (Set.toFinite _)
    (Set.toFinite _) h.1.1.1
  exact ⟨W', o', observer_accepts_iff.1 (heq ▸ observer_accepts_iff.2 h), hlen⟩

/-- **Theorem 11**, the decision: the model is globally complete exactly when it misses no window of
fewer bytes than the observer has states. -/
theorem globallyComplete_iff_short [Finite σ] :
    A.GloballyComplete ↔ ∀ W o, W.length < A.observerBound → ¬ A.Missed W o := by
  rw [globallyComplete_iff]
  constructor
  · exact fun h W o _ ↦ h W o
  · intro h W o hm
    obtain ⟨W', o', hm', hlen⟩ := hm.exists_short
    exact h W' o' hlen hm'

/-- The states the observer of `Z` and `Φ` can be in number at most the bound in the number of live
states. -/
theorem ncard_observer_le_liveBound [Finite σ] :
    {st | ∃ W o, observe A.armed A.phi W o = st}.ncard ≤ A.liveBound :=
  ncard_observer_le.trans observerBound_le

/-- The decision with the bound in the number of live states. -/
theorem globallyComplete_iff_short_liveBound [Finite σ] :
    A.GloballyComplete ↔ ∀ W o, W.length < A.liveBound → ¬ A.Missed W o := by
  rw [globallyComplete_iff]
  constructor
  · exact fun h W o _ ↦ h W o
  · intro h W o hm
    obtain ⟨W', o', hm', hlen⟩ := hm.exists_short
    exact h W' o' (lt_of_lt_of_le hlen observerBound_le) hm'

/-- The data that come with a missed window: its origin is an offset of it, some completely
tokenizable input contains it, with the token that covers the last byte of the occurrence beginning
at the origin, and some factorization of a word of `X*` that contains it covers the last byte of the
occurrence by a factor that begins elsewhere. -/
theorem Missed.data {W : List α} {o : ℕ} (h : A.Missed W o) :
    o < W.length ∧
      (∃ u v : List α, A.Complete (u ++ W ++ v) ∧
        A.Covers (u ++ W ++ v) (u.length + o) (u.length + W.length - 1)) ∧
      ∃ (u v : List α) (fs : List (List α)) (s : ℕ), A.Factors fs ∧ fs.flatten = u ++ W ++ v ∧
        FactorAt fs s (u.length + W.length - 1) ∧ s ≠ u.length + o := by
  obtain ⟨⟨ho, hall⟩, u, v, hc⟩ := h.1
  refine ⟨ho, ⟨u, v, hc, hall u v hc⟩, ?_⟩
  obtain ⟨-, u', v', fs, hfs, hflat, hno⟩ := phi_bad_iff.1 (missed_iff_occ_bad.1 h).2.1
  have hp : u'.length + W.length - 1 < fs.flatten.length := by
    rw [hflat]
    simp only [List.length_append]
    omega
  obtain ⟨s, hs⟩ := exists_factorAt hp
  exact ⟨u', v', fs, s, hfs, hflat, hs, fun heq ↦ hno (heq ▸ hs)⟩

/-- **Theorem 11**, the shortest missed window: when the model is not globally complete, some missed
window is a shortest one, it has at least two bytes and fewer than the observer has states, and it
comes with its origin, a completely tokenizable input that contains it and a factorization of a word
of `X*` that covers the last byte of the occurrence from another origin. -/
theorem exists_shortest_missed [Finite σ] (h : ¬ A.GloballyComplete) :
    ∃ W o, A.Missed W o ∧
      IsLeast {n | ∃ W' o', A.Missed W' o' ∧ W'.length = n} W.length ∧ 2 ≤ W.length ∧
      W.length < A.observerBound ∧ o < W.length ∧
      (∃ u v : List α, A.Complete (u ++ W ++ v) ∧
        A.Covers (u ++ W ++ v) (u.length + o) (u.length + W.length - 1)) ∧
      ∃ (u v : List α) (fs : List (List α)) (s : ℕ), A.Factors fs ∧ fs.flatten = u ++ W ++ v ∧
        FactorAt fs s (u.length + W.length - 1) ∧ s ≠ u.length + o := by
  have hne : {n | ∃ W' o', A.Missed W' o' ∧ W'.length = n}.Nonempty := by
    rw [globallyComplete_iff] at h
    by_contra hcon
    exact h fun W o hm ↦ hcon ⟨_, W, o, hm, rfl⟩
  obtain ⟨n, ⟨W, o, hm, rfl⟩, hmin⟩ := Nat.lt_wfRel.wf.has_min _ hne
  have hleast : IsLeast {n | ∃ W' o', A.Missed W' o' ∧ W'.length = n} W.length :=
    ⟨⟨W, o, hm, rfl⟩, fun n hn ↦ Nat.le_of_not_lt (hmin n hn)⟩
  obtain ⟨W', o', hm', hlen⟩ := hm.exists_short
  exact ⟨W, o, hm, hleast, hm.two_le, lt_of_le_of_lt (hleast.2 ⟨W', o', hm', rfl⟩) hlen, hm.data⟩

end Automaton

end SplitPoints

namespace SplitWindows

namespace Examples

open SplitPoints SplitPoints.Automaton SplitPoints.MarkedGraph

open SplitWindows.Examples.Sym

/-! ### The examples after Theorem 11 -/

/-- Over `{a, ab, b}` the graph `Φ` accepts `ab` as the factorization `a`, `b` and as the
factorization `ab`, with the factor starts marked, and with no other marks. -/
theorem strictOne_phi_accepts :
    strictOne.phi.Accepts [a, b] [true, true] ∧ strictOne.phi.Accepts [a, b] [true, false] ∧
      ∀ ms, strictOne.phi.Accepts [a, b] ms → ms = [true, true] ∨ ms = [true, false] := by
  refine ⟨phi_accepts_iff.2
    ⟨by simp, [[a], [b]], (by decide : ∀ f ∈ [[a], [b]], strictOne.Word f), rfl, rfl⟩,
    phi_accepts_iff.2
      ⟨by simp, [[a, b]], (by decide : ∀ f ∈ [[a, b]], strictOne.Word f), rfl, rfl⟩, fun ms h ↦ ?_⟩
  obtain ⟨i, f, hi, hf, hp⟩ := h
  obtain ⟨m, ms', r, rfl, he, hr⟩ := path_cons_iff.1 hp
  obtain ⟨m', ms'', r', rfl, -, hr'⟩ := path_cons_iff.1 hr
  obtain ⟨rfl, -⟩ := path_nil_iff.1 hr'
  obtain rfl : i = none := hi
  cases m with
  | false =>
    obtain ⟨p, q, hp', -⟩ := phi_edge_false_iff.1 he
    exact absurd hp' (by simp)
  | true => cases m' <;> simp

/-- Over `{a, ab, b}` the candidate `(ab, 0)` is in `Occ_Z`, in `Bad_Φ` and outside `Bad_Z`, the
observer accepts it, and `2` is the least length of a missed window. -/
theorem strictOne_observer :
    strictOne.armed.Occ [a, b] 0 ∧ strictOne.phi.Bad [a, b] 0 ∧ ¬ strictOne.armed.Bad [a, b] 0 ∧
      ObsAccepts (observe strictOne.armed strictOne.phi [a, b] 0) ∧
      IsLeast {n | ∃ W o, strictOne.Missed W o ∧ W.length = n} 2 := by
  obtain ⟨h₁, h₂, h₃⟩ := missed_iff_occ_bad.1 strictOne_missed.1
  exact ⟨h₁, h₂, h₃, observer_accepts_iff.2 strictOne_missed.1, ⟨_, _, strictOne_missed.1, rfl⟩,
    fun n ⟨W, o, hm, hn⟩ ↦ hn ▸ hm.two_le⟩

/-- Over `{a, ab, bb}` the candidate `(ab, 0)` is in `Occ_Z`, in `Bad_Φ` and outside `Bad_Z`, the
observer accepts it, and `2` is the least length of a missed window. -/
theorem suffixOne_observer :
    suffixOne.armed.Occ [a, b] 0 ∧ suffixOne.phi.Bad [a, b] 0 ∧ ¬ suffixOne.armed.Bad [a, b] 0 ∧
      ObsAccepts (observe suffixOne.armed suffixOne.phi [a, b] 0) ∧
      IsLeast {n | ∃ W o, suffixOne.Missed W o ∧ W.length = n} 2 := by
  obtain ⟨h₁, h₂, h₃⟩ := missed_iff_occ_bad.1 suffixOne_missed.1
  exact ⟨h₁, h₂, h₃, observer_accepts_iff.2 suffixOne_missed.1, ⟨_, _, suffixOne_missed.1, rfl⟩,
    fun n ⟨W, o, hm, hn⟩ ↦ hn ▸ hm.two_le⟩

/-- Over `{a}` no candidate is in the three sets and the observer accepts none, while `(a, 0)` is in
`Occ_Z` outside `Bad_Z`. -/
theorem single_observer :
    (∀ W o, ¬ (single.armed.Occ W o ∧ single.phi.Bad W o ∧ ¬ single.armed.Bad W o)) ∧
      (∀ W o, ¬ ObsAccepts (observe single.armed single.phi W o)) ∧
      single.armed.Occ [a] 0 ∧ ¬ single.armed.Bad [a] 0 := by
  have h := globallyComplete_iff.1 single_globallyComplete.1
  exact ⟨fun W o hc ↦ h W o (missed_iff_occ_bad.2 hc), fun W o hc ↦
    h W o (observer_accepts_iff.1 hc),
    armed_occ_and_not_bad_iff.2 single_globallyComplete.2⟩

/-- Over `{a, ab}` no candidate is in the three sets and the observer accepts none, while `(a, 0)`
is in `Occ_Z` outside `Bad_Z`. -/
theorem exactOne_observer :
    (∀ W o, ¬ (exactOne.armed.Occ W o ∧ exactOne.phi.Bad W o ∧ ¬ exactOne.armed.Bad W o)) ∧
      (∀ W o, ¬ ObsAccepts (observe exactOne.armed exactOne.phi W o)) ∧
      exactOne.armed.Occ [a] 0 ∧ ¬ exactOne.armed.Bad [a] 0 := by
  have h := globallyComplete_iff.1 exactOne_globallyComplete.1
  exact ⟨fun W o hc ↦ h W o (missed_iff_occ_bad.2 hc), fun W o hc ↦
    h W o (observer_accepts_iff.1 hc),
    armed_occ_and_not_bad_iff.2 exactOne_globallyComplete.2⟩

end Examples

end SplitWindows
