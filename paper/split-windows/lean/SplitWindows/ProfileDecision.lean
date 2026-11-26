module

public import Mathlib.Order.Interval.Set.Nat
public import SplitWindows.Armed
public import SplitWindows.Contexts
public import SplitWindows.Profile

/-!
# Deciding the boundary profile

Section 11, the decidability of the boundary profile, with the configuration graph of the membership
proof of Theorem 12 and the length bound that Corollary 7 quotes from it.

The two existential questions behind a verdict are path questions in a finite graph.
`A.config W g want` is the graph of the proof: a configuration is a state of the armed-run
automaton, a counter from `0` to `k = |W|` that follows one chosen occurrence of `W`, and a bit for
the gap `g` that is unset, set or clear. An accepting path spells a completely tokenizable input
that holds an occurrence of `W` at which gap `g` is a boundary, when the bit asked for is set, or is
crossed by a token, when it is clear (`config_accepts_iff`). The configurations that occur number at
most `3 (k + 1) (n + 1) 2 ^ n` for `n` live states, a shortest accepting path repeats none, and so a
boundary or a crossing at some occurrence is found in an input of fewer bytes than that. Every
verdict of the profile is therefore determined by the inputs below the bound, and a verdict that
fails has a shortest counterexample below it.
-/

@[expose] public section

namespace SplitPoints

universe u v w

/-- The bit a configuration keeps for the gap: unset until the edge at the gap is read, then set
when that edge is marked and clear when it is not. -/
inductive GapBit : Type
  /-- The edge at the gap is not read yet. -/
  | unset
  /-- The edge at the gap is marked: a token begins there. -/
  | set
  /-- The edge at the gap is not marked: a token crosses the gap. -/
  | clear
  deriving DecidableEq

namespace GapBit

/-- The bit kept for the gap ranges over a finite type of three values. -/
instance : Fintype GapBit := ⟨{unset, set, clear}, fun b ↦ by cases b <;> decide⟩

/-- The bit an edge with the mark `m` leaves: set when marked, clear when not. -/
def ofMark (m : Bool) : GapBit := if m then set else clear

/-- The bit read from a list of marks at an offset: unset beyond the list, and otherwise the bit of
the mark. -/
def read (ms : List Bool) (i : ℕ) : GapBit :=
  match ms[i]? with
  | none => unset
  | some m => ofMark m

/-- The bit an edge leaves is never unset. -/
@[simp] theorem ofMark_ne_unset (m : Bool) : ofMark m ≠ unset := by cases m <;> decide

/-- Two marks leave the same bit exactly when they are equal. -/
@[simp] theorem ofMark_inj {m m' : Bool} : ofMark m = ofMark m' ↔ m = m' := by
  cases m <;> cases m' <;> decide

/-- The bit read from the empty list of marks is unset at every offset. -/
@[simp] theorem read_nil (i : ℕ) : read [] i = unset := by simp [read]

/-- The bit read at offset `0` from `m :: ms` is the bit of the mark `m`. -/
@[simp] theorem read_cons_zero (m : Bool) (ms : List Bool) : read (m :: ms) 0 = ofMark m := by
  simp [read]

/-- The bit read at offset `i + 1` from `m :: ms` is the bit read at offset `i` from `ms`. -/
@[simp] theorem read_cons_succ (m : Bool) (ms : List Bool) (i : ℕ) :
    read (m :: ms) (i + 1) = read ms i := by
  simp [read]

/-- The bit read at an offset where the list has the mark `m` is the bit of `m`. -/
theorem read_of_getElem? {ms : List Bool} {i : ℕ} {m : Bool} (h : ms[i]? = some m) :
    read ms i = ofMark m := by
  simp [read, h]

/-- The bit read at an offset beyond the list is unset. -/
theorem read_of_le {ms : List Bool} {i : ℕ} (h : ms.length ≤ i) : read ms i = unset := by
  simp [read, List.getElem?_eq_none h]

/-- The bit read at offset `i` after the first `j` marks are dropped is the bit read at offset
`j + i`. -/
theorem read_drop (ms : List Bool) (j i : ℕ) : read (ms.drop j) i = read ms (j + i) := by
  simp [read, List.getElem?_drop]

/-- Reading one more mark in front: the bit at offset `g - c` of `m :: ms` is the mark `m` when
`c = g` and the bit at offset `g - (c + 1)` of `ms` when `c < g`. -/
theorem read_step (c g : ℕ) (m : Bool) (ms : List Bool) (β : GapBit) :
    (if c + 1 ≤ g then read ms (g - (c + 1)) else if c = g then ofMark m else β) =
      if c ≤ g then read (m :: ms) (g - c) else β := by
  rcases lt_trichotomy c g with h | rfl | h
  · obtain ⟨d, rfl⟩ : ∃ d, g = c + 1 + d := ⟨g - (c + 1), by omega⟩
    have e1 : c + 1 + d - (c + 1) = d := by omega
    have e2 : c + 1 + d - c = d + 1 := by omega
    have h2 : c ≤ c + 1 + d := by omega
    simp [e1, e2, h2]
  · simp
  · have h1 : ¬ c + 1 ≤ g := by omega
    have h2 : ¬ c ≤ g := by omega
    have h3 : c ≠ g := by omega
    simp [h1, h2, h3]

/-- There are three bits. -/
theorem card_eq : Nat.card GapBit = 3 := by
  rw [Nat.card_eq_fintype_card]
  rfl

/-- The bits are distinct, and the marks `true, false` read as set, clear and then unset. -/
example : unset ≠ set ∧ set ≠ clear ∧ read [true, false] 0 = set ∧ read [true, false] 1 = clear ∧
    read [true, false] 2 = unset := by decide

end GapBit

namespace MarkedGraph

variable {α : Type u}

/-- The counter and the bit of the membership proof of Theorem 12, for the window `W` of `k` bytes
and its gap `g`, as a graph that reads the bytes of the input with the marks of the run. The counter
value `0` says that no occurrence is chosen, and it may stay there; a value `c < k` moves to `c + 1`
on the byte `W[c]`, which chooses the occurrence when `c = 0`; the value `k` stays. The edge that
reads `W[g]` writes the bit. For `g = k` the bit is written by the first edge after the window. -/
def counter (W : List α) (g : ℕ) : MarkedGraph α Bool (ℕ × GapBit) where
  Edge s b m t :=
    (s.1 = 0 ∧ t = s) ∨
      (W[s.1]? = some b ∧ t = (s.1 + 1, if s.1 = g then GapBit.ofMark m else s.2)) ∨
      (s.1 = W.length ∧
        t = (W.length, if g = W.length ∧ s.2 = GapBit.unset then GapBit.ofMark m else s.2))
  Init s := s = (0, GapBit.unset)
  Final s := s.1 = W.length

variable {W : List α} {g : ℕ}

/-- While no occurrence is chosen the counter stays at `0` over any bytes. -/
theorem counter_path_idle (β : GapBit) {u : List α} {ms : List Bool} (h : ms.length = u.length) :
    (counter W g).Path (0, β) u ms (0, β) := by
  induction u generalizing ms with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.1 h
    rfl
  | cons b u ih =>
    cases ms with
    | nil => simp at h
    | cons m ms => exact ⟨(0, β), Or.inl ⟨rfl, rfl⟩, ih (by simpa using h)⟩

/-- Once the occurrence is read the counter keeps the value `k`, and for `g = k` the first edge
writes the bit. -/
theorem counter_path_after (hW : 0 < W.length) {β : GapBit} {x : List α} {ms : List Bool}
    {t : ℕ × GapBit} (h : (counter W g).Path (W.length, β) x ms t) :
    t = (W.length, if g = W.length ∧ β = GapBit.unset then GapBit.read ms 0 else β) := by
  induction x generalizing β ms with
  | nil =>
    obtain ⟨rfl, rfl⟩ := path_nil_iff.1 h
    by_cases hc : g = W.length ∧ β = GapBit.unset
    · simp [hc.2]
    · simp [hc]
  | cons b x ih =>
    obtain ⟨m, ms', r, rfl, he, hp⟩ := path_cons_iff.1 h
    rcases he with ⟨h0, -⟩ | ⟨hb, -⟩ | ⟨-, rfl⟩
    · exact absurd h0 (by simpa using hW.ne')
    · simp at hb
    · rw [ih hp]
      by_cases hc : g = W.length ∧ β = GapBit.unset
      · simp [hc]
      · simp [hc]

/-- After the occurrence, any bytes can be read. -/
theorem counter_path_after_mk (β : GapBit) {x : List α} {ms : List Bool}
    (h : ms.length = x.length) :
    (counter W g).Path (W.length, β) x ms
      (W.length, if g = W.length ∧ β = GapBit.unset then GapBit.read ms 0 else β) := by
  induction x generalizing β ms with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.1 h
    by_cases hc : g = W.length ∧ β = GapBit.unset
    · simp [hc.2]
    · simp [hc]
  | cons b x ih =>
    cases ms with
    | nil => simp at h
    | cons m ms =>
      refine ⟨_, Or.inr (Or.inr ⟨rfl, rfl⟩), ?_⟩
      have h' :=
        ih (if g = W.length ∧ β = GapBit.unset then GapBit.ofMark m else
          β) (ms := ms) (by simpa using h)
      by_cases hc : g = W.length ∧ β = GapBit.unset
      · simpa [hc] using h'
      · simpa [hc] using h'

/-- The transition rule of the counter and the bit, written out. -/
theorem counter_edge_iff {c : ℕ} {β : GapBit} {b : α} {m : Bool} {t : ℕ × GapBit} :
    (counter W g).Edge (c, β) b m t ↔
      (c = 0 ∧ t = (c, β)) ∨ (W[c]? = some b ∧ t = (c + 1, if c = g then GapBit.ofMark m else β)) ∨
        (c = W.length ∧
          t = (W.length, if g = W.length ∧ β = GapBit.unset then GapBit.ofMark m else β)) :=
  Iff.rfl

/-- For `g ≤ |W|`, a path of the counter from `(|W|, β)` to `(|W|, β')`, with `β` unset when
`|W| ≤ g`, reads `W.drop |W|` followed by some `v`, and `β'` is the bit read from its marks at
`g - |W|` when `|W| ≤ g` and is `β` otherwise. -/
theorem counter_path_read_end (hW : 0 < W.length) (hg : g ≤ W.length) {β β' : GapBit} {x : List α}
    {ms : List Bool} (hβ : W.length ≤ g → β = GapBit.unset)
    (h : (counter W g).Path (W.length, β) x ms (W.length, β')) :
    ∃ v, x = W.drop W.length ++ v ∧ β' = if W.length ≤ g then
      GapBit.read ms (g - W.length) else β := by
  have h' := (Prod.mk.inj (counter_path_after hW h)).2
  refine ⟨x, by simp, ?_⟩
  by_cases hk : W.length ≤ g
  · obtain rfl := hβ hk
    obtain rfl : g = W.length := le_antisymm hg hk
    simpa using h'
  · have hne : g ≠ W.length := by omega
    simpa [hk, hne] using h'

/-- While the occurrence is read: a path from the counter value `c ≥ 1` to the value `k` spells the
rest of the window and then any bytes, and the bit it ends with is read from its marks at the gap.
-/
theorem counter_path_read (hg : g ≤ W.length) {c : ℕ} {β β' : GapBit} {x : List α} {ms : List Bool}
    (hc0 : 0 < c) (hc : c ≤ W.length) (hβ : c ≤ g → β = GapBit.unset)
    (h : (counter W g).Path (c, β) x ms (W.length, β')) :
    ∃ v, x = W.drop c ++ v ∧ β' = if c ≤ g then GapBit.read ms (g - c) else β := by
  induction x generalizing c β ms with
  | nil =>
    obtain rfl : c = W.length := (Prod.mk.inj (path_nil_iff.1 h).2).1
    exact counter_path_read_end hc0 hg hβ h
  | cons b x ih =>
    rcases hc.eq_or_lt with rfl | hlt
    · exact counter_path_read_end hc0 hg hβ h
    obtain ⟨m, ms', r, rfl, he, hp⟩ := path_cons_iff.1 h
    rcases counter_edge_iff.1 he with ⟨h0, -⟩ | ⟨hb, rfl⟩ | ⟨hk, -⟩
    · exact absurd h0 hc0.ne'
    · obtain ⟨v, rfl, rfl⟩ := ih (c := c + 1) (Nat.succ_pos c) hlt (fun h1 ↦ by
        have hne : c ≠ g := by omega
        simpa [hne] using hβ (by omega)) hp
      refine ⟨v, ?_, GapBit.read_step c g m ms' β⟩
      rw [List.drop_eq_getElem_cons hlt, List.cons_append]
      obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.1 hb
      rfl
    · exact absurd hk hlt.ne

/-- A path from the initial counter to the value `k` spells an input that holds the window, and the
bit it ends with is read from its marks at the gap of that occurrence: unset when the gap is the end
of the input. -/
theorem counter_path_start (hW : 0 < W.length) (hg : g ≤ W.length) {β' : GapBit} {x : List α}
    {ms : List Bool} (h : (counter W g).Path (0, GapBit.unset) x ms (W.length, β')) :
    ∃ u v, x = u ++ W ++ v ∧ β' = GapBit.read ms (u.length + g) := by
  induction x generalizing ms with
  | nil => exact absurd (Prod.mk.inj (path_nil_iff.1 h).2).1 hW.ne
  | cons b x ih =>
    obtain ⟨m, ms', r, rfl, he, hp⟩ := path_cons_iff.1 h
    rcases counter_edge_iff.1 he with ⟨-, rfl⟩ | ⟨hb, rfl⟩ | ⟨hk, -⟩
    · obtain ⟨u, v, rfl, rfl⟩ := ih hp
      refine ⟨b :: u, v, by simp, ?_⟩
      rw [List.length_cons, Nat.add_right_comm, GapBit.read_cons_succ]
    · obtain ⟨v, rfl, rfl⟩ := counter_path_read hg Nat.one_pos hW (fun h1 ↦ by
        have hne : 0 ≠ g := by omega
        simp [hne]) hp
      refine ⟨[], v, ?_, ?_⟩
      · cases W with
        | nil => simp at hb
        | cons a W' =>
          obtain rfl : a = b := by simpa using hb
          simp
      · simpa using GapBit.read_step 0 g m ms' GapBit.unset
    · exact absurd hk hW.ne

/-- For `g ≤ |W|` and `c ≤ |W|`, with `β` unset when `c ≤ g`, the counter has a path from `(c, β)`
that reads `W.drop c ++ v` with any marks `ms` of its length and ends at `|W|` with the bit read
from `ms` at `g - c` when `c ≤ g` and with `β` otherwise. -/
theorem counter_path_read_mk (hg : g ≤ W.length) {c : ℕ} {β : GapBit} {v : List α} {ms : List Bool}
    (hc : c ≤ W.length) (hβ : c ≤ g → β = GapBit.unset) (hms : ms.length = (W.drop c ++ v).length) :
    (counter W g).Path (c, β) (W.drop c ++ v) ms
      (W.length, if c ≤ g then GapBit.read ms (g - c) else β) := by
  obtain ⟨n, hn⟩ : ∃ n, n = W.length - c := ⟨_, rfl⟩
  induction n generalizing c β ms with
  | zero =>
    obtain rfl : c = W.length := by omega
    have e : (if W.length ≤ g then GapBit.read ms (g - W.length) else β) =
        if g = W.length ∧ β = GapBit.unset then GapBit.read ms 0 else β := by
      by_cases hk : W.length ≤ g
      · obtain rfl := hβ hk
        obtain rfl : g = W.length := le_antisymm hg hk
        simp
      · have hne : g ≠ W.length := by omega
        simp [hk, hne]
    rw [e]
    simp only [List.drop_length, List.nil_append] at hms ⊢
    exact counter_path_after_mk β hms
  | succ n ih =>
    have hlt : c < W.length := by omega
    rw [List.drop_eq_getElem_cons hlt, List.cons_append] at hms ⊢
    cases ms with
    | nil => simp at hms
    | cons m ms' =>
      rw [← GapBit.read_step]
      refine ⟨_, counter_edge_iff.2 (Or.inr (Or.inl ⟨List.getElem?_eq_getElem hlt, rfl⟩)), ?_⟩
      exact ih (c := c + 1) hlt (fun h1 ↦ by
        have hne : c ≠ g := by omega
        simpa [hne] using hβ (by omega)) (by simpa using hms) (by omega)

/-- Every input that holds the window is spelled by a path from the initial counter to the value `k`
that follows that occurrence, with any marks, and the path ends with the bit read from the marks at
the gap. -/
theorem counter_path_start_mk (hW : 0 < W.length) (hg : g ≤ W.length) {u v : List α}
    {ms : List Bool} (hms : ms.length = (u ++ W ++ v).length) :
    (counter W g).Path (0, GapBit.unset) (u ++ W ++ v) ms
      (W.length, GapBit.read ms (u.length + g)) := by
  have hwin : ∀ ms : List Bool, ms.length = (W ++ v).length →
      (counter W g).Path (0, GapBit.unset) (W ++ v) ms (W.length, GapBit.read ms g) := by
    intro ms hms
    cases W with
    | nil => simp at hW
    | cons a W' =>
      cases ms with
      | nil => simp at hms
      | cons m ms' =>
        refine ⟨_, counter_edge_iff.2 (Or.inr (Or.inl ⟨rfl, rfl⟩)), ?_⟩
        have h := counter_path_read_mk (W := a :: W') (g := g) hg (c := 1) (v := v) (ms := ms')
          (β := if 0 = g then GapBit.ofMark m else GapBit.unset) (by simp) (fun h1 ↦ by
            have hne : 0 ≠ g := by omega
            simp [hne]) (by simpa using hms)
        have e := GapBit.read_step 0 g m ms' GapBit.unset
        simp only [Nat.zero_add, Nat.zero_le, ite_true, Nat.sub_zero] at e
        rw [e] at h
        exact h
  have key := (counter_path_idle (W := W) (g := g) GapBit.unset (u := u) (ms := ms.take u.length)
    (by simp [hms])).append (hwin (ms.drop u.length) (by simp [hms]))
  rw [List.take_append_drop, GapBit.read_drop, ← List.append_assoc] at key
  exact key

/-- The paths of the counter from its initial state to the value `k`: they spell the inputs that
hold the window, and the bit at the end is the mark of the edge at the gap of some occurrence, unset
when that gap is the end of the input. -/
theorem counter_path_iff (hW : W ≠ []) (hg : g ≤ W.length) {β : GapBit} {x : List α}
    {ms : List Bool} :
    (counter W g).Path (0, GapBit.unset) x ms (W.length, β) ↔
      ms.length = x.length ∧ ∃ u v, x = u ++ W ++ v ∧ β = GapBit.read ms (u.length + g) := by
  constructor
  · exact fun h ↦ ⟨h.length_eq, counter_path_start (List.length_pos_iff.2 hW) hg h⟩
  · rintro ⟨hms, u, v, rfl, rfl⟩
    exact counter_path_start_mk (List.length_pos_iff.2 hW) hg hms

end MarkedGraph

namespace Automaton

open MarkedGraph

variable {α : Type u} {σ : Type v} {τ : Type w} (A : Automaton α σ τ)

/-! ### The configuration graph -/

/-- The configuration graph of the membership proof of Theorem 12, for the window `W`, its gap `g`
and the bit asked for, set (`want = true`) or clear. A configuration is a state of the armed-run
automaton, untrimmed, with a counter and a bit, which read each edge's byte and mark as
`counter W g` says. The initial configuration has the initial state, the counter `0` and the bit
unset. A configuration is final when its state is final, the counter is `k = |W|` and the bit has
the value asked for, where for `g = k` a bit that is still unset counts as set: the input ends at
the gap. -/
def config (W : List α) (g : ℕ) (want : Bool) :
    MarkedGraph α Bool (ArmedState σ × (ℕ × GapBit)) where
  Edge s b m t := A.armed.Edge s.1 b m t.1 ∧ (counter W g).Edge s.2 b m t.2
  Init s := A.armed.Init s.1 ∧ s.2 = (0, GapBit.unset)
  Final s := A.armed.Final s.1 ∧ s.2.1 = W.length ∧
    (if g = W.length ∧ s.2.2 = GapBit.unset then GapBit.set else s.2.2) = GapBit.ofMark want

/-- The configurations that can occur: a state the armed-run automaton can enter, a counter value
from `0` to `k` and a bit. -/
def configStates (W : List α) : Set (ArmedState σ × (ℕ × GapBit)) :=
  A.armedStates ×ˢ (Set.Iic W.length ×ˢ Set.univ)

variable {A} {W : List α} {g : ℕ} {want : Bool}

/-- A path of the configuration graph is a path of the armed-run automaton together with a path of
the counter that reads the same bytes and the same marks. -/
theorem config_path_iff {s t : ArmedState σ × (ℕ × GapBit)} {x : List α} {ms : List Bool} :
    (A.config W g want).Path s x ms t ↔
      A.armed.Path s.1 x ms t.1 ∧ (counter W g).Path s.2 x ms t.2 := by
  induction x generalizing s ms with
  | nil =>
    simp only [path_nil_iff]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
    · rintro ⟨⟨rfl, h₁⟩, -, h₂⟩
      exact ⟨rfl, Prod.ext h₁ h₂⟩
  | cons b x ih =>
    simp only [path_cons_iff]
    constructor
    · rintro ⟨m, ms', r, rfl, ⟨he₁, he₂⟩, hp⟩
      exact ⟨⟨m, ms', r.1, rfl, he₁, (ih.1 hp).1⟩, m, ms', r.2, rfl, he₂, (ih.1 hp).2⟩
    · rintro ⟨⟨m, ms', r₁, rfl, he₁, hp₁⟩, m', ms'', r₂, heq, he₂, hp₂⟩
      obtain ⟨rfl, rfl⟩ := List.cons.inj heq
      exact ⟨m, ms', (r₁, r₂), rfl, ⟨he₁, he₂⟩, ih.2 ⟨hp₁, hp₂⟩⟩

/-- The bit a run ends with, after the end-of-input closure, has the value asked for exactly when
the gap of the occurrence is a boundary or is not, as asked. -/
theorem closed_bit_iff {x u v : List α} (hx : A.Complete x) (hxe : x = u ++ W ++ v)
    (hg : g ≤ W.length) :
    (if g = W.length ∧ GapBit.read (A.starts x) (u.length + g) = GapBit.unset then GapBit.set
      else GapBit.read (A.starts x) (u.length + g)) = GapBit.ofMark want ↔
      (A.Boundary x (u.length + g) ↔ want = true) := by
  have hlen : x.length = u.length + W.length + v.length := by simp [hxe, Nat.add_assoc]
  by_cases hi : u.length + g < x.length
  · have hr : GapBit.read (A.starts x) (u.length + g) =
      GapBit.ofMark (decide (A.Boundary x (u.length + g))) :=
      GapBit.read_of_getElem? (by rw [starts, getElem?_startsAt]; simp [hi])
    rw [hr]
    cases want <;> simp
  · obtain rfl : g = W.length := by omega
    have hr : GapBit.read (A.starts x) (u.length + W.length) = GapBit.unset :=
      GapBit.read_of_le (by simp; omega)
    have hb : A.Boundary x (u.length + W.length) := by
      have h := (A.boundary_length_iff x).2 hx
      rwa [show x.length = u.length + W.length by omega] at h
    rw [hr]
    cases want <;> simp [hb, GapBit.ofMark]

/-- The membership proof of Theorem 12, correctness with marks: the configuration graph has an
accepting path that spells `x` with the marks `ms` exactly when `x` is completely tokenizable, `ms`
marks its token starts, and `x` holds an occurrence of `W` at which gap `g` is a boundary, if the
bit asked for is set, or is not one, if it is clear. -/
theorem config_accepts_iff (hW : W ≠ []) (hg : g ≤ W.length) {x : List α} {ms : List Bool} :
    (A.config W g want).Accepts x ms ↔
      A.Complete x ∧ ms = A.starts x ∧
        ∃ u v : List α, x = u ++ W ++ v ∧ (A.Boundary x (u.length + g) ↔ want = true) := by
  constructor
  · rintro ⟨s, t, ⟨hs₁, hs₂⟩, ⟨ht₁, ht₂, ht₃⟩, hp⟩
    obtain ⟨p₁, p₂⟩ := config_path_iff.1 hp
    obtain ⟨hx, rfl⟩ := armed_accepts_iff.1 ⟨s.1, t.1, hs₁, ht₁, p₁⟩
    rw [hs₂, show t.2 = (W.length, t.2.2) from Prod.ext ht₂ rfl] at p₂
    obtain ⟨-, u, v, hxe, hβ⟩ := (counter_path_iff hW hg).1 p₂
    rw [hβ] at ht₃
    exact ⟨hx, rfl, u, v, hxe, (closed_bit_iff hx hxe hg).1 ht₃⟩
  · rintro ⟨hx, rfl, u, v, hxe, hb⟩
    obtain ⟨s, t, hs, ht, p₁⟩ := armed_accepts_iff.2 ⟨hx, rfl⟩
    have p₂ := (counter_path_iff (g := g) hW hg).2 ⟨p₁.length_eq, u, v, hxe, rfl⟩
    exact ⟨(s, (0, GapBit.unset)),
      (t, (W.length, GapBit.read (A.starts x) (u.length + g))), ⟨hs, rfl⟩,
      ⟨ht, rfl, (closed_bit_iff hx hxe hg).2 hb⟩, config_path_iff.2 ⟨p₁, p₂⟩⟩

/-- The membership proof of Theorem 12, correctness: the configuration graph accepts exactly the
completely tokenizable inputs that hold an occurrence of `W` at which gap `g` is a boundary, if the
bit asked for is set, or is not one, if it is clear. -/
theorem config_acceptsWord_iff (hW : W ≠ []) (hg : g ≤ W.length) {x : List α} :
    (A.config W g want).AcceptsWord x ↔
      A.Complete x ∧ ∃ u v : List α, x = u ++ W ++ v ∧
        (A.Boundary x (u.length + g) ↔ want = true) := by
  constructor
  · rintro ⟨ms, h⟩
    exact ⟨((config_accepts_iff hW hg).1 h).1, ((config_accepts_iff hW hg).1 h).2.2⟩
  · rintro ⟨hx, h⟩
    exact ⟨_, (config_accepts_iff hW hg).2 ⟨hx, rfl, h⟩⟩

/-- Asked for a set bit, the configuration graph has an accepting path exactly when gap `g` is a
boundary at some occurrence of `W` in a completely tokenizable input. -/
theorem config_set_iff (hW : W ≠ []) (hg : g ≤ W.length) :
    (∃ x, (A.config W g true).AcceptsWord x) ↔
      ∃ u v : List α, A.Complete (u ++ W ++ v) ∧ A.Boundary (u ++ W ++ v) (u.length + g) := by
  constructor
  · rintro ⟨x, h⟩
    obtain ⟨hx, u, v, rfl, hb⟩ := (config_acceptsWord_iff hW hg).1 h
    exact ⟨u, v, hx, hb.2 rfl⟩
  · rintro ⟨u, v, hx, hb⟩
    exact ⟨_, (config_acceptsWord_iff hW hg).2 ⟨hx, u, v, rfl, fun _ ↦ rfl, fun _ ↦ hb⟩⟩

/-- Asked for a clear bit, the configuration graph has an accepting path exactly when a token
crosses gap `g` at some occurrence of `W` in a completely tokenizable input. -/
theorem config_clear_iff (hW : W ≠ []) (hg : g ≤ W.length) :
    (∃ x, (A.config W g false).AcceptsWord x) ↔
      ∃ u v : List α, A.Complete (u ++ W ++ v) ∧ ¬ A.Boundary (u ++ W ++ v) (u.length + g) := by
  constructor
  · rintro ⟨x, h⟩
    obtain ⟨hx, u, v, rfl, hb⟩ := (config_acceptsWord_iff hW hg).1 h
    exact ⟨u, v, hx, fun h ↦ Bool.false_ne_true (hb.1 h)⟩
  · rintro ⟨u, v, hx, hb⟩
    exact ⟨_, (config_acceptsWord_iff hW hg).2
      ⟨hx, u, v, rfl, fun h ↦ absurd h hb, fun h ↦ nomatch h⟩⟩

/-! ### The count -/

/-- There are finitely many configurations that can occur when the automaton has finitely many
states. -/
theorem configStates_finite [Finite σ] : (A.configStates W).Finite :=
  (Set.toFinite _).prod ((Set.finite_Iic _).prod Set.finite_univ)

/-- There are exactly `3 (k + 1) (n + 1) 2 ^ n` such configurations, for `n` live states. -/
theorem ncard_configStates [Finite σ] :
    (A.configStates W).ncard =
      3 * (W.length + 1) * (({q | A.Live q}.ncard + 1) * 2 ^ {q | A.Live q}.ncard) := by
  rw [configStates, Set.ncard_prod, Set.ncard_prod, ncard_armedStates,
    Set.ncard_Iic_nat, Set.ncard_univ,
    GapBit.card_eq, Nat.mul_comm (W.length + 1) 3, Nat.mul_comm]

/-- An initial configuration of the configuration graph is one that can occur. -/
theorem config_init_mem {s : ArmedState σ × (ℕ × GapBit)} (h : (A.config W g want).Init s) :
    s ∈ A.configStates W := by
  refine ⟨armed_init_mem h.1, ?_, Set.mem_univ _⟩
  rw [h.2]
  exact Nat.zero_le _

/-- An edge of the configuration graph from a configuration that can occur leads to one that can
occur. -/
theorem configStates_closed ⦃s : ArmedState σ × (ℕ × GapBit)⦄ ⦃b : α⦄ ⦃m : Bool⦄
    ⦃t : ArmedState σ × (ℕ × GapBit)⦄ (hs : s ∈ A.configStates W)
    (h : (A.config W g want).Edge s b m t) :
    t ∈ A.configStates W := by
  refine ⟨armed_edge_mem h.1, ?_, Set.mem_univ _⟩
  have hs2 : s.2.1 ≤ W.length := hs.2.1
  rcases h.2 with ⟨-, ht⟩ | ⟨hb, ht⟩ | ⟨-, ht⟩
  · rw [ht]
    exact hs2
  · rw [ht]
    exact (List.getElem?_eq_some_iff.1 hb).1
  · rw [ht]
    exact Nat.le_refl _

/-- The membership proof of Theorem 12, the count: the configurations reached from the initial one
number at most `3 (k + 1) (n + 1) 2 ^ n`, for a window of `k` bytes and `n` live states. -/
theorem ncard_config_reach_le [Finite σ] :
    {s | (A.config W g want).Reach s}.ncard ≤
      3 * (W.length + 1) * (({q | A.Live q}.ncard + 1) * 2 ^ {q | A.Live q}.ncard) := by
  rw [← ncard_configStates]
  exact Set.ncard_le_ncard
    (fun _ h ↦ Reach.mem_of_closed (fun _ ↦ config_init_mem) configStates_closed h)
    configStates_finite

/-- The configurations reached from the initial one are finitely many. -/
theorem finite_config_reach [Finite σ] : {s | (A.config W g want).Reach s}.Finite :=
  configStates_finite.subset fun _ h ↦
    Reach.mem_of_closed (fun _ ↦ config_init_mem) configStates_closed h

/-- An accepting computation need not repeat a configuration: an accepted input can be replaced by
an accepted input of fewer than `3 (k + 1) (n + 1) 2 ^ n` bytes. -/
theorem exists_short_config_acceptsWord [Finite σ] {x : List α}
    (h : (A.config W g want).AcceptsWord x) :
    ∃ x', (A.config W g want).AcceptsWord x' ∧
      x'.length < 3 * (W.length + 1) * (({q | A.Live q}.ncard + 1) * 2 ^ {q | A.Live q}.ncard) := by
  obtain ⟨ms, h⟩ := h
  obtain ⟨x', ms', h', hlt⟩ := h.exists_length_lt configStates_finite (fun _ ↦ config_init_mem)
    configStates_closed
  exact ⟨x', ⟨ms', h'⟩, ncard_configStates (A := A) ▸ hlt⟩

/-! ### The length bounds -/

/-- A crossing read on the automaton alone: an offset of a completely tokenizable input that is not
a boundary is found with fewer than `(n + 1) 2 ^ n` bytes before it and as few after it. -/
theorem exists_short_not_boundary [Finite σ] {p q : List α} (hx : A.Complete (p ++ q))
    (hb : ¬ A.Boundary (p ++ q) p.length) :
    ∃ p' q' : List α, A.Complete (p' ++ q') ∧ ¬ A.Boundary (p' ++ q') p'.length ∧
      p'.length < ({q | A.Live q}.ncard + 1) * 2 ^ {q | A.Live q}.ncard ∧
      q'.length < ({q | A.Live q}.ncard + 1) * 2 ^ {q | A.Live q}.ncard := by
  obtain ⟨ms, i, f, hi, hf, hp⟩ := armed_acceptsWord_iff.2 hx
  obtain ⟨r, hp₁, hp₂⟩ := hp.split
  obtain ⟨p', mp, hp₁', hlt₁⟩ := armed_path_exists_length_lt hp₁ (armed_init_mem hi)
  obtain ⟨q', mq, hp₂', hlt₂⟩ :=
    armed_path_exists_length_lt hp₂ (armed_reach_mem ⟨i, p, _, hi, hp₁⟩)
  refine ⟨p', q',
    armed_acceptsWord_iff.1 ⟨_, i, f, hi, hf, hp₁'.append hp₂'⟩, fun h ↦ hb ?_, hlt₁, hlt₂⟩
  exact (armed_boundary_state hi hf hp₁ hp₂).1 ((armed_boundary_state hi hf hp₁' hp₂').2 h)

/-- The two length bounds in one statement: an occurrence of `W` in a completely tokenizable input
at which gap `g ≤ k` is a boundary, or is not one, as `want` says, is found in an input of fewer
than `3 (k + 1) (n + 1) 2 ^ n` bytes. For a non-empty window this is the configuration graph; for
the empty window the bound is read on the automaton. -/
theorem exists_short_gap [Finite σ] (hg : g ≤ W.length)
    (h : ∃ u v : List α, A.Complete (u ++ W ++ v) ∧
      (A.Boundary (u ++ W ++ v) (u.length + g) ↔ want = true)) :
    ∃ u v : List α, A.Complete (u ++ W ++ v) ∧
      (A.Boundary (u ++ W ++ v) (u.length + g) ↔ want = true) ∧
      (u ++ W ++ v).length <
        3 * (W.length + 1) * (({q | A.Live q}.ncard + 1) * 2 ^ {q | A.Live q}.ncard) := by
  obtain ⟨u, v, hx, hb⟩ := h
  by_cases hW : W = []
  · subst hW
    obtain rfl : g = 0 := by simpa using hg
    obtain ⟨N, hN⟩ : ∃ N, N = ({q | A.Live q}.ncard + 1) * 2 ^ {q | A.Live q}.ncard := ⟨_, rfl⟩
    have hNpos : 0 < N := hN ▸ Nat.mul_pos (Nat.succ_pos _) (Nat.two_pow_pos _)
    cases want with
    | true =>
      refine ⟨[], [], (A.boundary_length_iff []).1 (A.boundary_zero []),
        ⟨fun _ ↦ rfl, fun _ ↦ A.boundary_zero _⟩,
        ?_⟩
      rw [← hN]
      simp only [List.append_nil, List.length_nil]
      omega
    | false =>
      have hx' : A.Complete (u ++ v) := by simpa using hx
      have hb' : ¬ A.Boundary (u ++ v) u.length := by simpa using hb
      obtain ⟨p', q', hx'', hb'', hlt₁, hlt₂⟩ := exists_short_not_boundary hx' hb'
      refine ⟨p', q', by simpa using hx'', by simpa using hb'', ?_⟩
      rw [← hN] at hlt₁ hlt₂ ⊢
      simp only [List.append_nil, List.length_append, List.length_nil]
      omega
  · obtain ⟨x', h', hlt⟩ :=
      exists_short_config_acceptsWord ((config_acceptsWord_iff hW hg).2 ⟨hx, u, v, rfl, hb⟩)
    obtain ⟨hx', u', v', rfl, hb'⟩ := (config_acceptsWord_iff hW hg).1 h'
    exact ⟨u', v', hx', hb', hlt⟩

/-- The bound of the membership proof of Theorem 12 for a boundary: a gap `g ≤ k` of a window of `k`
bytes that is a boundary at some occurrence in a completely tokenizable input is a boundary at an
occurrence in a completely tokenizable input of fewer than `3 (k + 1) (n + 1) 2 ^ n` bytes, for `n`
live states. -/
theorem exists_short_boundary_occurrence [Finite σ] (hg : g ≤ W.length)
    (h : ∃ u v : List α, A.Complete (u ++ W ++ v) ∧ A.Boundary (u ++ W ++ v) (u.length + g)) :
    ∃ u v : List α, A.Complete (u ++ W ++ v) ∧ A.Boundary (u ++ W ++ v) (u.length + g) ∧
      (u ++ W ++ v).length <
        3 * (W.length + 1) * (({q | A.Live q}.ncard + 1) * 2 ^ {q | A.Live q}.ncard) := by
  obtain ⟨u, v, hx, hb⟩ := h
  obtain ⟨u', v', hx', hb', hlt⟩ :=
    exists_short_gap (want := true) hg ⟨u, v, hx, fun _ ↦ rfl, fun _ ↦ hb⟩
  exact ⟨u', v', hx', hb'.2 rfl, hlt⟩

/-- The bound of the membership proof of Theorem 12 for a crossing: a gap `g ≤ k` of a window of `k`
bytes that a token crosses at some occurrence in a completely tokenizable input is crossed at an
occurrence in a completely tokenizable input of fewer than `3 (k + 1) (n + 1) 2 ^ n` bytes, for `n`
live states. -/
theorem exists_short_crossing_occurrence [Finite σ] (hg : g ≤ W.length)
    (h : ∃ u v : List α, A.Complete (u ++ W ++ v) ∧ ¬ A.Boundary (u ++ W ++ v) (u.length + g)) :
    ∃ u v : List α, A.Complete (u ++ W ++ v) ∧ ¬ A.Boundary (u ++ W ++ v) (u.length + g) ∧
      (u ++ W ++ v).length <
        3 * (W.length + 1) * (({q | A.Live q}.ncard + 1) * 2 ^ {q | A.Live q}.ncard) := by
  obtain ⟨u, v, hx, hb⟩ := h
  obtain ⟨u', v', hx', hb', hlt⟩ := exists_short_gap (want := false) hg
    ⟨u, v, hx, fun h ↦ absurd h hb, fun h ↦ nomatch h⟩
  exact ⟨u', v', hx', fun h ↦ Bool.false_ne_true (hb'.1 h), hlt⟩

variable (A W) in
/-- The bound grows with the number of states, and the live states are among the states. -/
theorem gap_bound_le_card [Finite σ] :
    3 * (W.length + 1) * (({q | A.Live q}.ncard + 1) * 2 ^ {q | A.Live q}.ncard) ≤
      3 * (W.length + 1) * ((Nat.card σ + 1) * 2 ^ Nat.card σ) := by
  have hle : {q | A.Live q}.ncard ≤ Nat.card σ := Set.ncard_le_card _
  exact Nat.mul_le_mul_left _
    (Nat.mul_le_mul (Nat.succ_le_succ hle) (Nat.pow_le_pow_right Nat.two_pos hle))

/-- **Corollary 7** (Long refutations), the last claim: a gap of a window of `k` bytes that is a
boundary at some occurrence, over a token automaton of `n` states, is a boundary at an occurrence in
an input of fewer than `3 (k + 1) (n + 1) 2 ^ n` bytes. -/
theorem exists_short_boundary_occurrence_card [Finite σ] (hg : g ≤ W.length)
    (h : ∃ u v : List α, A.Complete (u ++ W ++ v) ∧ A.Boundary (u ++ W ++ v) (u.length + g)) :
    ∃ u v : List α, A.Complete (u ++ W ++ v) ∧ A.Boundary (u ++ W ++ v) (u.length + g) ∧
      (u ++ W ++ v).length < 3 * (W.length + 1) * ((Nat.card σ + 1) * 2 ^ Nat.card σ) := by
  obtain ⟨u, v, hx, hb, hlt⟩ := exists_short_boundary_occurrence hg h
  exact ⟨u, v, hx, hb, hlt.trans_le (gap_bound_le_card A W)⟩

/-- The same bound in the number of states for a crossing. -/
theorem exists_short_crossing_occurrence_card [Finite σ] (hg : g ≤ W.length)
    (h : ∃ u v : List α, A.Complete (u ++ W ++ v) ∧ ¬ A.Boundary (u ++ W ++ v) (u.length + g)) :
    ∃ u v : List α, A.Complete (u ++ W ++ v) ∧ ¬ A.Boundary (u ++ W ++ v) (u.length + g) ∧
      (u ++ W ++ v).length < 3 * (W.length + 1) * ((Nat.card σ + 1) * 2 ^ Nat.card σ) := by
  obtain ⟨u, v, hx, hb, hlt⟩ := exists_short_crossing_occurrence hg h
  exact ⟨u, v, hx, hb, hlt.trans_le (gap_bound_le_card A W)⟩

/-!
### Decidability of the profile

Each verdict is the answer to a path question in a finite graph, and it is determined by the inputs
below the bound of the configuration graph. Lemma 7 gives the much smaller bound `k + 2n` for an
occurrence and for a crossing, with `n` the number of states; the bound here is the one that also
covers a boundary.
-/

/-- Section 11: gap `g` is not forced exactly when some completely tokenizable input has an
occurrence of `W` that a token crosses at `g`. -/
theorem not_forced_iff :
    ¬ A.Forced W g ↔
      ∃ u v : List α, A.Complete (u ++ W ++ v) ∧ ¬ A.Boundary (u ++ W ++ v) (u.length + g) := by
  simp [Forced]

/-- Section 11: gap `g` is not crossed exactly when some completely tokenizable input has an
occurrence of `W` cut at `g`. -/
theorem not_crossed_iff :
    ¬ A.Crossed W g ↔
      ∃ u v : List α, A.Complete (u ++ W ++ v) ∧ A.Boundary (u ++ W ++ v) (u.length + g) := by
  simp [Crossed]

/-- A gap inside the window, as a path question: some completely tokenizable input has an occurrence
of `W` at which gap `g < k` is a boundary, or is not one, as `e` says, exactly when some path of the
trimmed armed-run automaton between retained states spells `W` with the mark `e` on the edge that
reads `W[g]`. -/
theorem exists_gap_iff_spelled (hg : g < W.length) (e : Bool) :
    (∃ u v : List α, A.Complete (u ++ W ++ v) ∧
      (A.Boundary (u ++ W ++ v) (u.length + g) ↔ e = true)) ↔
      ∃ ms, A.armed.Spelled W ms ∧ ms[g]? = some e := by
  constructor
  · rintro ⟨u, v, hx, hb⟩
    refine ⟨_, armed_spelled_iff.2 ⟨u, v, hx, rfl⟩, ?_⟩
    rw [getElem?_startsAt]
    cases e <;> simpa [hg] using hb
  · rintro ⟨ms, hsp, hm⟩
    obtain ⟨u, v, hx, -, hall⟩ := armed_spelled_iff_forall.1 hsp
    refine ⟨u, v, hx, ?_⟩
    rw [← hall g hg, hm]
    simp

/-- The gap after the window, as a path question, the end-of-input closure counting as a mark: some
completely tokenizable input has an occurrence of `W` whose end is a boundary, or is not one, as `e`
says, exactly when some path of the trimmed armed-run automaton between retained states spells `W`
and ends at a fresh-boundary state, or does not, as `e` says. -/
theorem exists_end_iff_path (e : Bool) :
    (∃ u v : List α, A.Complete (u ++ W ++ v) ∧
      (A.Boundary (u ++ W ++ v) (u.length + W.length) ↔ e = true)) ↔
      ∃ s t ms, A.armed.Retained s ∧ A.armed.Retained t ∧
        A.armed.Path s W ms t ∧ t.1.isNone = e := by
  constructor
  · rintro ⟨u, v, hx, hb⟩
    obtain ⟨s, t, hs, ht, hp, -, he⟩ :=
      (armed_spelled_ends_iff (e₀ := decide (A.Boundary (u ++ W ++ v) u.length)) (e₁ := e)).2
        ⟨u, v, hx, rfl, by simp, hb.symm⟩
    exact ⟨s, t, _, hs, ht, hp, he⟩
  · rintro ⟨s, t, ms, hs, ht, hp, he⟩
    obtain ⟨u, v, hx, -, -, hb⟩ := armed_spelled_ends_iff.1 ⟨s, t, hs, ht, hp, rfl, he⟩
    exact ⟨u, v, hx, hb.symm⟩

/-- Section 11, the two questions of a gap inside the window as path questions in the trimmed
armed-run automaton: gap `g < k` is not forced exactly when some path between retained states spells
`W` with the edge that reads `W[g]` unmarked, and not crossed exactly when some such path has that
edge marked. -/
theorem not_forced_and_not_crossed_iff_spelled (hg : g < W.length) :
    (¬ A.Forced W g ↔ ∃ ms, A.armed.Spelled W ms ∧ ms[g]? = some false) ∧
      (¬ A.Crossed W g ↔ ∃ ms, A.armed.Spelled W ms ∧ ms[g]? = some true) := by
  rw [not_forced_iff, not_crossed_iff, ← exists_gap_iff_spelled hg false,
    ← exists_gap_iff_spelled hg true]
  simp

/-- Section 11, the two questions of the gap after the window as path questions: gap `k` is not
forced exactly when some path between retained states spells `W` and ends at a state that is not a
fresh boundary, and not crossed exactly when some such path ends at a fresh-boundary state. -/
theorem not_forced_and_not_crossed_end_iff_path :
    (¬ A.Forced W W.length ↔
        ∃ s t ms, A.armed.Retained s ∧ A.armed.Retained t ∧
          A.armed.Path s W ms t ∧ t.1.isNone = false) ∧
      (¬ A.Crossed W W.length ↔
        ∃ s t ms, A.armed.Retained s ∧ A.armed.Retained t ∧
          A.armed.Path s W ms t ∧ t.1.isNone = true) := by
  rw [not_forced_iff, not_crossed_iff, ← exists_end_iff_path false, ← exists_end_iff_path true]
  simp

/-- A shortest input of either kind exists and is below the bound. -/
theorem exists_shortest_gap [Finite σ] (hg : g ≤ W.length)
    (h : ∃ u v : List α, A.Complete (u ++ W ++ v) ∧
      (A.Boundary (u ++ W ++ v) (u.length + g) ↔ want = true)) :
    ∃ u v : List α, A.Complete (u ++ W ++ v) ∧
      (A.Boundary (u ++ W ++ v) (u.length + g) ↔ want = true) ∧
      (u ++ W ++ v).length <
        3 * (W.length + 1) * (({q | A.Live q}.ncard + 1) * 2 ^ {q | A.Live q}.ncard) ∧
      ∀ u' v' : List α, A.Complete (u' ++ W ++ v') →
        (A.Boundary (u' ++ W ++ v') (u'.length + g) ↔ want = true) →
        (u ++ W ++ v).length ≤ (u' ++ W ++ v').length := by
  classical
  have hex : ∃ n, ∃ u v : List α, A.Complete (u ++ W ++ v) ∧
      (A.Boundary (u ++ W ++ v) (u.length + g) ↔ want = true) ∧ (u ++ W ++ v).length = n := by
    obtain ⟨u, v, hx, hb⟩ := h
    exact ⟨_, u, v, hx, hb, rfl⟩
  obtain ⟨u, v, hx, hb, hlen⟩ := Nat.find_spec hex
  have hmin : ∀ u' v' : List α, A.Complete (u' ++ W ++ v') →
      (A.Boundary (u' ++ W ++ v') (u'.length + g) ↔ want = true) →
      (u ++ W ++ v).length ≤ (u' ++ W ++ v').length := fun u' v' hx' hb' ↦ by
    rw [hlen]
    exact Nat.find_min' hex ⟨u', v', hx', hb', rfl⟩
  obtain ⟨u', v', hx', hb', hlt⟩ := exists_short_gap hg h
  exact ⟨u, v, hx, hb, (hmin u' v' hx' hb').trans_lt hlt, hmin⟩

/-- Section 11, a shortest counterexample to the verdict forced: when gap `g ≤ k` is not forced, a
shortest completely tokenizable input with an occurrence of `W` that a token crosses at `g` exists,
and it has fewer than `3 (k + 1) (n + 1) 2 ^ n` bytes. -/
theorem exists_shortest_crossing_of_not_forced [Finite σ] (hg : g ≤ W.length) (h : ¬ A.Forced W g) :
    ∃ u v : List α, A.Complete (u ++ W ++ v) ∧ ¬ A.Boundary (u ++ W ++ v) (u.length + g) ∧
      (u ++ W ++ v).length <
        3 * (W.length + 1) * (({q | A.Live q}.ncard + 1) * 2 ^ {q | A.Live q}.ncard) ∧
      ∀ u' v' : List α, A.Complete (u' ++ W ++ v') → ¬ A.Boundary (u' ++ W ++ v') (u'.length + g) →
        (u ++ W ++ v).length ≤ (u' ++ W ++ v').length := by
  obtain ⟨u, v, hx, hb⟩ := not_forced_iff.1 h
  obtain ⟨u', v', hx', hb', hlt, hmin⟩ := exists_shortest_gap (want := false) hg
    ⟨u, v, hx, fun h ↦ absurd h hb, fun h ↦ nomatch h⟩
  exact ⟨u', v', hx', fun h ↦ Bool.false_ne_true (hb'.1 h), hlt,
    fun u'' v'' hx'' hb'' ↦ hmin u'' v'' hx'' ⟨fun h ↦ absurd h hb'', fun h ↦ nomatch h⟩⟩

/-- Section 11, a shortest counterexample to the verdict crossed: when gap `g ≤ k` is not crossed, a
shortest completely tokenizable input with an occurrence of `W` cut at `g` exists, and it has fewer
than `3 (k + 1) (n + 1) 2 ^ n` bytes. -/
theorem exists_shortest_boundary_of_not_crossed [Finite σ] (hg : g ≤ W.length)
    (h : ¬ A.Crossed W g) :
    ∃ u v : List α, A.Complete (u ++ W ++ v) ∧ A.Boundary (u ++ W ++ v) (u.length + g) ∧
      (u ++ W ++ v).length <
        3 * (W.length + 1) * (({q | A.Live q}.ncard + 1) * 2 ^ {q | A.Live q}.ncard) ∧
      ∀ u' v' : List α, A.Complete (u' ++ W ++ v') → A.Boundary (u' ++ W ++ v') (u'.length + g) →
        (u ++ W ++ v).length ≤ (u' ++ W ++ v').length := by
  obtain ⟨u, v, hx, hb⟩ := not_crossed_iff.1 h
  obtain ⟨u', v', hx', hb', hlt, hmin⟩ := exists_shortest_gap (want := true) hg
    ⟨u, v, hx, fun _ ↦ rfl, fun _ ↦ hb⟩
  exact ⟨u', v', hx', hb'.2 rfl, hlt, fun u'' v'' hx'' hb'' ↦
    hmin u'' v'' hx'' ⟨fun _ ↦ rfl, fun _ ↦ hb''⟩⟩

/-- Section 11, the verdict forced is determined by bounded inputs: gap `g ≤ k` is forced exactly
when it is a boundary at every occurrence of `W` in a completely tokenizable input of fewer than
`3 (k + 1) (n + 1) 2 ^ n` bytes. -/
theorem forced_iff_short [Finite σ] (hg : g ≤ W.length) :
    A.Forced W g ↔ ∀ u v : List α, A.Complete (u ++ W ++ v) →
      (u ++ W ++ v).length <
        3 * (W.length + 1) * (({q | A.Live q}.ncard + 1) * 2 ^ {q | A.Live q}.ncard) →
      A.Boundary (u ++ W ++ v) (u.length + g) := by
  refine ⟨fun h u v hx _ ↦ h u v hx, fun h ↦ by_contra fun hn ↦ ?_⟩
  obtain ⟨u, v, hx, hb, hlt⟩ := exists_short_crossing_occurrence hg (not_forced_iff.1 hn)
  exact hb (h u v hx hlt)

/-- Section 11, the verdict crossed is determined by bounded inputs: gap `g ≤ k` is crossed exactly
when it is a boundary at no occurrence of `W` in a completely tokenizable input of fewer than
`3 (k + 1) (n + 1) 2 ^ n` bytes. -/
theorem crossed_iff_short [Finite σ] (hg : g ≤ W.length) :
    A.Crossed W g ↔ ∀ u v : List α, A.Complete (u ++ W ++ v) →
      (u ++ W ++ v).length <
        3 * (W.length + 1) * (({q | A.Live q}.ncard + 1) * 2 ^ {q | A.Live q}.ncard) →
      ¬ A.Boundary (u ++ W ++ v) (u.length + g) := by
  refine ⟨fun h u v hx _ ↦ h u v hx, fun h ↦ by_contra fun hn ↦ ?_⟩
  obtain ⟨u, v, hx, hb, hlt⟩ := exists_short_boundary_occurrence hg (not_crossed_iff.1 hn)
  exact h u v hx hlt hb

/-- Section 11, the verdict open is determined by bounded inputs: gap `g ≤ k` is open exactly when
it is a boundary at an occurrence of `W` in a completely tokenizable input of fewer than
`3 (k + 1) (n + 1) 2 ^ n` bytes and is not one at another such occurrence. -/
theorem open_iff_short [Finite σ] (hg : g ≤ W.length) :
    A.Open W g ↔
      (∃ u v : List α, A.Complete (u ++ W ++ v) ∧ A.Boundary (u ++ W ++ v) (u.length + g) ∧
        (u ++ W ++ v).length <
          3 * (W.length + 1) * (({q | A.Live q}.ncard + 1) * 2 ^ {q | A.Live q}.ncard)) ∧
      ∃ u v : List α, A.Complete (u ++ W ++ v) ∧ ¬ A.Boundary (u ++ W ++ v) (u.length + g) ∧
        (u ++ W ++ v).length <
          3 * (W.length + 1) * (({q | A.Live q}.ncard + 1) * 2 ^ {q | A.Live q}.ncard) := by
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨exists_short_boundary_occurrence hg h₁, exists_short_crossing_occurrence hg h₂⟩
  · rintro ⟨⟨u, v, hx, hb, -⟩, u', v', hx', hb', -⟩
    exact ⟨⟨u, v, hx, hb⟩, u', v', hx', hb'⟩

/-- Section 11, occurrence is determined by bounded inputs: `W` occurs in a completely tokenizable
input exactly when it occurs in one of fewer than `3 (k + 1) (n + 1) 2 ^ n` bytes. -/
theorem occurs_iff_short [Finite σ] :
    A.Occurs W ↔ ∃ u v : List α, A.Complete (u ++ W ++ v) ∧
      (u ++ W ++ v).length <
        3 * (W.length + 1) * (({q | A.Live q}.ncard + 1) * 2 ^ {q | A.Live q}.ncard) := by
  constructor
  · rintro ⟨u, v, hx⟩
    obtain ⟨u', v', hx', -, hlt⟩ := exists_short_gap (g := 0)
      (want := decide (A.Boundary (u ++ W ++ v) (u.length + 0))) (Nat.zero_le _) ⟨u, v, hx, by simp⟩
    exact ⟨u', v', hx', hlt⟩
  · rintro ⟨u, v, hx, -⟩
    exact ⟨u, v, hx⟩

/-- By Lemma 7 the verdict forced is determined by far shorter inputs: over `n` states, gap `g ≤ k`
is forced exactly when it is a boundary at every occurrence of `W` in a completely tokenizable input
of at most `k + 2n` bytes. -/
theorem forced_iff_short_contexts [Finite σ] (hg : g ≤ W.length) :
    A.Forced W g ↔ ∀ u v : List α, A.Complete (u ++ W ++ v) →
      (u ++ W ++ v).length ≤ W.length + 2 * Nat.card σ →
        A.Boundary (u ++ W ++ v) (u.length + g) := by
  refine ⟨fun h u v hx _ ↦ h u v hx, fun h ↦ by_contra fun hn ↦ ?_⟩
  obtain ⟨a, c, hx, hb⟩ := not_forced_iff.1 hn
  obtain ⟨u, v, hx', hb', hle⟩ := exists_short_crossing hg hx hb
  exact hb' (h u v hx' hle)

/-- By Lemma 7 occurrence is determined by far shorter inputs: over `n` states, `W` occurs in a
completely tokenizable input exactly when it occurs in one of at most `k + 2n` bytes. -/
theorem occurs_iff_short_contexts [Finite σ] :
    A.Occurs W ↔
      ∃ u v : List α, A.Complete (u ++ W ++ v) ∧ (u ++ W ++ v).length ≤ W.length + 2 * Nat.card σ :=
  ⟨exists_short_occurrence, fun ⟨u, v, hx, _⟩ ↦ ⟨u, v, hx⟩⟩

end Automaton

end SplitPoints

namespace SplitWindows

namespace Examples

open SplitPoints SplitPoints.Automaton SplitPoints.MarkedGraph SplitWindows.Examples.Sym

/-- Over `{a, ab, b}` with the window `ab`, read on the input `ab` itself. Asked for a set bit at
gap `0` the configuration graph accepts, and asked for a clear bit it does not: a token begins at
the window's first byte. At gap `1` it is the other way around: the token `ab` crosses the gap. At
gap `2` the input ends, which sets the bit. -/
theorem strictOne_config :
    (strictOne.config [a, b] 0 true).AcceptsWord [a, b] ∧
      ¬ (strictOne.config [a, b] 0 false).AcceptsWord [a, b] ∧
      (strictOne.config [a, b] 1 false).AcceptsWord [a, b] ∧
        ¬ (strictOne.config [a, b] 1 true).AcceptsWord [a, b] ∧
      (strictOne.config [a, b] 2 true).AcceptsWord [a, b] ∧
        ¬ (strictOne.config [a, b] 2 false).AcceptsWord [a, b] := by
  have hnil : ∀ u v : List Sym, [a, b] = u ++ [a, b] ++ v → u = [] := fun u v h ↦ by
    have hl := congrArg List.length h
    simp only [List.length_append, List.length_cons, List.length_nil] at hl
    exact List.length_eq_zero_iff.1 (by omega)
  refine ⟨(config_acceptsWord_iff (by simp) (by decide)).2
    ⟨by decide, [], [], rfl, by decide⟩, fun h ↦ ?_,
    (config_acceptsWord_iff (by simp) (by decide)).2
      ⟨by decide, [], [], rfl, by decide⟩, fun h ↦ ?_,
    (config_acceptsWord_iff (by simp) (by decide)).2
      ⟨by decide, [], [], rfl, by decide⟩, fun h ↦ ?_⟩
  · obtain ⟨-, u, v, hxe, hb⟩ := (config_acceptsWord_iff (by simp) (by decide)).1 h
    obtain rfl := hnil u v hxe
    exact absurd (hb.1 (by decide)) (by decide)
  · obtain ⟨-, u, v, hxe, hb⟩ := (config_acceptsWord_iff (by simp) (by decide)).1 h
    obtain rfl := hnil u v hxe
    exact absurd (hb.2 rfl) (by decide)
  · obtain ⟨-, u, v, hxe, hb⟩ := (config_acceptsWord_iff (by simp) (by decide)).1 h
    obtain rfl := hnil u v hxe
    exact absurd (hb.1 (by decide)) (by decide)

end Examples

end SplitWindows
