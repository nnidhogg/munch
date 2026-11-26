module

public import Mathlib.Logic.Relation
public import Mathlib.SetTheory.Cardinal.Finite
public import SplitWindows.GapReduction
public import SplitWindows.Profile
public import SplitWindows.Scan

/-!
# Theorem 13 over two symbols

The hardness constructions of Theorem 13 (A given window) over two symbols: the reductions from
reachability in a directed graph to the questions about a window of one byte.

The file holds the token automaton of the construction with its structural facts, its state count
and its token language, and the equivalences: with the window `1`, a token crosses gap `0` at some
occurrence exactly when a path leads from `s` to `t`, and gap `0` is forced, the pair `(1, 0)`
certified and the pair witnessed exactly when none does; in the second automaton the window `1`
occurs in a completely tokenizable input exactly when a path leads from `s` to `t`. The states
`(v, j)` that reach `(t, 0)` by no word are not live. No complexity class is formalized.

The graph has the vertices `0, …, N - 1`, the paper's `1, …, N` moved down by one, and its edges are
a relation `E`. A path may be empty: a path leads from every vertex to itself.
-/

@[expose] public section

namespace SplitWindows

namespace GivenWindow

open SplitPoints SplitPoints.Automaton Relation

/-- The states of the token automaton over a graph with the vertices `0, …, N - 1`: the root, the
state `Z`, the end state `D`, and a state `P v j` for every vertex `v` and every `j` from `0` to
`N`. The paper numbers the vertices from one, so that its state `(v, j)` is `P (v - 1) j` here: the
counter `j` is `0` or names the vertex `j - 1`. -/
inductive St (N : ℕ) where
  /-- The root `q₀`. -/
  | root
  /-- The state `Z`, reached from the root on `0`. -/
  | Z
  /-- The end state `D`. -/
  | D
  /-- The state `(v, j)`: at the vertex `v`, with `j` bytes `0` read since. -/
  | P (v : Fin N) (j : Fin (N + 1))

variable {N : ℕ} (E : Fin N → Fin N → Prop) (s t : Fin N)

open Classical in
/-- The transition on `1` from a state `(v, j)`: from `(t, 0)` to `D`, and from `(v, j + 1)` to
`(j, 0)` when the graph has an edge from `v` to `j`. -/
noncomputable def stepOne (v : Fin N) : Fin (N + 1) → Option (St N)
  | ⟨0, _⟩ => if v = t then some .D else none
  | ⟨k + 1, h⟩ =>
    if E v ⟨k, Nat.lt_of_succ_lt_succ h⟩ then some (.P ⟨k, Nat.lt_of_succ_lt_succ h⟩ 0) else none

/-- The transitions of the two token automata, `false` for the byte `0` and `true` for the byte `1`.
An absent transition is `none`. With `occ` set, the transition from the root on `1` is removed. -/
noncomputable def step (occ : Bool) : St N → Bool → Option (St N)
  | .root, false => some .Z
  | .root, true => if occ then none else some .D
  | .Z, false => some (.P s 0)
  | .Z, true => none
  | .D, _ => none
  | .P v j, false => if h : (j : ℕ) < N then some (.P v ⟨j + 1, Nat.succ_lt_succ h⟩) else none
  | .P v j, true => stepOne E t v j

/-- The two token automata, with one token kind. Without `occ` the state `D` alone accepts; with
`occ` the state `Z` accepts as well. -/
noncomputable def gen (occ : Bool) : Automaton Bool (St N) Unit where
  step := step E s t occ
  init := .root
  accept
    | .D => some ()
    | .Z => if occ then some () else none
    | .root => none
    | .P _ _ => none

/-- The token automaton of the reduction for crossing, the verdict forced, and the certified and
witnessed pair. -/
noncomputable abbrev aut : Automaton Bool (St N) Unit := gen E s t false

/-- The token automaton of the reduction for occurrence: the transition from the root on `1` is
removed and `Z` accepts as well. -/
noncomputable abbrev autOcc : Automaton Bool (St N) Unit := gen E s t true

variable {E s t} {occ : Bool}

/-! ### The structural facts -/

/-- A transition on `1` from `(v, j)` goes from `(t, 0)` to `D`, or from `(v, k + 1)` to `(k, 0)`
along an edge from `v` to `k`. -/
theorem stepOne_eq_some {v : Fin N} {j : Fin (N + 1)} {q : St N} (h : stepOne E t v j = some q) :
    ((j : ℕ) = 0 ∧ v = t ∧ q = .D) ∨
      ∃ (k : ℕ) (hk : k < N), (j : ℕ) = k + 1 ∧ E v ⟨k, hk⟩ ∧ q = .P ⟨k, hk⟩ 0 := by
  obtain ⟨j, hj⟩ := j
  cases j with
  | zero =>
    by_cases hv : v = t
    · simp only [stepOne, ite_eq_left hv, Option.some.injEq] at h
      exact Or.inl ⟨rfl, hv, h.symm⟩
    · simp [stepOne, hv] at h
  | succ k =>
    by_cases he : E v ⟨k, Nat.lt_of_succ_lt_succ hj⟩
    · simp only [stepOne, ite_eq_left he, Option.some.injEq] at h
      exact Or.inr ⟨k, Nat.lt_of_succ_lt_succ hj, rfl, he, h.symm⟩
    · simp [stepOne, he] at h

/-- Nothing enters the root. -/
theorem step_ne_root {p p' : St N} {c : Bool} (h : (gen E s t occ).step p c = some p') :
    p' ≠ .root := by
  rintro rfl
  cases p with
  | root => cases c <;> cases occ <;> simp [gen, step] at h
  | Z => cases c <;> simp [gen, step] at h
  | D => simp [gen, step] at h
  | P v j =>
    cases c with
    | false =>
      by_cases hj : (j : ℕ) < N <;> simp [gen, step, hj] at h
    | true =>
      rcases stepOne_eq_some (show stepOne E t v j = some .root from h) with
        ⟨-, -, h'⟩ | ⟨k, hk, -, -, h'⟩ <;>
        cases h'

/-- The root does not accept. -/
theorem not_accepting_root : ¬ (gen E s t occ).Accepting .root := by
  rintro ⟨u, hu⟩
  cases hu

/-- In the first automaton `D` alone accepts. -/
theorem accepting_iff {q : St N} : (aut E s t).Accepting q ↔ q = .D := by
  constructor
  · rintro ⟨u, hu⟩
    cases q with
    | D => rfl
    | Z => simp [gen] at hu
    | root => cases hu
    | P v j => cases hu
  · rintro rfl
    exact ⟨(), rfl⟩

/-- In the second automaton `D` and `Z` accept. -/
theorem accepting_occ_iff {q : St N} : (autOcc E s t).Accepting q ↔ q = .D ∨ q = .Z := by
  constructor
  · rintro ⟨u, hu⟩
    cases q with
    | D => exact Or.inl rfl
    | Z => exact Or.inr rfl
    | root => cases hu
    | P v j => cases hu
  · rintro (rfl | rfl) <;> exact ⟨(), rfl⟩

/-- The root is not re-entrant, since no transition targets it. -/
theorem not_reEntrant : ¬ (gen E s t occ).ReEntrant := by
  intro h
  obtain ⟨q, a, -, hstep, -⟩ := reEntrant_iff_incoming.1 h
  exact step_ne_root hstep rfl

/-- The states, sorted by kind. -/
def stEquiv : St N ≃ Fin 3 ⊕ (Fin N × Fin (N + 1)) where
  toFun
    | .root => .inl 0
    | .Z => .inl 1
    | .D => .inl 2
    | .P v j => .inr (v, j)
  invFun
    | .inl 0 => .root
    | .inl 1 => .Z
    | .inl 2 => .D
    | .inr (v, j) => .P v j
  left_inv := by rintro (_ | _ | _ | _) <;> rfl
  right_inv := by
    rintro (j | ⟨v, j⟩)
    · fin_cases j <;> rfl
    · rfl

/-- The states of the token automata over a graph with `N` vertices form a finite type. -/
instance : Finite (St N) := Finite.of_equiv _ stEquiv.symm

/-- The automata have `(N + 1) N + 3` states. -/
theorem card_st : Nat.card (St N) = (N + 1) * N + 3 := by
  rw [Nat.card_congr stEquiv, Nat.card_sum, Nat.card_prod]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [Nat.mul_comm]
  omega

/-! ### Runs -/

/-- No transition leaves `D`. -/
theorem run_D {r : List Bool} {q : St N} (h : (gen E s t occ).run .D r = some q) : r = [] := by
  cases r with
  | nil => rfl
  | cons c r =>
    obtain ⟨q', hq', -⟩ := (run_cons_eq_some _).1 h
    cases hq'

/-- The transitions from a state `(v, j)`: on `0` the counter advances, and on `1` the run follows
an edge or, from `(t, 0)`, ends in `D`. -/
theorem step_P {v : Fin N} {j : Fin (N + 1)} {c : Bool} {q : St N}
    (h : (gen E s t occ).step (.P v j) c = some q) :
    (c = false ∧ ∃ hj : (j : ℕ) < N, q = .P v ⟨j + 1, Nat.succ_lt_succ hj⟩) ∨
      (c = true ∧ (j : ℕ) = 0 ∧ v = t ∧ q = .D) ∨
      (c = true ∧ ∃ (k : ℕ) (hk : k < N), (j : ℕ) = k + 1 ∧ E v ⟨k, hk⟩ ∧ q = .P ⟨k, hk⟩ 0) := by
  cases c with
  | false =>
    by_cases hj : (j : ℕ) < N
    · have h' :
        (if h : (j : ℕ) < N then some (St.P v ⟨j + 1, Nat.succ_lt_succ h⟩) else none) = some q := h
      rw [dite_eq_left hj] at h'
      exact Or.inl ⟨rfl, hj, (Option.some.inj h').symm⟩
    · have h' :
        (if h : (j : ℕ) < N then some (St.P v ⟨j + 1, Nat.succ_lt_succ h⟩) else none) = some q := h
      rw [dite_eq_right hj] at h'
      cases h'
  | true =>
    rcases stepOne_eq_some (show stepOne E t v j = some q from h) with h' | h'
    · exact Or.inr (Or.inl ⟨rfl, h'⟩)
    · exact Or.inr (Or.inr ⟨rfl, h'⟩)

/-- A run between two states `(v, j)` and `(w, k)` follows a path of the graph from `v` to `w`. -/
theorem path_of_run {y : List Bool} {v w : Fin N} {j k : Fin (N + 1)}
    (h : (gen E s t occ).run (.P v j) y = some (.P w k)) : ReflTransGen E v w := by
  induction y generalizing v j with
  | nil =>
    cases Option.some.inj h
    exact .refl
  | cons c y ih =>
    obtain ⟨q, hq, hrun⟩ := (run_cons_eq_some _).1 h
    rcases step_P hq with ⟨-, hj, rfl⟩ | ⟨-, -, -, rfl⟩ | ⟨-, k', hk', -, he, rfl⟩
    · exact ih hrun
    · cases run_D hrun
      cases hrun
    · exact .head he (ih hrun)

/-- From `(v, j)`, the run over `0^n` with `j + n ≤ N` ends in `(v, j + n)`. -/
theorem run_zeros (v : Fin N) (n : ℕ) (j : Fin (N + 1)) (h : j + n ≤ N) :
    (gen E s t occ).run (.P v j) (List.replicate n false) =
      some (.P v ⟨j + n, Nat.lt_succ_of_le h⟩) := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    have hj : (j : ℕ) < N := by omega
    have hstep : (gen E s t occ).step (.P v j) false =
      some (.P v ⟨j + 1, Nat.succ_lt_succ hj⟩) := by
      change (if h : (j : ℕ) < N then some (St.P v ⟨j + 1, Nat.succ_lt_succ h⟩) else none) = _
      rw [dite_eq_left hj]
    rw [List.replicate_succ, run_cons, hstep, Option.bind_some,
      ih ⟨j + 1, Nat.succ_lt_succ hj⟩ (by simp; omega)]
    simp only [Option.some.injEq, St.P.injEq, Fin.mk.injEq, true_and]
    omega

/-- An edge from `v` to `w` is followed by the word `0^(w+1) 1`. -/
theorem run_edge {v w : Fin N} (h : E v w) :
    (gen E s t occ).run (.P v 0) (List.replicate (w + 1) false ++ [true]) = some (.P w 0) := by
  have hz := run_zeros (E := E) (s := s) (t := t) (occ := occ) v (w + 1) 0 (by simp)
  rw [run_append, hz, Option.bind_some, run_cons]
  have hstep : (gen E s t occ).step
      (.P v ⟨(0 : Fin (N + 1)) + (w + 1), Nat.lt_succ_of_le (by simp)⟩) true =
      some (.P w 0) := by
    have h0 : (⟨(0 : Fin (N + 1)) + ((w : ℕ) + 1), Nat.lt_succ_of_le (by simp)⟩ : Fin (N + 1)) =
        ⟨(w : ℕ) + 1, Nat.succ_lt_succ w.2⟩ := by simp
    rw [h0]
    change stepOne E t v ⟨(w : ℕ) + 1, Nat.succ_lt_succ w.2⟩ = _
    simp only [stepOne]
    rw [ite_eq_left h]
  rw [hstep]
  rfl

/-- A path of the graph from `v` to `w` gives a word that leads from `(v, 0)` to `(w, 0)`. -/
theorem run_of_path {v w : Fin N} (h : ReflTransGen E v w) :
    ∃ y, (gen E s t occ).run (.P v 0) y = some (.P w 0) := by
  induction h with
  | refl => exact ⟨[], rfl⟩
  | tail _ he ih =>
    obtain ⟨y, hy⟩ := ih
    exact ⟨y ++ (List.replicate (_ + 1) false ++ [true]),
      (run_append_eq_some _).2 ⟨_, hy, run_edge he⟩⟩

/-- A word leads from `(s, 0)` to `(t, 0)` exactly when a path of the graph leads from `s` to `t`.
-/
theorem exists_run_iff :
    (∃ y, (gen E s t occ).run (.P s 0) y = some (.P t 0)) ↔ ReflTransGen E s t :=
  ⟨fun ⟨_, hy⟩ ↦ path_of_run hy, run_of_path⟩

/-- A run from a state `(v, j)` ends in a state `(w, k)`, or it ends in `D` on a last byte `1` read
from `(t, 0)`. -/
theorem run_P {r : List Bool} {v : Fin N} {j : Fin (N + 1)} {q : St N}
    (h : (gen E s t occ).run (.P v j) r = some q) :
    (∃ w k, q = .P w k) ∨
      (q = .D ∧ ∃ y, r = y ++ [true] ∧ (gen E s t occ).run (.P v j) y = some (.P t 0)) := by
  induction r generalizing v j with
  | nil =>
    cases Option.some.inj h
    exact Or.inl ⟨v, j, rfl⟩
  | cons c r ih =>
    obtain ⟨q', hq', hrun⟩ := (run_cons_eq_some _).1 h
    have key : ∀ (w : Fin N) (k : Fin (N + 1)), q' = .P w k →
        (∃ w k, q = .P w k) ∨
          (q = .D ∧ ∃ y, c :: r = y ++ [true] ∧
            (gen E s t occ).run (.P v j) y = some (.P t 0)) := by
      rintro w k rfl
      rcases ih hrun with h1 | ⟨rfl, y, rfl, hy⟩
      · exact Or.inl h1
      · exact Or.inr ⟨rfl, c :: y, rfl, (run_cons_eq_some _).2 ⟨_, hq', hy⟩⟩
    rcases step_P hq' with ⟨-, hj, hq⟩ | ⟨rfl, hj, rfl, rfl⟩ | ⟨-, k', hk', -, -, hq⟩
    · exact key _ _ hq
    · cases run_D hrun
      cases Option.some.inj hrun
      refine Or.inr ⟨rfl, [], rfl, ?_⟩
      have : j = 0 := Fin.ext hj
      rw [this]
      rfl
    · exact key _ _ hq

/-! ### The token language -/

/-- The word `00 y 1`. -/
def long (y : List Bool) : List Bool := false :: false :: (y ++ [true])

/-- The word `00 y 1` has `|y| + 3` bytes. -/
@[simp] theorem length_long (y : List Bool) : (long y).length = y.length + 3 := by
  simp [long]

/-- When `y` leads from `(s, 0)` to `(t, 0)`, the run from the root over `00 y 1` ends in `D`. -/
theorem run_long {y : List Bool} (h : (gen E s t occ).run (.P s 0) y = some (.P t 0)) :
    (gen E s t occ).run .root (long y) = some .D := by
  refine (run_cons_eq_some _).2
    ⟨.Z, rfl, (run_cons_eq_some _).2 ⟨.P s 0, rfl, (run_append_eq_some _).2 ⟨_, h, ?_⟩⟩⟩
  refine (run_cons_eq_some _).2 ⟨.D, ?_, rfl⟩
  change stepOne E t t 0 = _
  have : (0 : Fin (N + 1)) = ⟨0, Nat.succ_pos N⟩ := rfl
  rw [this]
  simp [stepOne]

/-- When `y` leads from `(s, 0)` to `(t, 0)`, the word `00 y 1` is a word of the token language. -/
theorem word_long {y : List Bool} (h : (gen E s t occ).run (.P s 0) y = some (.P t 0)) :
    (gen E s t occ).Word (long y) :=
  ⟨by simp [long], .D, run_long h, (), rfl⟩

/-- The runs from the root that go past `Z`. -/
theorem run_root_long {r : List Bool} {q : St N}
    (h : (gen E s t occ).run .root (false :: false :: r) = some q) :
    (∃ w k, q = .P w k) ∨
      (q = .D ∧ ∃ y, r = y ++ [true] ∧ (gen E s t occ).run (.P s 0) y = some (.P t 0)) := by
  obtain ⟨q₁, hq₁, h₁⟩ := (run_cons_eq_some _).1 h
  cases Option.some.inj hq₁
  obtain ⟨q₂, hq₂, h₂⟩ := (run_cons_eq_some _).1 h₁
  cases Option.some.inj hq₂
  exact run_P h₂

/-- The tokens of the first automaton are `1` and the words `00 y 1` for `y` leading from `(s, 0)`
to `(t, 0)`. -/
theorem word_iff {f : List Bool} :
    (aut E s t).Word f ↔
      f = [true] ∨ ∃ y, f = long y ∧ (aut E s t).run (.P s 0) y = some (.P t 0) := by
  constructor
  · rintro ⟨hne, q, hq, hacc⟩
    rw [accepting_iff] at hacc
    subst hacc
    match f, hne, hq with
    | [true], _, _ => exact Or.inl rfl
    | true :: c :: r, _, hq =>
      obtain ⟨q₁, hq₁, h₁⟩ := (run_cons_eq_some _).1 hq
      cases Option.some.inj hq₁
      cases run_D h₁
    | [false], _, hq => cases Option.some.inj hq
    | false :: true :: r, _, hq =>
      obtain ⟨q₁, hq₁, h₁⟩ := (run_cons_eq_some _).1 hq
      cases Option.some.inj hq₁
      obtain ⟨q₂, hq₂, -⟩ := (run_cons_eq_some _).1 h₁
      cases hq₂
    | false :: false :: r, _, hq =>
      rcases run_root_long hq with ⟨w, k, h'⟩ | ⟨-, y, rfl, hy⟩
      · cases h'
      · exact Or.inr ⟨y, rfl, hy⟩
  · rintro (rfl | ⟨y, rfl, hy⟩)
    · exact ⟨by simp, .D, rfl, (), rfl⟩
    · exact word_long hy

/-- The tokens of the second automaton are `0` and the words `00 y 1` for `y` leading from `(s, 0)`
to `(t, 0)`. -/
theorem word_occ_iff {f : List Bool} :
    (autOcc E s t).Word f ↔
      f = [false] ∨ ∃ y, f = long y ∧ (autOcc E s t).run (.P s 0) y = some (.P t 0) := by
  constructor
  · rintro ⟨hne, q, hq, hacc⟩
    rw [accepting_occ_iff] at hacc
    match f, hne, hq with
    | true :: r, _, hq =>
      obtain ⟨q₁, hq₁, -⟩ := (run_cons_eq_some _).1 hq
      cases hq₁
    | [false], _, _ => exact Or.inl rfl
    | false :: true :: r, _, hq =>
      obtain ⟨q₁, hq₁, h₁⟩ := (run_cons_eq_some _).1 hq
      cases Option.some.inj hq₁
      obtain ⟨q₂, hq₂, -⟩ := (run_cons_eq_some _).1 h₁
      cases hq₂
    | false :: false :: r, _, hq =>
      rcases run_root_long hq with ⟨w, k, rfl⟩ | ⟨-, y, rfl, hy⟩
      · rcases hacc with h' | h' <;> cases h'
      · exact Or.inr ⟨y, rfl, hy⟩
  · rintro (rfl | ⟨y, rfl, hy⟩)
    · exact ⟨by simp, .Z, rfl, (), rfl⟩
    · exact word_long hy

/-- A token other than the single byte exists exactly when a path leads from `s` to `t`. -/
theorem exists_long_iff : (∃ y, (gen E s t occ).Word (long y)) ↔ ReflTransGen E s t := by
  constructor
  · rintro ⟨y, -, q, hq, hacc⟩
    rcases run_root_long hq with ⟨w, k, rfl⟩ | ⟨-, y', -, hy'⟩
    · obtain ⟨u, hu⟩ := hacc
      cases hu
    · exact path_of_run hy'
  · intro h
    obtain ⟨y, hy⟩ := run_of_path (s := s) (t := t) (occ := occ) h
    exact ⟨y, word_long hy⟩

/-! ### The window `1` in the first automaton -/

/-- The window `1` occurs: the input `1` is a token. -/
theorem occurs_one : (aut E s t).Occurs [true] :=
  ⟨[], [], (word_iff.2 (Or.inl rfl)).complete⟩

/-- A token crosses gap `0` at some occurrence of `1` in a completely tokenizable input exactly when
a path leads from `s` to `t`. -/
theorem exists_crossing_iff :
    (∃ u v : List Bool, (aut E s t).Complete (u ++ [true] ++ v) ∧
        ¬ (aut E s t).Boundary (u ++ [true] ++ v) (u.length + 0)) ↔ ReflTransGen E s t := by
  constructor
  · rintro ⟨u, v, hx, hnb⟩
    rw [List.append_assoc, List.singleton_append] at hx hnb
    obtain ⟨u₁, u₂, v₁, v₂, -, rfl, rfl, hb, -, -, hw⟩ := hx.exists_token_at
    rcases word_iff.1 hw with h | ⟨y, -, hy⟩
    · have hu₂ : u₂ = [] := by
        cases u₂ with
        | nil => rfl
        | cons c r => simp at h
      subst hu₂
      rw [List.append_nil] at hb hnb
      exact (hnb hb).elim
    · exact path_of_run hy
  · intro h
    obtain ⟨y, hy⟩ := run_of_path (s := s) (t := t) (occ := false) h
    have hw := word_long hy
    have e : false :: false :: y ++ [true] ++ [] = long y := by simp [long]
    refine ⟨false :: false :: y, [], e ▸ hw.complete, ?_⟩
    rw [e]
    exact hw.not_boundary (by simp) (by simp)

/-- Gap `0` of the window `1` is forced exactly when no path leads from `s` to `t`. -/
theorem forced_iff : (aut E s t).Forced [true] 0 ↔ ¬ ReflTransGen E s t := by
  rw [← exists_crossing_iff]
  constructor
  · rintro hf ⟨u, v, hx, hnb⟩
    exact hnb (hf u v hx)
  · intro hno u v hx
    by_contra hnb
    exact hno ⟨u, v, hx, hnb⟩

/-- The pair `(1, 0)` is a certified split window exactly when no path leads from `s` to `t`. -/
theorem certifiedWindow_iff : (aut E s t).CertifiedWindow [true] 0 ↔ ¬ ReflTransGen E s t := by
  rw [certifiedWindow_singleton_iff, forced_iff]

/-- The pair `(1, 0)` is a witnessed split window exactly when no path leads from `s` to `t`. -/
theorem witnessed_iff : (aut E s t).Witnessed [true] 0 ↔ ¬ ReflTransGen E s t := by
  rw [Witnessed, certifiedWindow_iff]
  exact and_iff_left occurs_one

/-! ### The window `1` in the second automaton -/

/-- In the second automaton the window `1` occurs in a completely tokenizable input exactly when a
path leads from `s` to `t`. -/
theorem occurs_occ_iff : (autOcc E s t).Occurs [true] ↔ ReflTransGen E s t := by
  constructor
  · rintro ⟨u, v, hx⟩
    rw [List.append_assoc, List.singleton_append] at hx
    obtain ⟨u₁, u₂, v₁, v₂, -, rfl, rfl, -, -, -, hw⟩ := hx.exists_token_at
    rcases word_occ_iff.1 hw with h | ⟨y, -, hy⟩
    · cases u₂ with
      | nil => simp at h
      | cons c r => simp at h
    · exact path_of_run hy
  · intro h
    obtain ⟨y, hy⟩ := run_of_path (s := s) (t := t) (occ := true) h
    have e : false :: false :: y ++ [true] ++ [] = long y := by simp [long]
    exact ⟨false :: false :: y, [], e ▸ (word_long hy).complete⟩

/-- On the input `00 y 1` the scan of the second automaton emits the long token, although its first
byte is a token too. -/
theorem tok_occ_long {y : List Bool} (h : (autOcc E s t).run (.P s 0) y = some (.P t 0)) :
    (autOcc E s t).tok (long y) = [((), y.length + 3)] := by
  obtain ⟨u, hl⟩ := (word_long h).longestMatch
  rw [tok_of_longestMatch hl, List.drop_length, tok_nil, length_long]

/-! ### A graph with a path and a graph with none -/

/-- The graph on two vertices with the single edge from `0` to `1`. -/
def OneEdge : Fin 2 → Fin 2 → Prop := fun v w ↦ v = 0 ∧ w = 1

/-- The graph with the single edge from `0` to `1` has a path from `0` to `1`. -/
theorem oneEdge_path : ReflTransGen OneEdge 0 1 := .single ⟨rfl, rfl⟩

/-- The graph with the single edge from `0` to `1` has no path from `1` to `0`. -/
theorem oneEdge_no_path : ¬ ReflTransGen OneEdge 1 0 := by
  intro h
  rcases ReflTransGen.cases_head h with h | ⟨w, ⟨h, -⟩, -⟩
  · exact absurd h (by decide)
  · exact absurd h (by decide)

/-- From `0` to `1` in the graph with one edge a path leads: a token crosses gap `0` at an
occurrence of `1`, the gap is not forced, and the pair is neither certified nor witnessed, while in
the second automaton `1` occurs. -/
theorem oneEdge_forward :
    (∃ u v : List Bool, (aut OneEdge 0 1).Complete (u ++ [true] ++ v) ∧
        ¬ (aut OneEdge 0 1).Boundary (u ++ [true] ++ v) (u.length + 0)) ∧
      ¬ (aut OneEdge 0 1).Forced [true] 0 ∧ ¬ (aut OneEdge 0 1).CertifiedWindow [true] 0 ∧
      ¬ (aut OneEdge 0 1).Witnessed [true] 0 ∧ (autOcc OneEdge 0 1).Occurs [true] :=
  ⟨exists_crossing_iff.2 oneEdge_path, fun h ↦ forced_iff.1 h oneEdge_path,
    fun h ↦ certifiedWindow_iff.1 h oneEdge_path, fun h ↦ witnessed_iff.1 h oneEdge_path,
    occurs_occ_iff.2 oneEdge_path⟩

/-- From `1` to `0` no path leads: gap `0` is forced and the pair is certified and witnessed, while
in the second automaton `1` does not occur. -/
theorem oneEdge_backward :
    (aut OneEdge 1 0).Forced [true] 0 ∧ (aut OneEdge 1 0).CertifiedWindow [true] 0 ∧
      (aut OneEdge 1 0).Witnessed [true] 0 ∧ ¬ (autOcc OneEdge 1 0).Occurs [true] :=
  ⟨forced_iff.2 oneEdge_no_path, certifiedWindow_iff.2 oneEdge_no_path,
    witnessed_iff.2 oneEdge_no_path,
    fun h ↦ oneEdge_no_path (occurs_occ_iff.1 h)⟩

/-! ### The states that are not live -/

/-- In both automata a state `(v, j)` is live exactly when it is reachable and some word leads it to
`(t, 0)`: the reductions do not make every state live. -/
theorem live_P_iff {v : Fin N} {j : Fin (N + 1)} :
    (gen E s t occ).Live (.P v j) ↔
      (∃ u, (gen E s t occ).run .root u = some (.P v j)) ∧
        ∃ y, (gen E s t occ).run (.P v j) y = some (.P t 0) := by
  constructor
  · rintro ⟨hr, r, q, hrun, hacc⟩
    refine ⟨hr, ?_⟩
    rcases run_P hrun with ⟨w, k, rfl⟩ | ⟨-, y, -, hy⟩
    · obtain ⟨u, hu⟩ := hacc
      cases hu
    · exact ⟨y, hy⟩
  · rintro ⟨hr, y, hy⟩
    refine ⟨hr, y ++ [true], .D,
      (run_append_eq_some _).2 ⟨_, hy, (run_cons_eq_some _).2 ⟨.D, ?_, rfl⟩⟩, (), rfl⟩
    change stepOne E t t 0 = _
    have : (0 : Fin (N + 1)) = ⟨0, Nat.succ_pos N⟩ := rfl
    rw [this]
    simp [stepOne]

/-- A state `(v, j)` from whose vertex no path leads to `t` is not live. -/
theorem not_live_P {v : Fin N} {j : Fin (N + 1)} (h : ¬ ReflTransGen E v t) :
    ¬ (gen E s t occ).Live (.P v j) :=
  fun hl ↦ by
    obtain ⟨y, hy⟩ := (live_P_iff.1 hl).2
    exact h (path_of_run hy)

/-- In the graph with one edge, asked for a path from `1` to `0`, the state `(1, 0)` is reached on
`00` and is not live, in both automata. -/
theorem oneEdge_not_live (occ : Bool) :
    (gen OneEdge 1 0 occ).run .root [false, false] = some (.P 1 0) ∧
      ¬ (gen OneEdge 1 0 occ).Live (.P 1 0) :=
  ⟨rfl, not_live_P oneEdge_no_path⟩

end GivenWindow

end SplitWindows
