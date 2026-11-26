module

public import SplitWindows.GivenWindow

/-!
# Theorem 13 over live automata

The hardness construction of Theorem 13 (A given window) over automata whose states are all live:
the reduction from reachability in a directed graph to the two questions about a pair, over seven
symbols and a window of two bytes.

The file holds the token automaton of the construction with its structural facts, the proof that
every one of its states is live, whatever the graph is, and the equivalence: with the window `ac`,
the pair `(ac, 0)` is a certified split window, and a witnessed one, exactly when no path leads from
`s` to `t`. No complexity class is formalized.

The graph has the vertices `0, …, N - 1`, the paper's `1, …, N` moved down by one, and its edges are
a relation `E`. A path may be empty: a path leads from every vertex to itself.
-/

@[expose] public section

namespace SplitWindows

namespace GivenWindowLive

open SplitPoints SplitPoints.Automaton Relation

/-- The seven symbols of the token automaton. -/
inductive Sym where
  /-- The symbol `0`. -/
  | zero
  /-- The symbol `1`. -/
  | one
  /-- The symbol `a`. -/
  | a
  /-- The symbol `c`. -/
  | c
  /-- The symbol `e`. -/
  | e
  /-- The symbol `#`. -/
  | hash
  /-- The symbol `!`. -/
  | bang
  deriving DecidableEq

/-- The symbols, numbered. -/
def symEquiv : Sym ≃ Fin 7 where
  toFun
    | .zero => 0
    | .one => 1
    | .a => 2
    | .c => 3
    | .e => 4
    | .hash => 5
    | .bang => 6
  invFun
    | 0 => .zero
    | 1 => .one
    | 2 => .a
    | 3 => .c
    | 4 => .e
    | 5 => .hash
    | 6 => .bang
  left_inv := by rintro (_ | _ | _ | _ | _ | _ | _) <;> rfl
  right_inv := by
    intro i
    fin_cases i <;> rfl

/-- There are seven symbols. -/
theorem card_sym : Nat.card Sym = 7 := by
  rw [Nat.card_congr symEquiv, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The states of the token automaton over a graph with the vertices `0, …, N - 1`: the root, the
end state `D`, the states `A`, `R` and `R'`, a state `Ev v` for every vertex `v`, and a state
`P v j` for every vertex `v` and every `j` below `N`. The paper numbers the vertices and the
counters from one, so that its `E_v` is `Ev (v - 1)` here and its state `(v, j)` is
`P (v - 1) (j - 1)`: the counter of `P v j` names the vertex `j`. -/
inductive St (N : ℕ) where
  /-- The root `q₀`. -/
  | root
  /-- The end state `D`. -/
  | D
  /-- The state `A`, reached from the root on `a`. -/
  | A
  /-- The state `R`, reached on `ac`. -/
  | R
  /-- The state `R'`, reached from `R` on `#`. -/
  | R'
  /-- The state `E_v` of the chain that leads to the vertex `v`. -/
  | Ev (v : Fin N)
  /-- The state `(v, j)`: at the vertex `v`, with `j` bytes `0` read since. -/
  | P (v : Fin N) (j : Fin N)

variable {N : ℕ} (E : Fin N → Fin N → Prop) (s t : Fin N)

open Classical in
/-- The transitions of the token automaton. An absent transition is `none`. -/
noncomputable def step : St N → Sym → Option (St N)
  | .root, .a => some .A
  | .root, .c => some (.P s ⟨0, s.pos⟩)
  | .root, .e => some (.Ev ⟨0, s.pos⟩)
  | .A, .c => some .R
  | .R, .zero => some .R
  | .R, .one => some .R
  | .R, .bang => some .D
  | .R, .hash => some .R'
  | .R', .bang => some .D
  | .Ev v, .zero => if h : (v : ℕ) + 1 < N then some (.Ev ⟨v + 1, h⟩) else none
  | .Ev v, .one => some (.P v ⟨0, v.pos⟩)
  | .P v j, .zero => if h : (j : ℕ) + 1 < N then some (.P v ⟨j + 1, h⟩) else none
  | .P v j, .one => if E v j then some (.P j ⟨0, v.pos⟩) else none
  | .P v j, .hash => if v = t ∧ (j : ℕ) = 0 then some .D else none
  | .P _ _, .bang => some .D
  | _, _ => none

/-- The token automaton, with one token kind. The accepting states are `A` and `D`. -/
noncomputable def aut : Automaton Sym (St N) Unit where
  step := step E s t
  init := .root
  accept
    | .A => some ()
    | .D => some ()
    | _ => none

variable {E s t}

/-! ### The structural facts -/

open Classical in
/-- The transitions from a state `(v, j)`: on `0` the counter advances, on `1` the run follows an
edge, on `#` the state `(t, 0)` leads to `D`, and on `!` every such state does. -/
theorem step_P {v j : Fin N} {b : Sym} {q : St N} (h : (aut E s t).step (.P v j) b = some q) :
    (b = .zero ∧ ∃ hj : (j : ℕ) + 1 < N, q = .P v ⟨j + 1, hj⟩) ∨
      (b = .one ∧ E v j ∧ q = .P j ⟨0, v.pos⟩) ∨
      (b = .hash ∧ v = t ∧ (j : ℕ) = 0 ∧ q = .D) ∨ (b = .bang ∧ q = .D) := by
  cases b with
  | zero =>
    have h' : (if h : (j : ℕ) + 1 < N then some (St.P v ⟨j + 1, h⟩) else none) = some q := h
    by_cases hj : (j : ℕ) + 1 < N
    · rw [dite_eq_left hj] at h'
      exact Or.inl ⟨rfl, hj, (Option.some.inj h').symm⟩
    · rw [dite_eq_right hj] at h'
      cases h'
  | one =>
    have h' : (if E v j then some (St.P j ⟨0, v.pos⟩) else none) = some q := h
    by_cases he : E v j
    · rw [ite_eq_left he] at h'
      exact Or.inr (Or.inl ⟨rfl, he, (Option.some.inj h').symm⟩)
    · rw [ite_eq_right he] at h'
      cases h'
  | hash =>
    have h' : (if v = t ∧ (j : ℕ) = 0 then some St.D else none) = some q := h
    by_cases he : v = t ∧ (j : ℕ) = 0
    · rw [ite_eq_left he] at h'
      exact Or.inr (Or.inr (Or.inl ⟨rfl, he.1, he.2, (Option.some.inj h').symm⟩))
    · rw [ite_eq_right he] at h'
      cases h'
  | bang => exact Or.inr (Or.inr (Or.inr ⟨rfl, (Option.some.inj h).symm⟩))
  | a => cases h
  | c => cases h
  | e => cases h

/-- The transitions from a state `E_v`. -/
theorem step_Ev {v : Fin N} {b : Sym} {q : St N} (h : (aut E s t).step (.Ev v) b = some q) :
    (b = .zero ∧ ∃ hv : (v : ℕ) + 1 < N, q = .Ev ⟨v + 1, hv⟩) ∨
      (b = .one ∧ q = .P v ⟨0, v.pos⟩) := by
  cases b with
  | zero =>
    have h' : (if h : (v : ℕ) + 1 < N then some (St.Ev ⟨v + 1, h⟩) else none) = some q := h
    by_cases hv : (v : ℕ) + 1 < N
    · rw [dite_eq_left hv] at h'
      exact Or.inl ⟨rfl, hv, (Option.some.inj h').symm⟩
    · rw [dite_eq_right hv] at h'
      cases h'
  | one => exact Or.inr ⟨rfl, (Option.some.inj h).symm⟩
  | hash => cases h
  | bang => cases h
  | a => cases h
  | c => cases h
  | e => cases h

/-- Nothing enters the root. -/
theorem step_ne_root {p p' : St N} {b : Sym} (h : (aut E s t).step p b = some p') : p' ≠ .root := by
  rintro rfl
  cases p with
  | P v j => rcases step_P h with ⟨-, _, h'⟩ | ⟨-, -, h'⟩ | ⟨-, -, -, h'⟩ | ⟨-, h'⟩ <;> cases h'
  | Ev v => rcases step_Ev h with ⟨-, _, h'⟩ | ⟨-, h'⟩ <;> cases h'
  | root => cases b <;> cases h
  | D => cases b <;> cases h
  | A => cases b <;> cases h
  | R => cases b <;> cases h
  | R' => cases b <;> cases h

/-- The root does not accept. -/
theorem not_accepting_root : ¬ (aut E s t).Accepting .root := by
  rintro ⟨u, hu⟩
  cases hu

/-- The accepting states are `A` and `D`. -/
theorem accepting_iff {q : St N} : (aut E s t).Accepting q ↔ q = .A ∨ q = .D := by
  constructor
  · rintro ⟨u, hu⟩
    cases q with
    | A => exact Or.inl rfl
    | D => exact Or.inr rfl
    | root => cases hu
    | R => cases hu
    | R' => cases hu
    | Ev v => cases hu
    | P v j => cases hu
  · rintro (rfl | rfl) <;> exact ⟨(), rfl⟩

/-- The root is not re-entrant, since no transition targets it. -/
theorem not_reEntrant : ¬ (aut E s t).ReEntrant := by
  intro h
  obtain ⟨q, b, -, hstep, -⟩ := reEntrant_iff_incoming.1 h
  exact step_ne_root hstep rfl

/-! ### Every state is live -/

/-- From `E_v`, the run over `0^n` with `v + n < N` ends in `E_(v+n)`. -/
theorem run_Ev_zeros (v : Fin N) (n : ℕ) (h : v + n < N) :
    (aut E s t).run (.Ev v) (List.replicate n .zero) = some (.Ev ⟨v + n, h⟩) := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    have hv : (v : ℕ) + 1 < N := by omega
    have hstep : (aut E s t).step (.Ev v) .zero = some (.Ev ⟨v + 1, hv⟩) := by
      change (if h : (v : ℕ) + 1 < N then some (St.Ev ⟨v + 1, h⟩) else none) = _
      rw [dite_eq_left hv]
    rw [List.replicate_succ, run_cons, hstep, Option.bind_some, ih ⟨v + 1, hv⟩ (by simp; omega)]
    simp only [Option.some.injEq, St.Ev.injEq, Fin.mk.injEq]
    omega

/-- From `(v, j)`, the run over `0^n` with `j + n < N` ends in `(v, j + n)`. -/
theorem run_P_zeros (v j : Fin N) (n : ℕ) (h : j + n < N) :
    (aut E s t).run (.P v j) (List.replicate n .zero) = some (.P v ⟨j + n, h⟩) := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    have hj : (j : ℕ) + 1 < N := by omega
    have hstep : (aut E s t).step (.P v j) .zero = some (.P v ⟨j + 1, hj⟩) := by
      change (if h : (j : ℕ) + 1 < N then some (St.P v ⟨j + 1, h⟩) else none) = _
      rw [dite_eq_left hj]
    rw [List.replicate_succ, run_cons, hstep, Option.bind_some, ih ⟨j + 1, hj⟩ (by simp; omega)]
    simp only [Option.some.injEq, St.P.injEq, Fin.mk.injEq, true_and]
    omega

/-- The state `E_v` is reached on `e 0^v`. -/
theorem run_root_Ev (v : Fin N) :
    (aut E s t).run .root (.e :: List.replicate v .zero) = some (.Ev v) := by
  refine (run_cons_eq_some _).2 ⟨.Ev ⟨0, s.pos⟩, rfl, ?_⟩
  rw [run_Ev_zeros ⟨0, s.pos⟩ v (by simp)]
  simp

/-- The state `(v, j)` is reached on `e 0^v 1 0^j`. -/
theorem run_root_P (v j : Fin N) :
    (aut E s t).run .root
      (.e :: List.replicate v .zero ++ .one :: List.replicate j .zero) = some (.P v j) := by
  refine (run_append_eq_some _).2
    ⟨_, run_root_Ev v, (run_cons_eq_some _).2 ⟨.P v ⟨0, v.pos⟩, rfl, ?_⟩⟩
  rw [run_P_zeros v ⟨0, v.pos⟩ j (by simp)]
  simp

/-- Every state is live, whatever the graph is: every state is reached from the root, through the
states `E_v` for the states `(v, j)`, and every state other than `D` leads to `D`. -/
theorem live_all (q : St N) : (aut E s t).Live q := by
  have hD : (aut E s t).Accepting .D := ⟨(), rfl⟩
  cases q with
  | root => exact ⟨⟨[], rfl⟩, [.a], .A, rfl, (), rfl⟩
  | D => exact ⟨⟨[.a, .c, .bang], rfl⟩, hD.coAcc⟩
  | A => exact ⟨⟨[.a], rfl⟩, [], .A, rfl, (), rfl⟩
  | R => exact ⟨⟨[.a, .c], rfl⟩, [.bang], .D, rfl, hD⟩
  | R' => exact ⟨⟨[.a, .c, .hash], rfl⟩, [.bang], .D, rfl, hD⟩
  | Ev v => exact ⟨⟨_, run_root_Ev v⟩, [.one, .bang], .D, rfl, hD⟩
  | P v j => exact ⟨⟨_, run_root_P v j⟩, [.bang], .D, rfl, hD⟩

/-! ### Runs -/

/-- No transition leaves `D`. -/
theorem run_D {r : List Sym} {q : St N} (h : (aut E s t).run .D r = some q) : r = [] := by
  cases r with
  | nil => rfl
  | cons b r =>
    obtain ⟨q', hq', -⟩ := (run_cons_eq_some _).1 h
    cases b <;> cases hq'

/-- A word over `0` and `1`. -/
def Binary (y : List Sym) : Prop := ∀ b ∈ y, b = Sym.zero ∨ b = Sym.one

/-- The empty word is a word over `0` and `1`. -/
theorem binary_nil : Binary [] := fun _ h ↦ absurd h List.not_mem_nil

/-- A word over `0` and `1` with `0` or `1` put in front is a word over `0` and `1`. -/
theorem Binary.cons {b : Sym} {y : List Sym} (hc : b = .zero ∨ b = .one) (hy : Binary y) :
    Binary (b :: y) := by
  intro d hd
  rcases List.mem_cons.1 hd with rfl | hd
  · exact hc
  · exact hy d hd

/-- The concatenation of two words over `0` and `1` is a word over `0` and `1`. -/
theorem Binary.append {y z : List Sym} (hy : Binary y) (hz : Binary z) : Binary (y ++ z) := by
  intro d hd
  rcases List.mem_append.1 hd with hd | hd
  · exact hy d hd
  · exact hz d hd

/-- The words `0 1` are binary and the word `!` is not: the definition separates words. -/
theorem binary_example : Binary [.zero, .one] ∧ ¬ Binary [.bang] :=
  ⟨by simp [Binary], fun h ↦ by simpa using h .bang (by simp)⟩

/-- A run from a state `(v, j)` reads a binary word along a path of the graph and ends in a state
`(w, k)`, or it ends in `D` on a last byte `!`, or on a last byte `#` read from `(t, 0)`. -/
theorem run_P {r : List Sym} {v j : Fin N} {q : St N} (h : (aut E s t).run (.P v j) r = some q) :
    (∃ w k, q = .P w k ∧ ReflTransGen E v w ∧ Binary r) ∨
      (q = .D ∧ ∃ y, Binary y ∧ (r = y ++ [.bang] ∨ (r = y ++ [.hash] ∧ ReflTransGen E v t))) := by
  induction r generalizing v j with
  | nil =>
    cases Option.some.inj h
    exact Or.inl ⟨v, j, rfl, .refl, binary_nil⟩
  | cons b r ih =>
    obtain ⟨q', hq', hrun⟩ := (run_cons_eq_some _).1 h
    rcases step_P hq' with ⟨rfl, hj, rfl⟩ | ⟨rfl, he, rfl⟩ | ⟨rfl, rfl, -, rfl⟩ | ⟨rfl, rfl⟩
    · rcases ih hrun with ⟨w, k, rfl, hp, hb⟩ | ⟨rfl, y, hy, rfl | ⟨rfl, hp⟩⟩
      · exact Or.inl ⟨w, k, rfl, hp, hb.cons (Or.inl rfl)⟩
      · exact Or.inr ⟨rfl, .zero :: y, hy.cons (Or.inl rfl), Or.inl rfl⟩
      · exact Or.inr ⟨rfl, .zero :: y, hy.cons (Or.inl rfl), Or.inr ⟨rfl, hp⟩⟩
    · rcases ih hrun with ⟨w, k, rfl, hp, hb⟩ | ⟨rfl, y, hy, rfl | ⟨rfl, hp⟩⟩
      · exact Or.inl ⟨w, k, rfl, .head he hp, hb.cons (Or.inr rfl)⟩
      · exact Or.inr ⟨rfl, .one :: y, hy.cons (Or.inr rfl), Or.inl rfl⟩
      · exact Or.inr ⟨rfl, .one :: y, hy.cons (Or.inr rfl), Or.inr ⟨rfl, .head he hp⟩⟩
    · cases run_D hrun
      cases Option.some.inj hrun
      exact Or.inr ⟨rfl, [], binary_nil, Or.inr ⟨rfl, .refl⟩⟩
    · cases run_D hrun
      cases Option.some.inj hrun
      exact Or.inr ⟨rfl, [], binary_nil, Or.inl rfl⟩

open Classical in
/-- An edge from `v` to `w` is followed by the word `0^w 1`. -/
theorem run_edge {v w : Fin N} (h : E v w) :
    (aut E s t).run (.P v ⟨0, v.pos⟩)
      (List.replicate w .zero ++ [.one]) = some (.P w ⟨0, w.pos⟩) := by
  refine (run_append_eq_some _).2
    ⟨_, run_P_zeros v ⟨0, v.pos⟩ w (by simp), (run_cons_eq_some _).2 ⟨_, ?_, rfl⟩⟩
  have h0 : (⟨(⟨0, v.pos⟩ : Fin N) + (w : ℕ), by simp⟩ : Fin N) = w := by simp
  rw [h0]
  change (if E v w then some (St.P w ⟨0, v.pos⟩) else none) = _
  rw [ite_eq_left h]

/-- A path of the graph from `v` to `w` gives a binary word that leads from `(v, 0)` to `(w, 0)`. -/
theorem run_of_path {v w : Fin N} (h : ReflTransGen E v w) :
    ∃ y, Binary y ∧ (aut E s t).run (.P v ⟨0, v.pos⟩) y = some (.P w ⟨0, w.pos⟩) := by
  induction h with
  | refl => exact ⟨[], binary_nil, rfl⟩
  | tail _ he ih =>
    obtain ⟨y, hb, hy⟩ := ih
    refine ⟨y ++ (List.replicate _ .zero ++ [.one]), hb.append ?_,
      (run_append_eq_some _).2 ⟨_, hy, run_edge he⟩⟩
    intro d hd
    rcases List.mem_append.1 hd with hd | hd
    · exact Or.inl (List.eq_of_mem_replicate hd)
    · exact Or.inr (List.mem_singleton.1 hd)

/-- The state `R` keeps itself on a binary word. -/
theorem run_R_binary {y : List Sym} (hy : Binary y) : (aut E s t).run .R y = some .R := by
  induction y with
  | nil => rfl
  | cons b y ih =>
    have hy' : Binary y := fun d hd ↦ hy d (List.mem_cons_of_mem _ hd)
    rcases hy b List.mem_cons_self with rfl | rfl
    · exact (run_cons_eq_some _).2 ⟨.R, rfl, ih hy'⟩
    · exact (run_cons_eq_some _).2 ⟨.R, rfl, ih hy'⟩

/-- A run from `R` ends in `R`, in `R'`, or in `D` on a last byte `!`. -/
theorem run_R {z : List Sym} {q : St N} (h : (aut E s t).run .R z = some q) :
    q = .R ∨ q = .R' ∨ (q = .D ∧ ∃ z', z = z' ++ [.bang]) := by
  induction z with
  | nil => exact Or.inl (Option.some.inj h).symm
  | cons b z ih =>
    obtain ⟨q', hq', hrun⟩ := (run_cons_eq_some _).1 h
    cases b with
    | zero =>
      cases Option.some.inj hq'
      rcases ih hrun with h1 | h1 | ⟨h1, z', rfl⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr ⟨h1, .zero :: z', rfl⟩)
    | one =>
      cases Option.some.inj hq'
      rcases ih hrun with h1 | h1 | ⟨h1, z', rfl⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr ⟨h1, .one :: z', rfl⟩)
    | bang =>
      cases Option.some.inj hq'
      cases run_D hrun
      exact Or.inr (Or.inr ⟨(Option.some.inj hrun).symm, [], rfl⟩)
    | hash =>
      cases Option.some.inj hq'
      cases z with
      | nil => exact Or.inr (Or.inl (Option.some.inj hrun).symm)
      | cons d z =>
        obtain ⟨q'', hq'', hrun'⟩ := (run_cons_eq_some _).1 hrun
        cases d <;> cases hq''
        cases run_D hrun'
        exact Or.inr (Or.inr ⟨(Option.some.inj hrun').symm, [.hash], rfl⟩)
    | a => cases hq'
    | c => cases hq'
    | e => cases hq'

/-- A non-empty run does not end in the root. -/
theorem run_ne_root {p q : St N} {u : List Sym} (hu : u ≠ []) (h : (aut E s t).run p u = some q) :
    q ≠ .root := by
  induction u generalizing p with
  | nil => exact absurd rfl hu
  | cons b u ih =>
    obtain ⟨r, hr, hrun⟩ := (run_cons_eq_some _).1 h
    cases u with
    | nil =>
      cases Option.some.inj hrun
      exact step_ne_root hr
    | cons b' u' => exact ih (List.cons_ne_nil _ _) hrun

/-- The byte `a` is read from the root alone, so it begins every word that contains it. -/
theorem run_root_a {u r : List Sym} {q : St N} (h : (aut E s t).run .root (u ++ .a :: r) = some q) :
    u = [] := by
  obtain ⟨p, hp, hr⟩ := (run_append_eq_some _).1 h
  obtain ⟨p', hp', -⟩ := (run_cons_eq_some _).1 hr
  have hroot : p = .root := by
    cases p with
    | root => rfl
    | P v j => rcases step_P hp' with ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩ <;> cases h'
    | Ev v => rcases step_Ev hp' with ⟨h', -⟩ | ⟨h', -⟩ <;> cases h'
    | D => cases hp'
    | A => cases hp'
    | R => cases hp'
    | R' => cases hp'
  by_contra hne
  exact run_ne_root hne hp hroot

/-! ### The window `ac` -/

/-- The words `a c y !` for binary `y` are tokens. -/
theorem word_acy_bang {y : List Sym} (hy : Binary y) :
    (aut E s t).Word (.a :: .c :: (y ++ [.bang])) := by
  refine ⟨by simp, .D, ?_, (), rfl⟩
  refine (run_cons_eq_some _).2 ⟨.A, rfl, (run_cons_eq_some _).2 ⟨.R, rfl, ?_⟩⟩
  exact (run_append_eq_some _).2 ⟨.R, run_R_binary hy, rfl⟩

/-- The window `ac` occurs, in the token `ac!`. -/
theorem occurs_ac : (aut E s t).Occurs [.a, .c] :=
  ⟨[], [.bang], (word_acy_bang (y := []) binary_nil).complete⟩

/-- When no path leads from `s` to `t`, the token that contains the `c` of an occurrence of `ac`
begins at its `a`. -/
theorem certifiedWindow_of_no_path (hno : ¬ ReflTransGen E s t) :
    (aut E s t).CertifiedWindow [.a, .c] 0 := by
  refine ⟨by simp, fun u v hx ↦ ?_⟩
  have e : u ++ [Sym.a, Sym.c] ++ v = u ++ Sym.a :: (Sym.c :: v) := by simp
  rw [e] at hx ⊢
  obtain ⟨u₁, u₂, v₁, v₂, t', rfl, hv, hb, hbe, hl, hw⟩ := hx.exists_token_at
  obtain ⟨-, q, hq, -⟩ := hw
  cases run_root_a hq
  rw [List.append_nil] at hb hbe hx ⊢
  simp only [List.nil_append, List.length_nil, Nat.zero_add] at hl
  have hdrop : (u₁ ++ Sym.a :: Sym.c :: v).drop u₁.length = Sym.a :: Sym.c :: v := List.drop_left
  cases v₁ with
  | cons d v₁ =>
    exact Covers.of_match hb (hdrop.symm ▸ hl.1) (by simp) (by simp)
  | nil =>
    exfalso
    simp only [List.length_nil, Nat.zero_add] at hl hbe
    obtain ⟨n, t'', hl2, -, -⟩ := hx.exists_longestMatch_of_boundary hbe (by simp)
    have hdrop2 : (u₁ ++ Sym.a :: Sym.c :: v).drop (u₁.length + 1) = Sym.c :: v := by
      rw [← List.drop_drop, List.drop_left]
      rfl
    rw [hdrop2] at hl2
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hl2.1.pos; omega⟩
    obtain ⟨-, q, hq, hacc⟩ := hl2.1.word
    rw [List.take_succ_cons] at hq
    obtain ⟨q₁, hq₁, hrun⟩ := (run_cons_eq_some _).1 hq
    cases Option.some.inj hq₁
    rcases run_P hrun with ⟨w, k, rfl, -, -⟩ | ⟨-, y, hy, hr | ⟨-, hp⟩⟩
    · obtain ⟨x, hx⟩ := hacc
      cases hx
    · obtain ⟨x, hm⟩ := (word_acy_bang (E := E) (s := s) (t := t) hy).longestMatch
      have hpre : Sym.a :: Sym.c :: (y ++ [Sym.bang]) <+: Sym.a :: Sym.c :: v :=
        ⟨v.drop m, by rw [← hr]; simp⟩
      have := hl.2 _ _ (hm.1.of_prefix hpre)
      simp at this
    · exact hno hp

/-- When a path leads from `s` to `t`, with `y` leading from `(s, 0)` to `(t, 0)`, the input
`a c y #` scans as `a` and `c y #`: the run from `a` ends in `R'` with no acceptance after `A`. -/
theorem tok_acy_hash {y : List Sym} (hb : Binary y)
    (hy : (aut E s t).run (.P s ⟨0, s.pos⟩) y = some (.P t ⟨0, t.pos⟩)) :
    (aut E s t).tok (.a :: .c :: (y ++ [.hash])) = [((), 1), ((), y.length + 2)] := by
  have hl : (aut E s t).LongestMatch (.a :: .c :: (y ++ [.hash])) 1 () := by
    refine ⟨⟨Nat.one_pos, by simp, .A, rfl, rfl⟩, fun m t' hm ↦ ?_⟩
    by_contra hlt
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
    obtain ⟨-, -, qa, hrun, hacc⟩ := hm
    rw [List.take_succ_cons, List.take_succ_cons] at hrun
    obtain ⟨q₁, hq₁, h₁⟩ := (run_cons_eq_some _).1 hrun
    cases Option.some.inj hq₁
    obtain ⟨q₂, hq₂, h₂⟩ := (run_cons_eq_some _).1 h₁
    cases Option.some.inj hq₂
    rcases run_R h₂ with rfl | rfl | ⟨rfl, z', hz'⟩
    · cases hacc
    · cases hacc
    · have hmem' : Sym.bang ∈ (y ++ [Sym.hash]).take k := by
        rw [hz']
        simp
      have hmem : Sym.bang ∈ y ++ [Sym.hash] := List.mem_of_mem_take hmem'
      rcases List.mem_append.1 hmem with h' | h'
      · rcases hb _ h' with h'' | h'' <;> cases h''
      · simp at h'
  have hw : (aut E s t).Word (.c :: (y ++ [.hash])) := by
    refine ⟨by simp, .D,
      (run_cons_eq_some _).2 ⟨_, rfl, (run_append_eq_some _).2 ⟨_, hy, ?_⟩⟩, (), rfl⟩
    refine (run_cons_eq_some _).2 ⟨.D, ?_, rfl⟩
    change (if t = t ∧ ((⟨0, t.pos⟩ : Fin N) : ℕ) = 0 then some St.D else none) = _
    rw [ite_eq_left ⟨rfl, rfl⟩]
  obtain ⟨x, hl2⟩ := hw.longestMatch
  rw [tok_of_longestMatch hl, List.drop_one, List.tail_cons,
    tok_of_longestMatch hl2, List.drop_length, tok_nil]
  simp

/-- When a path leads from `s` to `t`, some occurrence of `ac` has the token that contains its `c`
beginning at that `c`. -/
theorem not_certifiedWindow_of_path (hp : ReflTransGen E s t) :
    ¬ (aut E s t).CertifiedWindow [.a, .c] 0 := by
  intro hc
  obtain ⟨y, hb, hy⟩ := run_of_path (s := s) (t := t) hp
  have htok := tok_acy_hash hb hy
  have hx : (aut E s t).Complete ([] ++ [Sym.a, Sym.c] ++ (y ++ [Sym.hash])) := by
    change (aut E s t).con (.a :: .c :: (y ++ [.hash])) = _
    rw [con, htok]
    simp
    omega
  have hcov := hc.2 [] (y ++ [.hash]) hx
  refine hcov.not_boundary (i := 1) (by simp) (by simp) ⟨1, ?_⟩
  change lens (((aut E s t).tok (.a :: .c :: (y ++ [.hash]))).take 1) = 1
  rw [htok]
  rfl

/-- The pair `(ac, 0)` is a certified split window exactly when no path leads from `s` to `t`. -/
theorem certifiedWindow_iff : (aut E s t).CertifiedWindow [.a, .c] 0 ↔ ¬ ReflTransGen E s t :=
  ⟨fun hc hp ↦ not_certifiedWindow_of_path hp hc, certifiedWindow_of_no_path⟩

/-- The pair `(ac, 0)` is a witnessed split window exactly when no path leads from `s` to `t`. -/
theorem witnessed_iff : (aut E s t).Witnessed [.a, .c] 0 ↔ ¬ ReflTransGen E s t := by
  rw [Witnessed, certifiedWindow_iff]
  exact and_iff_left occurs_ac

/-! ### No `c` follows a `c` -/

/-- The byte `c` is read from the root, which it leads to `(s, 0)`, and from `A`, which it leads to
`R`. -/
theorem step_c {p p' : St N} (h : (aut E s t).step p .c = some p') :
    (p = .root ∧ p' = .P s ⟨0, s.pos⟩) ∨ (p = .A ∧ p' = .R) := by
  cases p with
  | root => exact Or.inl ⟨rfl, (Option.some.inj h).symm⟩
  | A => exact Or.inr ⟨rfl, (Option.some.inj h).symm⟩
  | P v j => rcases step_P h with ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩ <;> cases h'
  | Ev v => rcases step_Ev h with ⟨h', -⟩ | ⟨h', -⟩ <;> cases h'
  | D => cases h
  | R => cases h
  | R' => cases h

/-- No `c` follows a `c` in a completely tokenizable input: a `c` leads to `R` or to `(s, 0)`, and
neither accepts nor reads `c`. -/
theorem not_complete_cc {y₁ y₂ : List Sym} : ¬ (aut E s t).Complete (y₁ ++ .c :: .c :: y₂) := by
  intro hx
  obtain ⟨u₁, u₂, v₁, v₂, -, -, hv, -, -, -, hw⟩ := hx.exists_token_at
  obtain ⟨-, q, hq, hacc⟩ := hw
  obtain ⟨p, -, hr⟩ := (run_append_eq_some _).1 hq
  obtain ⟨p', hp', hrun⟩ := (run_cons_eq_some _).1 hr
  cases v₁ with
  | nil =>
    cases Option.some.inj hrun
    obtain ⟨x, hacc⟩ := hacc
    rcases step_c hp' with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> cases hacc
  | cons d v₁ =>
    cases (List.cons.inj hv).1
    obtain ⟨p'', hp'', -⟩ := (run_cons_eq_some _).1 hrun
    rcases step_c hp' with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · rcases step_P hp'' with ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩ <;> cases h'
    · cases hp''

/-! ### A graph with a path and a graph with none -/

open GivenWindow in
/-- In the graph on two vertices with the single edge from `0` to `1`, the pair `(ac, 0)` is neither
certified nor witnessed for the question from `0` to `1`, and it is certified and witnessed for the
question from `1` to `0`. -/
theorem oneEdge_pair :
    ¬ (aut OneEdge 0 1).CertifiedWindow [.a, .c] 0 ∧ ¬ (aut OneEdge 0 1).Witnessed [.a, .c] 0 ∧
      (aut OneEdge 1 0).CertifiedWindow [.a, .c] 0 ∧ (aut OneEdge 1 0).Witnessed [.a, .c] 0 :=
  ⟨fun h ↦ certifiedWindow_iff.1 h oneEdge_path, fun h ↦ witnessed_iff.1 h oneEdge_path,
    certifiedWindow_iff.2 oneEdge_no_path, witnessed_iff.2 oneEdge_no_path⟩

end GivenWindowLive

end SplitWindows
