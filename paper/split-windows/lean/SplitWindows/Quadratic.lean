module

public import Mathlib.Data.Fintype.Sum
public import Mathlib.Order.Bounds.Defs
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import SplitWindows.Contexts
public import SplitWindows.Examples
public import SplitWindows.Profile
public import SplitWindows.Scan

/-!
# The quadratic family of Theorem 13

The quadratic family of Theorem 13 (A given window): for `r` and `s` a token automaton over the four
symbols `x`, `y`, `a`, `b` with `r + s + 3` states, all live, one token kind, a root that does not
accept and that nothing enters, and the window `x y` with the origin `0`. Every completely
tokenizable input with an occurrence of the window at which the token containing `y` does not begin
at gap `0` contains the word `x y (a^(r-1) b)^s`, which is itself such an input, so that a shortest
one has `r s + 2` bytes, and its last `r s` bytes are the one word that leads `P_0` to an accepting
state while the run from `C_0` accepts after none of its nonempty prefixes. The file ends with the
arithmetic that gives `⌊(n - 3)² / 4⌋ + 2` for every number `n ≥ 5` of states, and with instances.
-/

@[expose] public section

namespace SplitWindows

namespace Quadratic

open SplitPoints SplitPoints.Automaton

/-- The four symbols of the family. -/
inductive Letter
  | x | y | a | b
  deriving DecidableEq

/-- The states of the family: the root, the accepting states `A` and `D`, the states
`P_0, …, P_(s-1)` and the states `C_0, …, C_(r-1)`. -/
inductive St (r s : ℕ)
  | root | A | D
  | P (i : Fin s)
  | C (j : Fin r)
  deriving DecidableEq

variable {r s : ℕ}

/-- The state `P_i`, where `P_i` for `i ≥ s` stands for `D`. -/
def pst (i : ℕ) : St r s := if h : i < s then .P ⟨i, h⟩ else .D

/-- The state `C_j`, where `C_j` for `j ≥ r` stands for `D`. -/
def cst (j : ℕ) : St r s := if h : j < r then .C ⟨j, h⟩ else .D

/-- The token automaton of the family: `q₀ -x-> A`, `q₀ -y-> P_0`, `A -y-> C_0`; every `P_i` keeps
itself on `a` and goes to `P_(i+1)` on `b`; every `C_j` but the last goes to `C_(j+1)` on `a` and to
`D` on `b`, and the last goes to `D` on `a` and to `C_0` on `b`. The states `A` and `D` accept, with
the one token kind. -/
def aut (r s : ℕ) : Automaton Letter (St r s) Unit where
  step
    | .root, .x => some .A
    | .root, .y => some (pst 0)
    | .A, .y => some (cst 0)
    | .P i, .a => some (.P i)
    | .P i, .b => some (pst (i + 1))
    | .C j, .a => some (cst (j + 1))
    | .C j, .b => if (j : ℕ) + 1 < r then some .D else some (cst 0)
    | _, _ => none
  init := .root
  accept
    | .A => some ()
    | .D => some ()
    | _ => none

/-- The word `(a^(r-1) b)^k`. -/
def pump (r : ℕ) : ℕ → List Letter
  | 0 => []
  | k + 1 => List.replicate (r - 1) .a ++ .b :: pump r k

/-! ### The states -/

/-- The states sorted by kind. -/
def stEquiv : St r s ≃ (Fin 3 ⊕ Fin s) ⊕ Fin r where
  toFun
    | .root => .inl (.inl 0)
    | .A => .inl (.inl 1)
    | .D => .inl (.inl 2)
    | .P i => .inl (.inr i)
    | .C j => .inr j
  invFun
    | .inl (.inl 0) => .root
    | .inl (.inl 1) => .A
    | .inl (.inl 2) => .D
    | .inl (.inr i) => .P i
    | .inr j => .C j
  left_inv := by rintro (_ | _ | _ | _ | _) <;> rfl
  right_inv := by
    rintro ((i | _) | _)
    · fin_cases i <;> rfl
    · rfl
    · rfl

/-- The states of the family form a finite type. -/
instance : Fintype (St r s) := Fintype.ofEquiv _ stEquiv.symm

/-- The automaton has `r + s + 3` states. -/
theorem card_st : Nat.card (St r s) = r + s + 3 := by
  rw [Nat.card_congr stEquiv, Nat.card_sum, Nat.card_sum]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
  omega

/-- For `i < s` the state `P_i` is the state `P` with index `i`. -/
theorem pst_of_lt {i : ℕ} (h : i < s) : (pst i : St r s) = .P ⟨i, h⟩ := by
  simp only [pst, h, ↓reduceDIte]

/-- For `i ≥ s` the state `P_i` is `D`. -/
theorem pst_of_le {i : ℕ} (h : s ≤ i) : (pst i : St r s) = .D := by
  simp only [pst, Nat.not_lt.2 h, ↓reduceDIte]

/-- For `j < r` the state `C_j` is the state `C` with index `j`. -/
theorem cst_of_lt {j : ℕ} (h : j < r) : (cst j : St r s) = .C ⟨j, h⟩ := by
  simp only [cst, h, ↓reduceDIte]

/-- For `j ≥ r` the state `C_j` is `D`. -/
theorem cst_of_le {j : ℕ} (h : r ≤ j) : (cst j : St r s) = .D := by
  simp only [cst, Nat.not_lt.2 h, ↓reduceDIte]

/-- The state `P_i` is a state `P` or `D`. -/
theorem pst_cases (i : ℕ) : (∃ k, (pst i : St r s) = .P k) ∨ (pst i : St r s) = .D := by
  by_cases h : i < s
  · exact Or.inl ⟨_, pst_of_lt h⟩
  · exact Or.inr (pst_of_le (Nat.not_lt.1 h))

/-- The state `C_j` is a state `C` or `D`. -/
theorem cst_cases (j : ℕ) : (∃ k, (cst j : St r s) = .C k) ∨ (cst j : St r s) = .D := by
  by_cases h : j < r
  · exact Or.inl ⟨_, cst_of_lt h⟩
  · exact Or.inr (cst_of_le (Nat.not_lt.1 h))

/-- The state `P_i` is not the root. -/
theorem pst_ne_root (i : ℕ) : (pst i : St r s) ≠ .root := by
  rcases pst_cases (r := r) (s := s) i with ⟨k, h⟩ | h <;> rw [h] <;> simp

/-- The state `C_j` is not the root. -/
theorem cst_ne_root (j : ℕ) : (cst j : St r s) ≠ .root := by
  rcases cst_cases (r := r) (s := s) j with ⟨k, h⟩ | h <;> rw [h] <;> simp

/-! ### The transitions -/

/-- For `i < s` the state `P_i` keeps itself on `a`. -/
theorem step_pst_a {i : ℕ} (h : i < s) : (aut r s).step (pst i) .a = some (pst i) := by
  rw [pst_of_lt h]
  rfl

/-- For `i < s` the state `P_i` reads `b` to `P_(i+1)`. -/
theorem step_pst_b {i : ℕ} (h : i < s) : (aut r s).step (pst i) .b = some (pst (i + 1)) := by
  rw [pst_of_lt h]
  rfl

/-- For `j < r` the state `C_j` reads `a` to `C_(j+1)`. -/
theorem step_cst_a {j : ℕ} (h : j < r) : (aut r s).step (cst j) .a = some (cst (j + 1)) := by
  rw [cst_of_lt h]
  rfl

/-- A state `C_j` other than the last reads `b` to `D`. -/
theorem step_cst_b_of_lt {j : ℕ} (h : j + 1 < r) : (aut r s).step (cst j) .b = some .D := by
  rw [cst_of_lt (Nat.lt_of_succ_lt h)]
  simp only [aut, h, ↓reduceIte]

/-- The last state `C_(r-1)` reads `b` to `C_0`. -/
theorem step_cst_b_of_eq {j : ℕ} (h : j + 1 = r) : (aut r s).step (cst j) .b = some (cst 0) := by
  rw [cst_of_lt (by omega)]
  simp only [aut, h, Nat.lt_irrefl, ↓reduceIte]

/-- The state `D` reads no symbol. -/
theorem step_D (c : Letter) : (aut r s).step .D c = none := by
  cases c <;> rfl

/-- The state `P_i` does not read `x`. -/
theorem step_pst_x (i : ℕ) : (aut r s).step (pst i) .x = none := by
  rcases pst_cases (r := r) (s := s) i with ⟨k, h⟩ | h <;> rw [h] <;> rfl

/-- The state `P_i` does not read `y`. -/
theorem step_pst_y (i : ℕ) : (aut r s).step (pst i) .y = none := by
  rcases pst_cases (r := r) (s := s) i with ⟨k, h⟩ | h <;> rw [h] <;> rfl

/-- The state `C_j` does not read `y`. -/
theorem step_cst_y (j : ℕ) : (aut r s).step (cst j) .y = none := by
  rcases cst_cases (r := r) (s := s) j with ⟨k, h⟩ | h <;> rw [h] <;> rfl

/-- Nothing enters the root. -/
theorem step_ne_root {p p' : St r s} {c : Letter} (h : (aut r s).step p c = some p') :
    p' ≠ .root := by
  rintro rfl
  cases p <;> cases c <;> simp only [aut, reduceCtorEq, Option.some.injEq] at h
  · exact pst_ne_root 0 h
  · exact cst_ne_root 0 h
  · exact pst_ne_root _ h
  · exact cst_ne_root _ h
  · split at h
    · simp at h
    · exact cst_ne_root 0 (Option.some.inj h)

/-- The byte `x` is read from the root alone. -/
theorem eq_root_of_step_x {p p' : St r s} (h : (aut r s).step p .x = some p') : p = .root := by
  cases p <;> first | rfl | cases h

/-- The byte `y` leads to `P_0` or to `C_0`. -/
theorem step_y {p p' : St r s} (h : (aut r s).step p .y = some p') : p' = pst 0 ∨ p' = cst 0 := by
  cases p
  · exact Or.inl (Option.some.inj h).symm
  · exact Or.inr (Option.some.inj h).symm
  all_goals cases h

/-- The states `A` and `D` accept and no other state does. -/
theorem accepting_iff {q : St r s} : (aut r s).Accepting q ↔ q = .A ∨ q = .D := by
  cases q <;> simp [Accepting, aut]

/-- The root does not accept. -/
theorem not_accepting_root : ¬ (aut r s).Accepting (.root : St r s) := by
  simp [accepting_iff]

/-- The state `P_i` accepts exactly when `i ≥ s`, that is, when it is `D`. -/
theorem accepting_pst {i : ℕ} : (aut r s).Accepting (pst i) ↔ s ≤ i := by
  by_cases h : i < s
  · rw [pst_of_lt h, accepting_iff]
    simp only [reduceCtorEq, or_self, false_iff]
    omega
  · rw [pst_of_le (Nat.not_lt.1 h), accepting_iff]
    simp only [reduceCtorEq, or_true, true_iff]
    omega

/-- The state `C_j` accepts exactly when `j ≥ r`, that is, when it is `D`. -/
theorem accepting_cst {j : ℕ} : (aut r s).Accepting (cst j) ↔ r ≤ j := by
  by_cases h : j < r
  · rw [cst_of_lt h, accepting_iff]
    simp only [reduceCtorEq, or_self, false_iff]
    omega
  · rw [cst_of_le (Nat.not_lt.1 h), accepting_iff]
    simp only [reduceCtorEq, or_true, true_iff]
    omega

/-- The root is not re-entrant. -/
theorem not_reEntrant : ¬ (aut r s).ReEntrant := by
  intro h
  obtain ⟨q, c, -, hstep, -⟩ := reEntrant_iff_incoming.1 h
  exact step_ne_root hstep rfl

/-! ### Runs -/

/-- The run over a single symbol is its transition. -/
theorem run_single {p p' : St r s} {c : Letter} (h : (aut r s).step p c = some p') :
    (aut r s).run p [c] = some p' :=
  (aut r s).run_cons_eq_some.2 ⟨p', h, rfl⟩

/-- A run that ends in the root is empty. -/
theorem eq_nil_of_run_root {p : St r s} {w : List Letter} (h : (aut r s).run p w = some .root) :
    w = [] := by
  induction w generalizing p with
  | nil => rfl
  | cons c w ih =>
    obtain ⟨p', hstep, hrun⟩ := (aut r s).run_cons_eq_some.1 h
    have := ih hrun
    subst this
    cases hrun
    exact absurd rfl (step_ne_root hstep)

/-- A run from `D` is defined only over the empty word. -/
theorem eq_nil_of_run_D {q : St r s} {w : List Letter} (h : (aut r s).run .D w = some q) :
    w = [] := by
  cases w with
  | nil => rfl
  | cons c w =>
    obtain ⟨p', hstep, -⟩ := (aut r s).run_cons_eq_some.1 h
    rw [step_D] at hstep
    cases hstep

/-- From a state `P_i` only states `P_i'` and `D` are reached. -/
theorem run_pst {i : ℕ} {w : List Letter} {q : St r s} (h : (aut r s).run (pst i) w = some q) :
    ∃ i', q = pst i' := by
  induction w generalizing i with
  | nil => exact ⟨i, (Option.some.inj h).symm⟩
  | cons c w ih =>
    obtain ⟨p', hstep, hrun⟩ := (aut r s).run_cons_eq_some.1 h
    by_cases hi : i < s
    · cases c
      · rw [step_pst_x] at hstep
        cases hstep
      · rw [step_pst_y] at hstep
        cases hstep
      · rw [step_pst_a hi] at hstep
        cases hstep
        exact ih hrun
      · rw [step_pst_b hi] at hstep
        cases hstep
        exact ih hrun
    · rw [pst_of_le (Nat.not_lt.1 hi), step_D] at hstep
      cases hstep

/-- For `i < s` the state `P_i` keeps itself on `a^n`. -/
theorem run_pst_a {i : ℕ} (h : i < s) (n : ℕ) :
    (aut r s).run (pst i) (List.replicate n .a) = some (pst i) := by
  induction n with
  | zero => rfl
  | succ n ih => exact (aut r s).run_cons_eq_some.2 ⟨_, step_pst_a h, ih⟩

/-- For `i + n ≤ s` the run from `P_i` over `b^n` reaches `P_(i+n)`. -/
theorem run_pst_b {i : ℕ} (n : ℕ) (h : i + n ≤ s) :
    (aut r s).run (pst i) (List.replicate n .b) = some (pst (i + n)) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    refine (aut r s).run_cons_eq_some.2 ⟨_, step_pst_b (by omega), ?_⟩
    rw [ih (by omega)]
    congr 2
    omega

/-- For `j + n ≤ r` the run from `C_j` over `a^n` reaches `C_(j+n)`. -/
theorem run_cst_a {j : ℕ} (n : ℕ) (h : j + n ≤ r) :
    (aut r s).run (cst j) (List.replicate n .a) = some (cst (j + n)) := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    refine (aut r s).run_cons_eq_some.2 ⟨_, step_cst_a (by omega), ?_⟩
    rw [ih (by omega)]
    congr 2
    omega

/-- Every state is live. -/
theorem live_all (q : St r s) : (aut r s).Live q := by
  have hD : (aut r s).Accepting (.D : St r s) := accepting_iff.2 (Or.inr rfl)
  have hP : ∀ i, i ≤ s → (aut r s).Live (pst i : St r s) := fun i hi ↦
    ⟨⟨.y :: List.replicate i .b, (aut r s).run_cons_eq_some.2 ⟨pst 0, rfl, by
        rw [run_pst_b i (by omega), Nat.zero_add]⟩⟩,
      List.replicate (s - i) .b, .D, by
        rw [run_pst_b (s - i) (by omega), pst_of_le (by omega)], hD⟩
  have hC : ∀ j, j ≤ r → (aut r s).Live (cst j : St r s) := fun j hj ↦
    ⟨⟨.x :: .y :: List.replicate j .a, (aut r s).run_cons_eq_some.2 ⟨.A, rfl,
        (aut r s).run_cons_eq_some.2 ⟨cst 0, rfl, by rw [run_cst_a j (by omega), Nat.zero_add]⟩⟩⟩,
      List.replicate (r - j) .a, .D, by
        rw [run_cst_a (r - j) (by omega), cst_of_le (by omega)], hD⟩
  cases q with
  | root => exact ⟨⟨[], rfl⟩, [.x], .A, rfl, accepting_iff.2 (Or.inl rfl)⟩
  | A => exact ⟨⟨[.x], rfl⟩, [], .A, rfl, accepting_iff.2 (Or.inl rfl)⟩
  | D =>
    have := hP s (Nat.le_refl s)
    rwa [pst_of_le (Nat.le_refl s)] at this
  | P i =>
    have := hP i (Nat.le_of_lt i.2)
    rwa [pst_of_lt i.2] at this
  | C j =>
    have := hC j (Nat.le_of_lt j.2)
    rwa [cst_of_lt j.2] at this

/-! ### The word `(a^(r-1) b)^k` -/

/-- The word `(a^(r-1) b)^0` is empty. -/
@[simp] theorem pump_zero (r : ℕ) : pump r 0 = [] := rfl

/-- The word `(a^(r-1) b)^(k+1)` is `a^(r-1) b` followed by `(a^(r-1) b)^k`. -/
theorem pump_succ (r k : ℕ) : pump r (k + 1) = List.replicate (r - 1) .a ++ .b :: pump r k := rfl

/-- For `k > 0` the word `(a^(r-1) b)^k` is `a^(r-1) b` followed by `(a^(r-1) b)^(k-1)`. -/
theorem pump_of_pos (r : ℕ) {k : ℕ} (h : 0 < k) :
    pump r k = List.replicate (r - 1) .a ++ .b :: pump r (k - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rfl

/-- For `r ≥ 1` the word `(a^(r-1) b)^k` has `k r` symbols. -/
theorem length_pump (hr : 1 ≤ r) (k : ℕ) : (pump r k).length = k * r := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pump_succ, List.length_append, List.length_cons, List.length_replicate, ih, Nat.succ_mul]
    omega

/-- The word `(a^(r-1) b)^k` leads `P_i` to `P_(i+k)`. -/
theorem run_pst_pump {i : ℕ} (k : ℕ) (h : i + k ≤ s) :
    (aut r s).run (pst i) (pump r k) = some (pst (i + k)) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [pump_succ]
    refine (aut r s).run_append_eq_some.2 ⟨_, run_pst_a (by omega) _, ?_⟩
    refine (aut r s).run_cons_eq_some.2 ⟨_, step_pst_b (by omega), ?_⟩
    rw [ih (by omega)]
    congr 2
    omega

/-- The prefixes of `a^(r-1-j) b (a^(r-1) b)^k` keep the run from `C_j` among the states `C_j'`. -/
theorem run_cst_prefix {p : List Letter} {j k : ℕ} (hj : j < r)
    (hp : p <+: List.replicate (r - 1 - j) .a ++ .b :: pump r k) :
    ∃ j', j' < r ∧ (aut r s).run (cst j) p = some (cst j') := by
  induction p generalizing j k with
  | nil => exact ⟨j, hj, rfl⟩
  | cons c p ih =>
    rcases Nat.eq_zero_or_pos (r - 1 - j) with h0 | hpos
    · rw [h0, List.replicate_zero, List.nil_append] at hp
      obtain ⟨rfl, hp'⟩ := List.cons_prefix_cons.1 hp
      have hstep : (aut r s).step (cst j) .b = some (cst 0) := step_cst_b_of_eq (by omega)
      cases k with
      | zero =>
        rw [pump_zero, List.prefix_nil] at hp'
        subst hp'
        exact ⟨0, by omega, run_single hstep⟩
      | succ k =>
        obtain ⟨j', hj', hrun⟩ :=
          ih (j := 0) (k := k) (by omega) (by rwa [Nat.sub_zero, ← pump_succ])
        exact ⟨j', hj', (aut r s).run_cons_eq_some.2 ⟨_, hstep, hrun⟩⟩
    · obtain ⟨d, hd⟩ : ∃ d, r - 1 - j = d + 1 := ⟨r - 1 - j - 1, by omega⟩
      rw [hd, List.replicate_succ, List.cons_append] at hp
      obtain ⟨rfl, hp'⟩ := List.cons_prefix_cons.1 hp
      obtain ⟨j', hj', hrun⟩ := ih (j := j + 1) (k := k) (by omega)
        (by rwa [show r - 1 - (j + 1) = d by omega])
      exact ⟨j', hj', (aut r s).run_cons_eq_some.2 ⟨_, step_cst_a hj, hrun⟩⟩

/-- The same for the prefixes of `(a^(r-1) b)^k` from `C_0`. -/
theorem run_cst_prefix_pump (hr : 1 ≤ r) {p : List Letter} {k : ℕ} (hp : p <+: pump r k) :
    ∃ j', j' < r ∧ (aut r s).run (cst 0) p = some (cst j') := by
  cases k with
  | zero =>
    rw [pump_zero, List.prefix_nil] at hp
    subst hp
    exact ⟨0, hr, rfl⟩
  | succ k => exact run_cst_prefix (j := 0) hr (by rwa [Nat.sub_zero, ← pump_succ])

/-- The heart of the lower bound. A word that leads `P_i` to `D` while the run from `C_j` accepts
after none of its nonempty prefixes is `a^(r-1-j) b (a^(r-1) b)^(s-1-i)`. -/
theorem eq_of_run_pst_cst {w : List Letter} {i j : ℕ} (hi : i < s) (hj : j < r)
    (hrun : (aut r s).run (pst i) w = some .D)
    (hno : ∀ m, 0 < m → m ≤ w.length → (aut r s).run (cst j) (w.take m) ≠ some .D) :
    w = List.replicate (r - 1 - j) .a ++ .b :: pump r (s - 1 - i) := by
  induction w generalizing i j with
  | nil =>
    rw [pst_of_lt hi] at hrun
    cases hrun
  | cons c w ih =>
    obtain ⟨p', hstep, hrun'⟩ := (aut r s).run_cons_eq_some.1 hrun
    have hno1 : (aut r s).step (cst j) c ≠ some .D := fun h ↦
      hno 1 Nat.one_pos (by simp) (run_single h)
    have hno' : ∀ q', (aut r s).step (cst j) c = some q' →
        ∀ m, 0 < m → m ≤ w.length → (aut r s).run q' (w.take m) ≠ some .D := by
      intro q' hq' m hm hmw h
      exact hno (m + 1) (Nat.succ_pos m) (by simpa using hmw)
        (by rw [List.take_succ_cons]; exact (aut r s).run_cons_eq_some.2 ⟨q', hq', h⟩)
    cases c with
    | x =>
      rw [step_pst_x] at hstep
      cases hstep
    | y =>
      rw [step_pst_y] at hstep
      cases hstep
    | a =>
      rw [step_pst_a hi] at hstep
      cases hstep
      by_cases hj' : j + 1 < r
      · rw [ih hi hj' hrun' (hno' _ (step_cst_a hj)), ← List.cons_append, ← List.replicate_succ]
        congr 2
        omega
      · have := step_cst_a (s := s) hj
        rw [cst_of_le (Nat.not_lt.1 hj')] at this
        exact absurd this hno1
    | b =>
      rw [step_pst_b hi] at hstep
      cases hstep
      by_cases hj' : j + 1 < r
      · exact absurd (step_cst_b_of_lt hj') hno1
      · have h0 : r - 1 - j = 0 := by omega
        rw [h0, List.replicate_zero, List.nil_append]
        by_cases hi' : i + 1 < s
        · rw [ih hi' (by omega) hrun' (hno' _ (step_cst_b_of_eq (by omega))), Nat.sub_zero,
            pump_of_pos r (show 0 < s - 1 - i by omega)]
          congr 3
        · rw [pst_of_le (Nat.not_lt.1 hi')] at hrun'
          rw [eq_nil_of_run_D hrun', show s - 1 - i = 0 by omega, pump_zero]

/-! ### The input `x y (a^(r-1) b)^s` -/

/-- No prefix of `x y (a^(r-1) b)^k` longer than `x` is accepted. -/
theorem match_le_one (hr : 1 ≤ r) {k m : ℕ} {t : Unit}
    (h : (aut r s).Match (.x :: .y :: pump r k) m t) :
    m ≤ 1 := by
  by_contra hm
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
  obtain ⟨-, -, qa, hrun, hacc⟩ := h
  rw [List.take_succ_cons, List.take_succ_cons] at hrun
  obtain ⟨p₁, h₁, hrun⟩ := (aut r s).run_cons_eq_some.1 hrun
  cases h₁
  obtain ⟨p₂, h₂, hrun⟩ := (aut r s).run_cons_eq_some.1 hrun
  cases h₂
  obtain ⟨j', hj', hrun'⟩ := run_cst_prefix_pump (s := s) hr (List.take_prefix m (pump r k))
  rw [hrun'] at hrun
  cases hrun
  exact absurd (accepting_cst.1 ⟨t, hacc⟩) (by omega)

/-- The word `x` is a word of the token language. -/
theorem word_x : (aut r s).Word [.x] := ⟨by simp, .A, rfl, accepting_iff.2 (Or.inl rfl)⟩

/-- The word `y (a^(r-1) b)^s` is a word of the token language. -/
theorem word_y_pump : (aut r s).Word (.y :: pump r s) :=
  ⟨by simp, .D, (aut r s).run_cons_eq_some.2 ⟨pst 0, rfl, by
    rw [run_pst_pump s (by omega), pst_of_le (by omega)]⟩, accepting_iff.2 (Or.inr rfl)⟩

/-- The input `x y (a^(r-1) b)^s` is scanned as `x` and `y (a^(r-1) b)^s`. -/
theorem greedy_pump (hr : 1 ≤ r) : (aut r s).Greedy [[.x], .y :: pump r s] :=
  ⟨word_x, fun _ _ hm ↦ match_le_one hr (by simpa using hm), word_y_pump,
    fun _ _ hm ↦ by simpa using hm.le_length, trivial⟩

/-- The input `x y (a^(r-1) b)^s` is completely tokenizable. -/
theorem complete_pump (hr : 1 ≤ r) : (aut r s).Complete ([] ++ [Letter.x, .y] ++ pump r s) :=
  complete_iff_exists_greedy.2 ⟨_, greedy_pump hr, by simp⟩

/-- Its tokens: the byte `x`, then the `r s + 1` bytes `y (a^(r-1) b)^s`. -/
theorem tok_pump (hr : 1 ≤ r) :
    (aut r s).tok (.x :: .y :: pump r s) = [((), 1), ((), r * s + 1)] := by
  obtain ⟨ts, hts, hlen⟩ := greedy_iff_tokenizes.1 (greedy_pump (s := s) hr)
  have e : (aut r s).tok (.x :: .y :: pump r s) = ts := tokenizes_iff.1 (by simpa using hts)
  rw [e]
  simp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil, length_pump hr] at hlen
  match ts, hlen with
  | [((), n₁), ((), n₂)], h =>
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
    rw [h.1, h.2, Nat.mul_comm]

/-- In `x y (a^(r-1) b)^s` a token begins at gap `1` of the window, so the token containing `y` does
not begin at gap `0`. -/
theorem not_covers_pump (hr : 1 ≤ r) :
    ¬ (aut r s).Covers ([] ++ [Letter.x, .y] ++ pump r s) (([] : List Letter).length + 0)
      (([] : List Letter).length + [Letter.x, Letter.y].length - 1) := by
  intro h
  refine h.not_boundary (i := 1) Nat.one_pos (Nat.le_refl 1) ?_
  have := (greedy_pump (s := s) hr).boundary_iff (c := 1)
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at this
  exact this.2 ⟨1, rfl⟩

/-! ### Occurrences of the window `x y` -/

/-- The byte `x` begins a token wherever it occurs in a completely tokenizable input. -/
theorem boundary_x {u w : List Letter} (hz : (aut r s).Complete (u ++ .x :: w)) :
    (aut r s).Boundary (u ++ .x :: w) u.length := by
  have hlt : u.length < (aut r s).con (u ++ .x :: w) := by
    rw [hz, List.length_append, List.length_cons]
    omega
  obtain ⟨s₀, k, hk, hle, hlt'⟩ := exists_covers hlt
  by_cases h : s₀ = u.length
  · exact ⟨k, hk.trans h⟩
  exfalso
  subst hk
  obtain ⟨n, t, hl, hn⟩ := exists_longestMatch_of_offs_lt (Nat.lt_of_le_of_lt hle hlt')
  obtain ⟨u', c, v', qa, hc, hu', hrun, -⟩ :=
    hl.1.split_at (j := u.length - (aut r s).offs (u ++ .x :: w) k) (by omega)
  rw [List.getElem?_drop,
    show (aut r s).offs (u ++ .x :: w) k + (u.length - (aut r s).offs (u ++ .x :: w) k) =
    u.length by omega, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hc
  cases hc
  obtain ⟨p, hp, hrun'⟩ := (aut r s).run_append_eq_some.1 hrun
  obtain ⟨p', hstep, -⟩ := (aut r s).run_cons_eq_some.1 hrun'
  rw [eq_root_of_step_x hstep] at hp
  have := eq_nil_of_run_root hp
  subst this
  simp only [List.length_nil] at hu'
  omega

/-- The lower bound. At an occurrence of `x y` in a completely tokenizable input at which the token
containing `y` does not begin at gap `0`, that token begins at gap `1`, and the bytes after the
window begin with `(a^(r-1) b)^s`. -/
theorem shape_of_not_covers (hr : 1 ≤ r) (hs : 1 ≤ s) {u v : List Letter}
    (hz : (aut r s).Complete (u ++ [Letter.x, .y] ++ v))
    (hno : ¬ (aut r s).Covers (u ++ [Letter.x, .y] ++ v) (u.length + 0)
      (u.length + [Letter.x, Letter.y].length - 1)) :
    (aut r s).Covers (u ++ [Letter.x, .y] ++ v) (u.length + 1) (u.length + 1) ∧
      ∃ v', v = pump r s ++ v' := by
  have e : u ++ [Letter.x, .y] ++ v = u ++ .x :: .y :: v := by simp
  rw [e] at hz hno ⊢
  have hb := boundary_x hz
  have hlen : (u ++ Letter.x :: .y :: v).length = u.length + 2 + v.length := by simp; omega
  obtain ⟨n, t, hl, hbn, -⟩ := hz.exists_longestMatch_of_boundary hb (by omega)
  have hn : n = 1 := by
    have := hl.1.pos
    simp only [List.length_cons, List.length_nil] at hno
    by_contra hne
    exact hno (Covers.of_match hb hl.1 (by omega) (by omega))
  subst hn
  rw [List.drop_left] at hl
  have hlt1 : u.length + 1 < (u ++ Letter.x :: .y :: v).length := by omega
  refine ⟨((boundary_iff_begins hz).1 hbn).resolve_right (Nat.ne_of_lt hlt1), ?_⟩
  obtain ⟨n', t', hl', -, -⟩ := hz.exists_longestMatch_of_boundary hbn hlt1
  have ed : (u ++ Letter.x :: .y :: v).drop (u.length + 1) = .y :: v := by simp
  rw [ed] at hl'
  obtain ⟨q', hq', hm⟩ := matchFrom_cons.1 hl'.1
  cases hq'
  rcases hm with ⟨-, hacc⟩ | ⟨m, -, hm0, hmv, qa, hrun, hacc⟩
  · exact absurd (accepting_pst.1 ⟨t', hacc⟩) (by omega)
  · obtain ⟨i', rfl⟩ := run_pst hrun
    have hD : (pst i' : St r s) = .D := pst_of_le (accepting_pst.1 ⟨t', hacc⟩)
    rw [hD] at hrun
    refine ⟨v.drop m, ?_⟩
    have key := eq_of_run_pst_cst (i := 0) (j := 0) (by omega) (by omega) hrun ?_
    · rw [Nat.sub_zero, Nat.sub_zero, ← pump_of_pos r (by omega)] at key
      rw [← key, List.take_append_drop]
    · intro k hk hkm hk'
      rw [List.length_take] at hkm
      rw [List.take_take, Nat.min_eq_left (by omega)] at hk'
      have hmatch : (aut r s).Match (.x :: .y :: v) (k + 2) () :=
        ⟨by omega, by simp only [List.length_cons]; omega, .D, by
          rw [List.take_succ_cons, List.take_succ_cons]
          exact (aut r s).run_cons_eq_some.2
            ⟨.A, rfl, (aut r s).run_cons_eq_some.2 ⟨cst 0, rfl, hk'⟩⟩, rfl⟩
      have := hl.2 _ _ hmatch
      omega

/-- Every completely tokenizable input with an occurrence of `x y` at which the token containing `y`
does not begin at gap `0` contains the word `x y (a^(r-1) b)^s`, right at that occurrence, and so
has at least `r s + 2` bytes. -/
theorem le_length_of_not_covers (hr : 1 ≤ r) (hs : 1 ≤ s) {u v : List Letter}
    (hz : (aut r s).Complete (u ++ [Letter.x, .y] ++ v))
    (hno : ¬ (aut r s).Covers (u ++ [Letter.x, .y] ++ v) (u.length + 0)
      (u.length + [Letter.x, Letter.y].length - 1)) :
    r * s + 2 ≤ (u ++ [Letter.x, .y] ++ v).length := by
  obtain ⟨-, v', rfl⟩ := shape_of_not_covers hr hs hz hno
  simp only [List.length_append, List.length_cons, List.length_nil,
    length_pump hr, Nat.mul_comm s r]
  omega

/-- The token containing `y` begins at gap `0` or at gap `1` of the window. -/
theorem covers_zero_or_one (hr : 1 ≤ r) (hs : 1 ≤ s) {u v : List Letter}
    (hz : (aut r s).Complete (u ++ [Letter.x, .y] ++ v)) :
    (aut r s).Covers (u ++ [Letter.x, .y] ++ v) (u.length + 0) (u.length + 1) ∨
      (aut r s).Covers (u ++ [Letter.x, .y] ++ v) (u.length + 1) (u.length + 1) := by
  by_cases h : (aut r s).Covers (u ++ [Letter.x, .y] ++ v) (u.length + 0) (u.length + 1)
  · exact Or.inl h
  · exact Or.inr (shape_of_not_covers hr hs hz h).1

/-- A shortest completely tokenizable input with an occurrence of `x y` at which the token
containing the window's last byte does not begin at the origin `0` has `r s + 2` bytes. -/
theorem isLeast_refuting (hr : 1 ≤ r) (hs : 1 ≤ s) :
    IsLeast {n | ∃ u v : List Letter, (aut r s).Complete (u ++ [Letter.x, .y] ++ v) ∧
      ¬ (aut r s).Covers (u ++ [Letter.x, .y] ++ v) (u.length + 0)
        (u.length + [Letter.x, Letter.y].length - 1) ∧
      (u ++ [Letter.x, .y] ++ v).length = n} (r * s + 2) := by
  constructor
  · refine ⟨([] : List Letter), pump r s, complete_pump hr, not_covers_pump hr, ?_⟩
    simp only [List.nil_append, List.length_append, List.length_cons,
      List.length_nil, length_pump hr,
      Nat.mul_comm s r]
    omega
  · rintro n ⟨u, v, hz, hno, rfl⟩
    exact le_length_of_not_covers hr hs hz hno

/-- The window `x y` occurs in a completely tokenizable input. -/
theorem occurs_xy (hr : 1 ≤ r) : (aut r s).Occurs [Letter.x, .y] :=
  ⟨([] : List Letter), pump r s, complete_pump hr⟩

/-- The pair of the window `x y` and the origin `0` is not a certified split window. -/
theorem not_certifiedWindow (hr : 1 ≤ r) : ¬ (aut r s).CertifiedWindow [Letter.x, .y] 0 := fun h ↦
  not_covers_pump hr (h.2 [] (pump r s) (complete_pump hr))

/-- The bytes of a token that contains a given offset: the bytes before the offset, the byte there,
and bytes that follow it. -/
theorem take_drop_cons {α : Type*} (p q : List α) (c : α) {s₀ n : ℕ} (hs : s₀ ≤ p.length)
    (hn : p.length < s₀ + n) :
    ((p ++ c :: q).drop s₀).take n = p.drop s₀ ++ c :: q.take (s₀ + n - p.length - 1) := by
  obtain ⟨m, hm⟩ : ∃ m, n - (p.length - s₀) = m + 1 := ⟨n - (p.length - s₀) - 1, by omega⟩
  rw [List.drop_append_of_le_length hs, List.take_append, List.length_drop, hm, List.take_succ_cons,
    List.take_of_length_le (by rw [List.length_drop]; omega)]
  congr 3
  omega

/-- No `y` follows a `y` in a completely tokenizable input, since `y` leads to `P_0` or to `C_0`,
and neither accepts nor reads `y`. -/
theorem no_yy (hr : 1 ≤ r) (hs : 1 ≤ s) {p q : List Letter} :
    ¬ (aut r s).Complete (p ++ .y :: .y :: q) := by
  intro hz
  have hlt : p.length < (aut r s).con (p ++ .y :: .y :: q) := by
    rw [hz, List.length_append, List.length_cons]
    omega
  obtain ⟨s₀, k, hk, hle, hlt'⟩ := exists_covers hlt
  subst hk
  obtain ⟨n, t, hl, hn⟩ := exists_longestMatch_of_offs_lt (Nat.lt_of_le_of_lt hle hlt')
  obtain ⟨-, -, qa, hrun, hacc⟩ := hl.1
  rw [take_drop_cons p _ _ hle (by omega)] at hrun
  obtain ⟨p₁, -, hrun⟩ := (aut r s).run_append_eq_some.1 hrun
  obtain ⟨p₂, hstep, hrun⟩ := (aut r s).run_cons_eq_some.1 hrun
  cases hm : (aut r s).offs (p ++ .y :: .y :: q) k + n - p.length - 1 with
  | zero =>
    rw [hm, List.take_zero] at hrun
    cases hrun
    rcases step_y hstep with rfl | rfl
    · exact absurd (accepting_pst.1 ⟨t, hacc⟩) (by omega)
    · exact absurd (accepting_cst.1 ⟨t, hacc⟩) (by omega)
  | succ m =>
    rw [hm, List.take_succ_cons] at hrun
    obtain ⟨p₃, hstep', -⟩ := (aut r s).run_cons_eq_some.1 hrun
    rcases step_y hstep with rfl | rfl
    · rw [step_pst_y] at hstep'
      cases hstep'
    · rw [step_cst_y] at hstep'
      cases hstep'

/-! ### The word `v_{P_0, C_0}` of Lemma 7 -/

/-- The word `(a^(r-1) b)^s` is the only word that leads `P_0` to an accepting state while the run
from `C_0` accepts after none of its nonempty prefixes. -/
theorem exit_iff (hr : 1 ≤ r) (hs : 1 ≤ s) {v : List Letter} :
    (aut r s).Exit (pst 0) (some (cst 0)) v ↔ v = pump r s := by
  constructor
  · rintro ⟨-, ⟨qa, hrun, hacc⟩, hno⟩
    change (aut r s).run (pst 0) v = some qa at hrun
    obtain ⟨i', rfl⟩ := run_pst hrun
    rw [pst_of_le (accepting_pst.1 hacc)] at hrun
    have key := eq_of_run_pst_cst (i := 0) (j := 0) (by omega) (by omega) hrun ?_
    · rwa [Nat.sub_zero, Nat.sub_zero, ← pump_of_pos r (by omega)] at key
    · intro m hm hmv h
      refine hno (v.take m) ?_ (List.take_prefix m v) ⟨.D, h, accepting_iff.2 (Or.inr rfl)⟩
      intro e
      have := congrArg List.length e
      rw [List.length_take, List.length_nil] at this
      omega
  · rintro rfl
    refine ⟨?_, ⟨.D, ?_, accepting_iff.2 (Or.inr rfl)⟩, ?_⟩
    · rw [pump_of_pos r (by omega)]
      simp
    · change (aut r s).run (pst 0) (pump r s) = some .D
      rw [run_pst_pump s (by omega), pst_of_le (by omega)]
    · rintro v' - hpre ⟨qa, hrun, hacc⟩
      obtain ⟨j', hj', hrun'⟩ := run_cst_prefix_pump (s := s) hr hpre
      change (aut r s).run (cst 0) v' = some qa at hrun
      rw [hrun'] at hrun
      cases hrun
      exact absurd (accepting_cst.1 hacc) (by omega)

/-- The last `r s` bytes of the shortest refuting input are the word `v_{P_0, C_0}` of Lemma 7. -/
theorem isShortestExit_pump (hr : 1 ≤ r) (hs : 1 ≤ s) :
    (aut r s).IsShortestExit (pst 0) (some (cst 0)) (pump r s) :=
  ⟨(exit_iff hr hs).2 rfl, fun v' h ↦ by rw [(exit_iff hr hs).1 h]⟩

/-! ### The number of states and the length -/

/-- For every number `n ≥ 5` of states, `r = ⌊(n - 3) / 2⌋` and `s = ⌈(n - 3) / 2⌉` are at least `1`
and give `r + s + 3 = n` and `r s = ⌊(n - 3)² / 4⌋`. -/
theorem choice_of_r_s {n : ℕ} (hn : 5 ≤ n) :
    1 ≤ (n - 3) / 2 ∧ 1 ≤ (n - 3 + 1) / 2 ∧ (n - 3) / 2 + (n - 3 + 1) / 2 + 3 = n ∧
      (n - 3) / 2 * ((n - 3 + 1) / 2) = (n - 3) ^ 2 / 4 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [Nat.add_sub_cancel]
  refine ⟨by omega, by omega, by omega, ?_⟩
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · rw [show 2 * k / 2 = k by omega, show (2 * k + 1) / 2 = k by omega,
      show (2 * k) ^ 2 = 4 * (k * k) by ring,
      Nat.mul_div_cancel_left _ (by omega)]
  · rw [show (2 * k + 1) / 2 = k by omega, show (2 * k + 1 + 1) / 2 = k + 1 by omega,
      show (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 by ring]
    omega

/-- The quadratic family, for every number `n ≥ 5` of states: with `r = ⌊(n - 3) / 2⌋` and
`s = ⌈(n - 3) / 2⌉` the automaton has `n` states, and a shortest completely tokenizable input with
an occurrence of `x y` at which the token containing the window's last byte does not begin at the
origin `0` has `⌊(n - 3)² / 4⌋ + 2` bytes. -/
theorem isLeast_refuting_of_states {n : ℕ} (hn : 5 ≤ n) :
    Nat.card (St ((n - 3) / 2) ((n - 3 + 1) / 2)) = n ∧
      IsLeast {l | ∃ u v : List Letter,
        (aut ((n - 3) / 2) ((n - 3 + 1) / 2)).Complete (u ++ [Letter.x, .y] ++ v) ∧
        ¬ (aut ((n - 3) / 2) ((n - 3 + 1) / 2)).Covers (u ++ [Letter.x, .y] ++ v) (u.length + 0)
          (u.length + [Letter.x, Letter.y].length - 1) ∧
        (u ++ [Letter.x, .y] ++ v).length = l} ((n - 3) ^ 2 / 4 + 2) := by
  obtain ⟨h1, h2, h3, h4⟩ := choice_of_r_s hn
  rw [card_st, ← h4]
  exact ⟨h3, isLeast_refuting h1 h2⟩

/-! ### Instances -/

/-- At `r = s = 1` the automaton has five states and a shortest refuting input, `x y b`, has three
bytes. -/
theorem isLeast_refuting_one_one :
    Nat.card (St 1 1) = 5 ∧
      IsLeast {l | ∃ u v : List Letter, (aut 1 1).Complete (u ++ [Letter.x, .y] ++ v) ∧
        ¬ (aut 1 1).Covers (u ++ [Letter.x, .y] ++ v) (u.length + 0)
          (u.length + [Letter.x, Letter.y].length - 1) ∧
        (u ++ [Letter.x, .y] ++ v).length = l} 3 :=
  ⟨card_st, isLeast_refuting (Nat.le_refl 1) (Nat.le_refl 1)⟩

/-- At `r = 2` and `s = 3` the automaton has eight states and a shortest refuting input has eight
bytes. -/
theorem isLeast_refuting_two_three :
    Nat.card (St 2 3) = 8 ∧
      IsLeast {l | ∃ u v : List Letter, (aut 2 3).Complete (u ++ [Letter.x, .y] ++ v) ∧
        ¬ (aut 2 3).Covers (u ++ [Letter.x, .y] ++ v) (u.length + 0)
          (u.length + [Letter.x, Letter.y].length - 1) ∧
        (u ++ [Letter.x, .y] ++ v).length = l} 8 :=
  ⟨card_st, isLeast_refuting (by omega) (by omega)⟩

open SplitWindows.Examples in
/-- The same by evaluation. At `r = s = 1` the input `x y b` is scanned as `x` and `y b`. At `r = 2`
and `s = 3` the input `x y (a b)^3` is scanned as `x` and `y (a b)^3`, the input `x y b` is one
token, and so is `x y a b a b b`, whose last five bytes lead `P_0` to `D` as well, the run from
`C_0` accepting at its end. -/
theorem instances_by_evaluation :
    (aut 1 1).tok [.x, .y, .b] = [((), 1), ((), 2)] ∧
      (aut 2 3).tok [.x, .y, .a, .b, .a, .b, .a, .b] = [((), 1), ((), 7)] ∧
      ¬ (aut 2 3).Covers [.x, .y, .a, .b, .a, .b, .a, .b] 0 1 ∧
      (aut 2 3).Covers [.x, .y, .b] 0 1 ∧
      (aut 2 3).tok [.x, .y, .a, .b, .a, .b, .b] = [((), 7)] := by
  decide

end Quadratic

end SplitWindows
