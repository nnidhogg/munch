module

public import Mathlib.NumberTheory.Chebyshev
public import SplitWindows.Factorization

/-!
# The reduction of Section 6.3

The reduction of Section 6.3, from the intersection non-emptiness of complete DFAs over two letters
to the existence of a model certificate, and the cycle instance of Section 6.4. The file holds the
source instance, the token automaton of Table 1 with the structural facts stated after it, Lemma 4
(Common word to window), Lemma 5 (Window to common word), Corollary 2 (Minimum length), the
correctness of the reduction as one equivalence, plain and witnessed, and the cycle sources with the
bound on the least common multiple of Theorem 6. No complexity class is formalized.
-/

@[expose] public section

namespace SplitWindows

namespace Reduction

open SplitPoints SplitPoints.Automaton

/-- The source instance: `m` complete deterministic automata over the two letters, a letter being a
`Bool`. Source `i` has the states `Q i`, the total transition function `δ i`, the start `s i` and
the accepting set `F i`. The paper numbers the sources from one and places source `i` behind the
header `H (i - 1)`; here they are numbered from zero and source `i` sits behind the header `H i`. -/
structure Sources (m : ℕ) where
  /-- The states of each source. -/
  Q : Fin m → Type
  /-- The total transition function of each source. -/
  δ : ∀ i, Q i → Bool → Q i
  /-- The start state of each source. -/
  s : ∀ i, Q i
  /-- The accepting states of each source. -/
  F : ∀ i, Set (Q i)

namespace Sources

variable {m : ℕ} (S : Sources m)

/-- The state source `i` reaches from `q` on the word `w`. -/
def srun (i : Fin m) (q : S.Q i) (w : List Bool) : S.Q i := w.foldl (S.δ i) q

/-- Source `i` accepts `w`. -/
def Acc (i : Fin m) (w : List Bool) : Prop := S.srun i (S.s i) w ∈ S.F i

/-- Every source accepts `w`. -/
def Common (w : List Bool) : Prop := ∀ i, S.Acc i w

/-- Every state of every source is reachable from its start. The paper keeps only such states. Here
it is a hypothesis, and only the liveness of every state of the token automaton needs it. -/
def Trim : Prop := ∀ i q, ∃ w, S.srun i (S.s i) w = q

end Sources

/-- The five symbols of the token automaton: the two source letters `a` and `b`, written `x false`
and `x true`, and `r`, `t` and `#`. -/
inductive Sym where
  /-- A source letter, `a` for `false` and `b` for `true`. -/
  | x (c : Bool)
  /-- The timer letter `r`. -/
  | r
  /-- The letter `t` that ends the block of `r`. -/
  | t
  /-- The closing letter `#`. -/
  | hash
  deriving DecidableEq

/-- The states of the token automaton: the root, the error state `E`, the guard `G`, the result
state `Y`, the timers `T 0` to `T m`, the headers `H 0` to `H m`, and a copy `C i q` of every state
of every source. -/
inductive St {m : ℕ} (S : Sources m) where
  /-- The root `q₀`. -/
  | root
  /-- The error state. -/
  | E
  /-- The guard. -/
  | G
  /-- The result state. -/
  | Y
  /-- The timer `T j`. -/
  | T (j : Fin (m + 1))
  /-- The header `H j`. -/
  | H (j : Fin (m + 1))
  /-- The copy `(i, q)` of the state `q` of source `i`. -/
  | C (i : Fin m) (q : S.Q i)

variable {m : ℕ} (S : Sources m)

open Classical in
/-- The transitions of Table 1, with the two transitions of the root given in the sentence before
it. An absent transition is `none`. -/
noncomputable def step : St S → Sym → Option (St S)
  | .root, .r => some (.H 0)
  | .root, .hash => some .Y
  | .root, .t => none
  | .root, .x _ => none
  | .E, .r => some (.T (Fin.last m))
  | .E, .t => some .E
  | .E, .hash => some .E
  | .E, .x _ => some .E
  | .G, .r => some (.T (Fin.last m))
  | .G, .t => some .E
  | .G, .hash => none
  | .G, .x _ => some .G
  | .Y, .r => some (.T (Fin.last m))
  | .Y, .t => some .E
  | .Y, .hash => some .E
  | .Y, .x _ => some .E
  | .T j, .r => some (.T ⟨j - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩)
  | .T j, .t => if (j : ℕ) = 0 then some .G else some .E
  | .T _, .hash => some .E
  | .T _, .x _ => some .E
  | .H j, .r => some (.H ⟨min (j + 1) m, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)
  | .H j, .t => if h : (j : ℕ) < m then some (.C ⟨j, h⟩ (S.s ⟨j, h⟩)) else some .G
  | .H _, .hash => some .E
  | .H _, .x _ => some .E
  | .C _ _, .r => some (.T (Fin.last m))
  | .C _ _, .t => some .E
  | .C i q, .hash => if q ∈ S.F i then none else some .E
  | .C i q, .x c => some (.C i (S.δ i q c))

/-- The token automaton of the reduction, with one token kind. The root is the only state that does
not accept. -/
noncomputable def aut : Automaton Sym (St S) Unit where
  step := step S
  init := .root
  accept
    | .root => none
    | _ => some ()

/-- The window without its last byte: `r^L t w`. -/
def stem (L : ℕ) (w : List Bool) : List Sym := List.replicate L Sym.r ++ Sym.t :: w.map Sym.x

/-- The window `r^L t w #`. -/
def block (L : ℕ) (w : List Bool) : List Sym := stem L w ++ [Sym.hash]

/-- The window `r^L t w #` is `r^L`, then `t`, then `w`, then `#`. -/
theorem block_eq (L : ℕ) (w : List Bool) :
    block L w = List.replicate L Sym.r ++ [Sym.t] ++ w.map Sym.x ++ [Sym.hash] := by
  simp [block, stem]

/-- The word `r^L t w` has `L + |w| + 1` bytes. -/
@[simp] theorem length_stem (L : ℕ) (w : List Bool) : (stem L w).length = L + w.length + 1 := by
  simp [stem]
  omega

/-- The window `r^L t w #` has `L + |w| + 2` bytes. -/
@[simp] theorem length_block (L : ℕ) (w : List Bool) : (block L w).length = L + w.length + 2 := by
  simp [block]

/-! ### The structural facts stated after Table 1 -/

/-- Nothing enters the root. -/
theorem step_ne_root {p p' : St S} {b : Sym} (h : (aut S).step p b = some p') : p' ≠ .root := by
  rintro rfl
  cases p <;> cases b <;> simp [aut, step] at h
  all_goals split at h <;> simp at h

/-- The root does not accept, and every other state does. -/
theorem accepting_iff {q : St S} : (aut S).Accepting q ↔ q ≠ .root := by
  cases q <;> simp [Accepting, aut]

/-- The root is not re-entrant, since no transition targets it. -/
theorem not_reEntrant : ¬ (aut S).ReEntrant := by
  intro h
  obtain ⟨q, a, -, hstep, -⟩ := reEntrant_iff_incoming.1 h
  exact step_ne_root S hstep rfl

/-- The rename is in force at the root and nowhere else. -/
theorem renames_iff {q : St S} : (aut S).Renames q ↔ q = .root :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, not_reEntrant S⟩⟩

/-- The root is live. -/
theorem live_root : (aut S).Live .root :=
  ⟨(aut S).reachable_init, [Sym.hash], .Y, rfl, (accepting_iff S).2 (by simp)⟩

/-- A transition from a live state leads to a live state: its target is reachable and accepts. -/
theorem live_of_step {p p' : St S} {b : Sym} (hp : (aut S).Live p)
    (h : (aut S).step p b = some p') :
    (aut S).Live p' :=
  ⟨hp.1.step h, ((accepting_iff S).2 (step_ne_root S h)).coAcc⟩

/-- A run from a live state ends at a live state. -/
theorem live_of_run {p p' : St S} {u : List Sym} (hp : (aut S).Live p)
    (h : (aut S).run p u = some p') :
    (aut S).Live p' := by
  induction u generalizing p with
  | nil =>
    cases h
    exact hp
  | cons a u ih =>
    obtain ⟨r, hr, hru⟩ := (aut S).run_cons_eq_some.1 h
    exact ih (live_of_step S hp hr) hru

/-- From a live state, the runs of the live subautomaton are the runs. -/
theorem liveRun_iff {p q : St S} {u : List Sym} (hp : (aut S).Live p) :
    (aut S).LiveRun p u q ↔ (aut S).run p u = some q :=
  ⟨LiveRun.run, fun h ↦ liveRun_of_run hp.1 h (live_of_run S hp h).2⟩

/-- The result state `Y` is live. -/
theorem live_Y : (aut S).Live .Y := live_of_step S (live_root S) (b := Sym.hash) rfl

/-- The error state `E` is live. -/
theorem live_E : (aut S).Live .E := live_of_step S (live_Y S) (b := Sym.hash) rfl

/-! ### Runs through the table -/

/-- The run over a single byte is its transition. -/
theorem run_single {p p' : St S} {b : Sym} (h : (aut S).step p b = some p') :
    (aut S).run p [b] = some p' :=
  (aut S).run_cons_eq_some.2 ⟨p', h, rfl⟩

/-- The timer `T j` reads `r^n` to `T (j - n)`, with truncated subtraction. -/
theorem run_T_r (j : Fin (m + 1)) (n : ℕ) :
    (aut S).run (.T j) (List.replicate n Sym.r) =
      some (.T ⟨j - n, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩) := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, run_cons_eq_some]
    refine ⟨_, rfl, ?_⟩
    rw [ih]
    simp only [Option.some.injEq, St.T.injEq, Fin.mk.injEq]
    omega

/-- The header `H j` reads `r^n` to `H (min (j + n) m)`. -/
theorem run_H_r (j : Fin (m + 1)) (n : ℕ) :
    (aut S).run (.H j) (List.replicate n Sym.r) =
      some (.H ⟨min (j + n) m, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩) := by
  induction n generalizing j with
  | zero =>
    simp only [List.replicate_zero, run_nil, Option.some.injEq, St.H.injEq, Fin.ext_iff]
    omega
  | succ n ih =>
    rw [List.replicate_succ, run_cons_eq_some]
    refine ⟨_, rfl, ?_⟩
    rw [ih]
    simp only [Option.some.injEq, St.H.injEq, Fin.mk.injEq]
    omega

/-- The root reads `r^(n+1)` to the header `H (min n m)`. -/
theorem run_root_r (n : ℕ) :
    (aut S).run .root (List.replicate (n + 1) Sym.r) =
      some (.H ⟨min n m, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩) := by
  rw [List.replicate_succ, run_cons_eq_some]
  refine ⟨_, rfl, ?_⟩
  rw [run_H_r]
  simp

/-- Every state is at the guard after `r^(m+1) t`. -/
theorem run_block (p : St S) :
    (aut S).run p (List.replicate (m + 1) Sym.r ++ [Sym.t]) = some .G := by
  have hT : (aut S).run (.T (Fin.last m)) (List.replicate m Sym.r ++ [Sym.t]) = some .G := by
    rw [run_append_eq_some]
    exact ⟨_, run_T_r S _ _, run_single S (by simp [aut, step])⟩
  rw [run_append_eq_some]
  cases p with
  | root => exact ⟨_, run_root_r S m, run_single S (by simp [aut, step])⟩
  | H j =>
    refine ⟨_, run_H_r S j (m + 1), run_single S ?_⟩
    have : ¬ min ((j : ℕ) + (m + 1)) m < m := by omega
    simp [aut, step, this]
  | T j =>
    refine ⟨_, run_T_r S j (m + 1), run_single S ?_⟩
    have : (j : ℕ) - (m + 1) = 0 := by omega
    simp [aut, step, this]
  | E =>
    exact (aut S).run_append_eq_some.1
      (by rw [List.replicate_succ]; exact (aut S).run_cons_eq_some.2 ⟨_, rfl, hT⟩)
  | G =>
    exact (aut S).run_append_eq_some.1
      (by rw [List.replicate_succ]; exact (aut S).run_cons_eq_some.2 ⟨_, rfl, hT⟩)
  | Y =>
    exact (aut S).run_append_eq_some.1
      (by rw [List.replicate_succ]; exact (aut S).run_cons_eq_some.2 ⟨_, rfl, hT⟩)
  | C i q =>
    exact (aut S).run_append_eq_some.1
      (by rw [List.replicate_succ]; exact (aut S).run_cons_eq_some.2 ⟨_, rfl, hT⟩)

/-- The guard keeps itself on every word of source letters. -/
theorem run_G_x (w : List Bool) : (aut S).run .G (w.map Sym.x) = some .G := by
  induction w with
  | nil => rfl
  | cons c w ih => exact (aut S).run_cons_eq_some.2 ⟨_, rfl, ih⟩

/-- The copy `C i q` reads a word `w` of source letters to the copy of the state source `i` reaches
from `q` on `w`. -/
theorem run_C_x (i : Fin m) (q : S.Q i) (w : List Bool) :
    (aut S).run (.C i q) (w.map Sym.x) = some (.C i (S.srun i q w)) := by
  induction w generalizing q with
  | nil => rfl
  | cons c w ih => exact (aut S).run_cons_eq_some.2 ⟨_, rfl, ih _⟩

/-- Every state is at the guard after `r^(m+1) t w`. -/
theorem run_stem (p : St S) (w : List Bool) : (aut S).run p (stem (m + 1) w) = some .G := by
  have h : stem (m + 1) w =
    (List.replicate (m + 1) Sym.r ++ [Sym.t]) ++ w.map Sym.x := by simp [stem]
  rw [h, run_append_eq_some]
  exact ⟨_, run_block S p, run_G_x S w⟩

/-- The root reaches the copy of source `i` at the state the source reaches on `w`, reading
`r^(i+1) t w`. -/
theorem run_head (i : Fin m) (w : List Bool) :
    (aut S).run .root (stem (i + 1) w) = some (.C i (S.srun i (S.s i) w)) := by
  rw [stem, run_append_eq_some]
  refine ⟨_, run_root_r S i, (aut S).run_cons_eq_some.2 ⟨.C i (S.s i), ?_, run_C_x S i _ w⟩⟩
  have h2 : (i : ℕ) < m := i.isLt
  simp [aut, step, h2]

/-- No run from the root over a word that begins with `t` is defined. -/
theorem run_root_t {u : List Sym} {q : St S} : (aut S).run .root (Sym.t :: u) ≠ some q := by
  intro h
  obtain ⟨_, hr, -⟩ := (aut S).run_cons_eq_some.1 h
  simp [aut, step] at hr

/-- No run from the root over a word that begins with a source letter is defined. -/
theorem run_root_x {c : Bool} {u : List Sym} {q : St S} :
    (aut S).run .root (Sym.x c :: u) ≠ some q := by
  intro h
  obtain ⟨_, hr, -⟩ := (aut S).run_cons_eq_some.1 h
  simp [aut, step] at hr

/-- Every state is live when every source state is reachable. -/
theorem live_all (hS : S.Trim) (q : St S) : (aut S).Live q := by
  cases q with
  | root => exact live_root S
  | E => exact live_E S
  | Y => exact live_Y S
  | G => exact live_of_run S (live_root S) (run_block S _)
  | H j =>
    refine live_of_run S (live_root S) (u := List.replicate (j + 1) Sym.r) ?_
    rw [run_root_r]
    simp only [Option.some.injEq, St.H.injEq, Fin.ext_iff]
    omega
  | T j =>
    refine live_of_run S (live_E S) (u := List.replicate (1 + (m - j)) Sym.r) ?_
    rw [← List.replicate_append_replicate, run_append_eq_some]
    refine ⟨.T (Fin.last m), rfl, ?_⟩
    rw [run_T_r]
    simp only [Option.some.injEq, St.T.injEq, Fin.ext_iff, Fin.val_last]
    omega
  | C i q =>
    obtain ⟨w, rfl⟩ := hS i q
    exact live_of_run S (live_root S) (run_head S i w)

/-! ### The cloud of the token automaton -/

/-- The empty cloud stays empty. -/
theorem cloudAux_empty (j : ℕ) (z : List Sym) : (aut S).cloudAux ∅ j z = ∅ := by
  induction z generalizing j with
  | nil => rfl
  | cons c z ih => rw [cloudAux, cloudStep_empty, ih]

/-- The cloud after a prefix of a window with a non-empty cloud is non-empty. -/
theorem nonempty_of_append {U z : List Sym} (h : ((aut S).cloud (U ++ z)).Nonempty) :
    ((aut S).cloud U).Nonempty := by
  rw [Set.nonempty_iff_ne_empty] at h ⊢
  intro hU
  apply h
  rw [cloud, cloudAux_append]
  change (aut S).cloudAux ((aut S).cloud U) _ z = ∅
  rw [hU, cloudAux_empty]

/-- After the first byte no pair is at the root. -/
theorem root_notMem {U : List Sym} (hU : U ≠ []) {ω : Option ℕ} :
    (St.root, ω) ∉ (aut S).cloud U := by
  induction U using List.reverseRecOn with
  | nil => exact absurd rfl hU
  | append_singleton U c _ =>
    rw [cloud_snoc, mem_cloudStep]
    rintro (⟨q, ω', -, hstep, -⟩ | ⟨-, hstep, -⟩)
    · exact step_ne_root S hstep rfl
    · exact step_ne_root S hstep rfl

/-- The second fact about the table: the gate of a non-empty cloud is open. -/
theorem gate_of_nonempty {U : List Sym} (h : ((aut S).cloud U).Nonempty) :
    (aut S).Gate ((aut S).cloud U) := by
  by_cases hU : U = []
  · subst hU
    exact gate_cloud₀ (live_E S)
  · obtain ⟨⟨q, ω⟩, hmem⟩ := h
    refine ⟨(q, ω), hmem, (accepting_iff S).2 ?_⟩
    rintro rfl
    exact root_notMem S hU hmem

/-- A pair at a non-root state follows the table with its origin for as long as its run is defined.
-/
theorem mem_cloud_append {U z : List Sym} {q q' : St S} {ω : Option ℕ}
    (h : (q, ω) ∈ (aut S).cloud U) (hq : q ≠ .root) (hrun : (aut S).run q z = some q') :
    (q', ω) ∈ (aut S).cloud (U ++ z) := by
  induction z generalizing U q with
  | nil =>
    cases hrun
    simpa using h
  | cons c z ih =>
    obtain ⟨r, hr, hru⟩ := (aut S).run_cons_eq_some.1 hrun
    have hmem : (r, ω) ∈ (aut S).cloud (U ++ [c]) := by
      rw [cloud_snoc, mem_cloudStep]
      exact Or.inl ⟨q, ω, h, hr, live_of_step S (live_of_mem_cloud h) hr,
        Or.inr ⟨fun hren ↦ hq hren.1, rfl⟩⟩
    have := ih hmem (step_ne_root S hr) hru
    rwa [List.append_assoc, List.singleton_append] at this

/-- The seed in closed form: when the cloud of `A ++ B` is non-empty and the root reads the
non-empty `B` to `q`, the pair `(q, |A|)` is in that cloud. -/
theorem mem_cloud_seed {A B : List Sym} {q : St S} (hne : ((aut S).cloud (A ++ B)).Nonempty)
    (hB : B ≠ []) (hrun : (aut S).run .root B = some q) :
    (q, some A.length) ∈ (aut S).cloud (A ++ B) := by
  refine mem_cloud_some.2 ⟨?_, ?_, ?_⟩
  · have := List.length_pos_iff.2 hB
    simp only [List.length_append]
    omega
  · rw [List.drop_left]
    exact (liveRun_iff S (live_root S)).2 hrun
  · rw [List.take_left]
    exact gate_of_nonempty S (nonempty_of_append S hne)

/-! ### Lemma 4 (Common word to window) -/

/-- Before the last byte of the window of Lemma 4, every pair sits at a state without a transition
on `#`: the guard, or a source copy at an accepting state. -/
theorem die_forward {w : List Bool} (hw : S.Common w) {q : St S} {ω : Option ℕ}
    (h : (q, ω) ∈ (aut S).cloud (stem (m + 1) w)) : (aut S).step q Sym.hash = none := by
  cases ω with
  | none =>
    obtain ⟨p, -, hrun, -⟩ := mem_cloud_none.1 h
    have := hrun.run
    rw [run_stem] at this
    cases this
    rfl
  | some o =>
    obtain ⟨ho, hrun, -⟩ := mem_cloud_some.1 h
    have hrun := hrun.run
    rw [length_stem] at ho
    rcases Nat.lt_or_ge m o with hlt | hle
    · exfalso
      obtain ⟨e, rfl⟩ : ∃ e, o = m + 1 + e := ⟨o - (m + 1), by omega⟩
      have hd : (stem (m + 1) w).drop (m + 1 + e) = (Sym.t :: w.map Sym.x).drop e := by
        simp [stem, List.drop_append]
      rw [hd] at hrun
      cases e with
      | zero => exact run_root_t S hrun
      | succ e =>
        have he : e < w.length := by omega
        rw [List.drop_succ_cons, ← List.map_drop,
          List.drop_eq_getElem_cons he, List.map_cons] at hrun
        exact run_root_x S hrun
    · cases o with
      | zero =>
        rw [List.drop_zero, run_stem] at hrun
        cases hrun
        rfl
      | succ o =>
        have hd : (stem (m + 1) w).drop (o + 1) = stem (m - o - 1 + 1) w := by
          have h1 : m + 1 - (o + 1) = m - o - 1 + 1 := by omega
          have h2 : o - m = 0 := by omega
          simp [stem, List.drop_append, h1, h2]
        have hi : m - o - 1 < m := by omega
        rw [hd] at hrun
        have := (run_head S ⟨m - o - 1, hi⟩ w).symm.trans hrun
        cases this
        have hacc : S.srun ⟨m - o - 1, hi⟩ (S.s _) w ∈ S.F _ := hw _
        simp [aut, step, hacc]

/-- The final cloud of the window of Lemma 4 is the single pair `(Y, |W| - 1)`. -/
theorem cloud_forward {w : List Bool} (hw : S.Common w) :
    (aut S).cloud (block (m + 1) w) = {(St.Y, some (stem (m + 1) w).length)} := by
  have hmem : (St.G, none) ∈ (aut S).cloud (stem (m + 1) w) :=
    mem_cloud_none.2
      ⟨.E, live_E S, (liveRun_iff S (live_E S)).2 (run_stem S _ w), fun _ h ↦ by cases h⟩
  ext ⟨q, ω⟩
  rw [block, cloud_snoc, mem_cloudStep, Set.mem_singleton_iff]
  constructor
  · rintro (⟨q', ω', hq', hstep, -⟩ | ⟨-, hstep, -, hω⟩)
    · rw [die_forward S hw hq'] at hstep
      cases hstep
    · have hq : St.Y = q := Option.some.inj hstep
      have hω' : ω = some (stem (m + 1) w).length := hω
      rw [← hq, hω']
  · intro h
    cases h
    exact Or.inr ⟨gate_of_nonempty S ⟨_, hmem⟩, rfl, live_Y S, rfl⟩

/-- Lemma 4 (Common word to window), first claim: if every source accepts `w`, the window
`r^(m+1) t w #` is model-certified at its last byte. -/
theorem common_word_to_window {w : List Bool} (hw : S.Common w) :
    (aut S).ModelCertifies (block (m + 1) w) ((block (m + 1) w).length - 1) := by
  have hlen : (block (m + 1) w).length - 1 = (stem (m + 1) w).length := by simp
  rw [hlen, ModelCertifies, cloud_forward S hw]
  refine ⟨Set.singleton_nonempty _, by simp, fun p hp ↦ ?_⟩
  rw [Set.mem_singleton_iff.1 hp]

/-- Lemma 4, second claim: the window scans as two tokens, the first of length `|W| - 1` and the
second its final byte. This holds for every word `w`, accepted or not. -/
theorem tok_block (w : List Bool) :
    (aut S).tok (block (m + 1) w) = [((), (block (m + 1) w).length - 1), ((), 1)] := by
  have hlen : (block (m + 1) w).length - 1 = (stem (m + 1) w).length := by simp
  have hl : (aut S).LongestMatch (block (m + 1) w) (stem (m + 1) w).length () := by
    refine ⟨⟨by simp, by simp, .G, ?_, rfl⟩, fun n t' hm ↦ ?_⟩
    · rw [block, List.take_left]
      exact run_stem S _ w
    · obtain ⟨-, hn, qa, hrun, -⟩ := hm
      by_contra hgt
      rw [List.take_of_length_le
        (by rw [length_block] at hn ⊢; rw [length_stem] at hgt; omega), block,
        run_append_eq_some] at hrun
      obtain ⟨p, hp, hlast⟩ := hrun
      rw [run_stem] at hp
      cases hp
      obtain ⟨_, hstep, -⟩ := (aut S).run_cons_eq_some.1 hlast
      simp [aut, step] at hstep
  have hone : (aut S).tok [Sym.hash] = [((), 1)] :=
    tok_single (A := aut S) (w := [Sym.hash]) (qa := .Y) (by simp) rfl rfl
  rw [tok_of_longestMatch hl, hlen]
  have hd : (block (m + 1) w).drop (stem (m + 1) w).length =
    [Sym.hash] := by rw [block, List.drop_left]
  rw [hd, hone]

/-- Lemma 4, second claim: the window is completely tokenizable. -/
theorem complete_block (w : List Bool) : (aut S).Complete (block (m + 1) w) := by
  simp [Complete, con, tok_block]

/-- The window `r^(m+1) t w #` occurs. -/
theorem occurs_block (w : List Bool) : (aut S).Occurs (block (m + 1) w) :=
  ⟨[], [], by simpa using complete_block S w⟩

/-- The window of Lemma 4 is a witnessed certified split window, by Theorem 1. -/
theorem witnessed_block {w : List Bool} (hw : S.Common w) :
    (aut S).Witnessed (block (m + 1) w) ((block (m + 1) w).length - 1) :=
  ⟨(common_word_to_window S hw).certifiedWindow, occurs_block S w⟩

/-! ### Lemma 5 (Window to common word) -/

/-- Every state other than the root reads every byte other than `#`. -/
theorem step_total {q : St S} {c : Sym} (hq : q ≠ .root) (hc : c ≠ Sym.hash) :
    ∃ q', (aut S).step q c = some q' := by
  cases q <;> cases c <;> simp [aut, step] at hq hc ⊢
  all_goals split <;> simp

/-- The error state reads every byte. -/
theorem step_E (c : Sym) : ∃ q', (aut S).step .E c = some q' := by
  cases c <;> exact ⟨_, rfl⟩

/-- The byte `#` leads only to `E` or to `Y`. -/
theorem step_hash {p q : St S} (h : (aut S).step p Sym.hash = some q) : q = .E ∨ q = .Y := by
  cases p <;>
    simp only [aut, step, Option.some.injEq, reduceCtorEq, Option.ite_none_left_eq_some] at h
  all_goals first | exact Or.inl h.symm | exact Or.inr h.symm | exact Or.inl h.2.symm

/-- The first step of Lemma 5: when the cloud is certified after the byte `c` and was not certified
before it, the byte is `#`, the origin is its offset, and every pair of the cloud before it sits at
a state without a transition on `#`. -/
theorem last_byte {V : List Sym} {c : Sym} {o : ℕ} (hV : ¬ ∃ o, (aut S).ModelCertifies V o)
    (h : (aut S).ModelCertifies (V ++ [c]) o) :
    c = Sym.hash ∧ o = V.length ∧ ((aut S).cloud V).Nonempty ∧
      ∀ q ω, (q, ω) ∈ (aut S).cloud V → (aut S).step q Sym.hash = none := by
  obtain ⟨hne, -, hall⟩ := h
  have hneV := nonempty_of_append S hne
  have surv : ∀ q ω q', (q, ω) ∈ (aut S).cloud V → q ≠ .root →
    (aut S).step q c = some q' → ω = some o :=
    fun q ω q' hmem hq hstep ↦ hall _ (mem_cloud_append S hmem hq (run_single S hstep))
  have hVne : V ≠ [] := by
    rintro rfl
    obtain ⟨q', hq'⟩ := step_E S c
    have := surv .E none q' ⟨live_E S, rfl⟩ (by simp) hq'
    cases this
  have hroot : ∀ q ω, (q, ω) ∈ (aut S).cloud V → q ≠ .root := by
    rintro q ω hmem rfl
    exact root_notMem S hVne hmem
  have hc : c = Sym.hash := by
    by_contra hc
    apply hV
    have key : ∀ q ω, (q, ω) ∈ (aut S).cloud V → ω = some o := by
      intro q ω hmem
      obtain ⟨q', hq'⟩ := step_total S (hroot q ω hmem) hc
      exact surv q ω q' hmem (hroot q ω hmem) hq'
    obtain ⟨⟨q0, ω0⟩, h0⟩ := hneV
    have hω0 := key q0 ω0 h0
    subst hω0
    exact ⟨o, ⟨_, h0⟩, origin_lt_of_mem_cloud h0, fun p hp ↦ key p.1 p.2 hp⟩
  subst hc
  have hY : (St.Y, some V.length) ∈ (aut S).cloud (V ++ [Sym.hash]) := by
    rw [cloud_snoc]
    exact Or.inr ⟨gate_of_nonempty S hneV, rfl, live_Y S, rfl⟩
  refine ⟨rfl, (Option.some.inj (hall _ hY)).symm, hneV, fun q ω hmem ↦ ?_⟩
  cases hstep : (aut S).step q Sym.hash with
  | none => rfl
  | some q' =>
    have hω := surv q ω q' hmem (hroot q ω hmem) hstep
    subst hω
    have h1 := origin_lt_of_mem_cloud hmem
    have h2 : V.length = o := Option.some.inj (hall _ hY)
    omega

/-- The sentinel: a non-empty cloud has, after the last `#` of its window or at its start, a pair at
`E` or `Y`. -/
theorem sentinel (V : List Sym) (hne : ((aut S).cloud V).Nonempty) :
    ∃ (U z : List Sym) (q : St S) (ω : Option ℕ),
      V = U ++ z ∧ Sym.hash ∉ z ∧ (q, ω) ∈ (aut S).cloud U ∧ (q = .E ∨ q = .Y) := by
  induction V using List.reverseRecOn with
  | nil => exact ⟨[], [], .E, none, rfl, by simp, ⟨live_E S, rfl⟩, Or.inl rfl⟩
  | append_singleton V c ih =>
    by_cases hc : c = Sym.hash
    · subst hc
      obtain ⟨⟨q, ω⟩, hmem⟩ := hne
      refine ⟨V ++ [Sym.hash], [], q, ω, by simp, by simp, hmem, ?_⟩
      rw [cloud_snoc, mem_cloudStep] at hmem
      rcases hmem with ⟨q0, ω0, -, hstep, -⟩ | ⟨-, hstep, -⟩
      · exact step_hash S hstep
      · exact step_hash S hstep
    · obtain ⟨U, z, q, ω, rfl, hz, hmem, hq⟩ := ih (nonempty_of_append S hne)
      refine ⟨U, z ++ [c], q, ω, by simp, ?_, hmem, hq⟩
      simp only [List.mem_append, List.mem_singleton, not_or]
      exact ⟨hz, fun h ↦ hc h.symm⟩

/-- What the word read says about the state of a pair that started at `E` or `Y` and has read no
`#`: at the guard the word ends in `r^L t w` with `L ≥ m + 1`, at the timer `T j` it ends in at
least `m + 1 - j` bytes `r`, and the pair is at no header and no source copy. -/
def Shape (z : List Sym) : St S → Prop
  | .G => ∃ (P : List Sym) (L : ℕ) (w : List Bool), z = P ++ stem L w ∧ m + 1 ≤ L
  | .T j => ∃ (P : List Sym) (L : ℕ), z = P ++ List.replicate L Sym.r ∧ m + 1 ≤ L + j
  | .E => True
  | .Y => True
  | .root => False
  | .H _ => False
  | .C _ _ => False

/-- The sentinel's run: from `E` or `Y`, a word without `#` is read to the end, to a state of the
stated shape. -/
theorem low_run {q₁ : St S} (hq₁ : q₁ = .E ∨ q₁ = .Y) (z : List Sym) (hz : Sym.hash ∉ z) :
    ∃ q, (aut S).run q₁ z = some q ∧ Shape S z q := by
  induction z using List.reverseRecOn with
  | nil => rcases hq₁ with rfl | rfl <;> exact ⟨_, rfl, trivial⟩
  | append_singleton z c ih =>
    obtain ⟨q, hrun, hsh⟩ := ih (fun h ↦ hz (by simp [h]))
    have hc : c ≠ Sym.hash := fun h ↦ hz (by simp [h])
    suffices ∃ q', (aut S).step q c = some q' ∧ Shape S (z ++ [c]) q' by
      obtain ⟨q', hs, hsh'⟩ := this
      exact ⟨q', (aut S).run_append_eq_some.2 ⟨q, hrun, run_single S hs⟩, hsh'⟩
    have hT : Shape S (z ++ [Sym.r]) (.T (Fin.last m)) := ⟨z, 1, rfl, by simp⟩
    cases q with
    | root => exact hsh.elim
    | H j => exact hsh.elim
    | C i q => exact hsh.elim
    | E =>
      cases c with
      | x c => exact ⟨.E, rfl, trivial⟩
      | r => exact ⟨_, rfl, hT⟩
      | t => exact ⟨.E, rfl, trivial⟩
      | hash => exact absurd rfl hc
    | Y =>
      cases c with
      | x c => exact ⟨.E, rfl, trivial⟩
      | r => exact ⟨_, rfl, hT⟩
      | t => exact ⟨.E, rfl, trivial⟩
      | hash => exact absurd rfl hc
    | G =>
      obtain ⟨P, L, w, rfl, hL⟩ := hsh
      cases c with
      | x c => exact ⟨.G, rfl, P, L, w ++ [c], by simp [stem], hL⟩
      | r => exact ⟨_, rfl, hT⟩
      | t => exact ⟨.E, rfl, trivial⟩
      | hash => exact absurd rfl hc
    | T j =>
      obtain ⟨P, L, rfl, hL⟩ := hsh
      cases c with
      | x c => exact ⟨.E, rfl, trivial⟩
      | r =>
        refine ⟨_, rfl, P, L + 1, by simp [List.replicate_succ'], ?_⟩
        change m + 1 ≤ L + 1 + ((j : ℕ) - 1)
        omega
      | t =>
        by_cases hj : (j : ℕ) = 0
        · exact ⟨.G, by simp [aut, step, hj], P, L, [], by simp [stem], by omega⟩
        · exact ⟨.E, by simp [aut, step, hj], trivial⟩
      | hash => exact absurd rfl hc

/-- The rest of Lemma 5: a non-empty cloud whose every pair sits at a state without a transition on
`#` has a window that ends in `r^L t w` with `L ≥ m + 1` and `w` accepted by every source. The
sentinel gives the suffix, and the pairs born at the root during the last `m` bytes `r` give the
acceptance. -/
theorem shape_of_die {V : List Sym} (hne : ((aut S).cloud V).Nonempty)
    (hdie : ∀ q ω, (q, ω) ∈ (aut S).cloud V → (aut S).step q Sym.hash = none) :
    ∃ (P : List Sym) (L : ℕ) (w : List Bool), V = P ++ stem L w ∧ m + 1 ≤ L ∧ S.Common w := by
  obtain ⟨U, z, q, ω, rfl, hz, hmem, hq⟩ := sentinel S V hne
  obtain ⟨q', hrun, hsh⟩ := low_run S hq z hz
  have hq0 : q ≠ .root := by rcases hq with rfl | rfl <;> simp
  have hstep := hdie q' ω (mem_cloud_append S hmem hq0 hrun)
  cases q' with
  | root => exact hsh.elim
  | H j => exact hsh.elim
  | C i q => exact hsh.elim
  | E => simp [aut, step] at hstep
  | Y => simp [aut, step] at hstep
  | T j => simp [aut, step] at hstep
  | G =>
    obtain ⟨P, L, w, rfl, hL⟩ := hsh
    refine ⟨U ++ P, L, w, by simp, hL, fun i ↦ ?_⟩
    have hi : (i : ℕ) < m := i.isLt
    have hsplit : U ++ (P ++ stem L w) =
      (U ++ P ++ List.replicate (L - (i + 1)) Sym.r) ++ stem (i + 1) w := by
      have hrep : List.replicate L Sym.r =
          List.replicate (L - (i + 1)) Sym.r ++ List.replicate (i + 1) Sym.r := by
        rw [List.replicate_append_replicate]
        congr 1
        omega
      rw [stem, stem, hrep]
      simp only [List.append_assoc]
    rw [hsplit] at hne hdie
    have hpair := hdie _ _ (mem_cloud_seed S hne (by simp [stem]) (run_head S i w))
    by_contra hacc
    have hacc' : S.srun i (S.s i) w ∉ S.F i := hacc
    simp [aut, step, hacc'] at hpair

/-- Lemma 5 (Window to common word): if the model certifies a window, it certifies a prefix of it of
the form `P r^L t w #` at its last byte, with `L ≥ m + 1` and `w` accepted by every source. -/
theorem window_to_common_word {W : List Sym} (h : ∃ o, (aut S).ModelCertifies W o) :
    ∃ (P : List Sym) (L : ℕ) (w : List Bool), P ++ block L w <+: W ∧
      (aut S).ModelCertifies (P ++ block L w)
        ((P ++ block L w).length - 1) ∧ m + 1 ≤ L ∧ S.Common w := by
  induction W using List.reverseRecOn with
  | nil =>
    obtain ⟨o, -, ho, -⟩ := h
    simp at ho
  | append_singleton V c ih =>
    by_cases hV : ∃ o, (aut S).ModelCertifies V o
    · obtain ⟨P, L, w, hpre, rest⟩ := ih hV
      exact ⟨P, L, w, hpre.trans (List.prefix_append V [c]), rest⟩
    · obtain ⟨o, ho⟩ := h
      obtain ⟨rfl, rfl, hne, hdie⟩ := last_byte S hV ho
      obtain ⟨P, L, w, rfl, hL, hw⟩ := shape_of_die S hne hdie
      have e : P ++ block L w = P ++ stem L w ++ [Sym.hash] := by simp [block]
      refine ⟨P, L, w, by rw [e], ?_, hL, hw⟩
      rw [e]
      simpa using ho

/-! ### The correctness of the reduction and Corollary 2 -/

/-- The reduction is correct: the token automaton has a model certificate exactly when some word is
accepted by every source. -/
theorem exists_modelCertifies_iff : (∃ W o, (aut S).ModelCertifies W o) ↔ ∃ w, S.Common w := by
  constructor
  · rintro ⟨W, h⟩
    obtain ⟨-, -, w, -, -, -, hw⟩ := window_to_common_word S h
    exact ⟨w, hw⟩
  · rintro ⟨w, hw⟩
    exact ⟨_, _, common_word_to_window S hw⟩

/-- The reduction is correct for the witnessed question as well: the token automaton has a model
certificate whose window occurs in a completely tokenizable input exactly when some word is accepted
by every source. -/
theorem exists_witnessed_iff :
    (∃ W o, (aut S).ModelCertifies W o ∧ (aut S).Occurs W) ↔ ∃ w, S.Common w := by
  constructor
  · rintro ⟨W, o, h, -⟩
    exact (exists_modelCertifies_iff S).1 ⟨W, o, h⟩
  · rintro ⟨w, hw⟩
    exact ⟨_, _, common_word_to_window S hw, occurs_block S w⟩

/-- Every model-certified window is at least `m + 3` bytes longer than some word every source
accepts. -/
theorem length_ge {W : List Sym} (h : ∃ o, (aut S).ModelCertifies W o) :
    ∃ w, S.Common w ∧ w.length + m + 3 ≤ W.length := by
  obtain ⟨P, L, w, hpre, -, hL, hw⟩ := window_to_common_word S h
  refine ⟨w, hw, ?_⟩
  have := hpre.length_le
  simp only [List.length_append, length_block] at this
  omega

/-- Corollary 2 (Minimum length): if `ℓ` is the length of a shortest word every source accepts, then
a shortest model-certified window has length `ℓ + m + 3`, and so does a shortest one that occurs in
a completely tokenizable input. -/
theorem minimum_length {ℓ : ℕ} (hℓ : IsLeast {n | ∃ w, S.Common w ∧ w.length = n} ℓ) :
    IsLeast {n | ∃ W o, (aut S).ModelCertifies W o ∧ W.length = n} (ℓ + m + 3) ∧
      IsLeast {n | ∃ W o, (aut S).ModelCertifies W o ∧ (aut S).Occurs W ∧
        W.length = n} (ℓ + m + 3) := by
  obtain ⟨⟨w, hw, rfl⟩, hmin⟩ := hℓ
  have hlen : (block (m + 1) w).length = w.length + m + 3 := by
    rw [length_block]
    omega
  have hlow : ∀ W o, (aut S).ModelCertifies W o → w.length + m + 3 ≤ W.length := by
    intro W o h
    obtain ⟨w', hw', hle⟩ := length_ge S ⟨o, h⟩
    have := hmin ⟨w', hw', rfl⟩
    omega
  refine ⟨⟨⟨_, _, common_word_to_window S hw, hlen⟩, ?_⟩,
    ⟨⟨_, _, common_word_to_window S hw, occurs_block S w, hlen⟩, ?_⟩⟩
  · rintro n ⟨W, o, h, rfl⟩
    exact hlow W o h
  · rintro n ⟨W, o, h, -, rfl⟩
    exact hlow W o h

/-! ### The cycle instance of Section 6.4 -/

/-- The cycle sources: source `i`, counted from zero, is a cycle of `i + 1` states. It starts at
`0`, both letters advance by one modulo `i + 1`, and it accepts at the state `i` alone. -/
def cycle (m : ℕ) : Sources m where
  Q i := Fin (i + 1)
  δ i q _ := ⟨(q + 1) % (i + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
  s _ := ⟨0, Nat.succ_pos _⟩
  F i := {q | (q : ℕ) = i}

/-- Cycle source `i` reaches the state `(q + |w|) mod (i + 1)` from `q` on `w`. -/
theorem cycle_srun (m : ℕ) (i : Fin m) (q : Fin (i + 1)) (w : List Bool) :
    Fin.val (n := i + 1) ((cycle m).srun i q w) = (q + w.length) % (i + 1) := by
  induction w generalizing q with
  | nil => exact (Nat.mod_eq_of_lt q.isLt).symm
  | cons c w ih =>
    have h := ih ⟨(q + 1) % (i + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
    rw [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm (q : ℕ) w.length 1, ← Nat.mod_add_mod]
    exact h

/-- A cycle source accepts exactly the words whose length is `-1` modulo its number of states. -/
theorem cycle_acc (m : ℕ) (i : Fin m) (w : List Bool) :
    (cycle m).Acc i w ↔ (i : ℕ) + 1 ∣ w.length + 1 := by
  have h : (cycle m).Acc i w ↔ w.length % (i + 1) = i := by
    have := cycle_srun m i ⟨0, Nat.succ_pos _⟩ w
    rw [Nat.zero_add] at this
    rw [← this]
    rfl
  rw [h]
  have hdiv := Nat.mod_add_div w.length (i + 1)
  constructor
  · intro hmod
    refine ⟨w.length / (i + 1) + 1, ?_⟩
    rw [Nat.mul_add, Nat.mul_one]
    omega
  · rintro ⟨k, hk⟩
    cases k with
    | zero => omega
    | succ k =>
      rw [Nat.mul_add, Nat.mul_one] at hk
      have hw : w.length = (i + 1) * k + i := by omega
      rw [hw, Nat.mul_add_mod]
      exact Nat.mod_eq_of_lt (Nat.lt_succ_self _)

/-- A word every cycle source accepts has length `-1` modulo `lcm(1, …, m)`, and conversely. -/
theorem cycle_common (m : ℕ) (w : List Bool) :
    (cycle m).Common w ↔ Nat.lcmUpto m ∣ w.length + 1 := by
  rw [Nat.lcmUpto, Finset.lcm_dvd_iff]
  constructor
  · intro h b hb
    obtain ⟨hb1, hbm⟩ := Finset.mem_Icc.1 hb
    have := (cycle_acc m ⟨b - 1, by omega⟩ w).1 (h _)
    have hb' : b - 1 + 1 = b := by omega
    simpa [hb'] using this
  · intro h i
    exact (cycle_acc m i w).2 (h (i + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩))

/-- A shortest word every cycle source accepts has length `lcm(1, …, m) - 1`. -/
theorem cycle_least (m : ℕ) :
    IsLeast {n | ∃ w, (cycle m).Common w ∧ w.length = n} (Nat.lcmUpto m - 1) := by
  have hpos := Nat.lcmUpto_pos m
  constructor
  · refine ⟨List.replicate (Nat.lcmUpto m - 1) false, (cycle_common m _).2 ?_, by simp⟩
    rw [List.length_replicate, Nat.sub_add_cancel hpos]
  · rintro n ⟨w, hw, rfl⟩
    have := Nat.le_of_dvd (Nat.succ_pos _) ((cycle_common m w).1 hw)
    omega

/-- The long-window family: over the cycle sources, a shortest model-certified window of the token
automaton has length `lcm(1, …, m) + m + 2`, and so does a shortest one that occurs in a completely
tokenizable input. -/
theorem cycle_minimum_length (m : ℕ) :
    IsLeast {n | ∃ W o, (aut (cycle m)).ModelCertifies W o ∧ W.length = n} (Nat.lcmUpto m + m + 2) ∧
      IsLeast {n | ∃ W o, (aut (cycle m)).ModelCertifies W o ∧
        (aut (cycle m)).Occurs W ∧ W.length = n}
        (Nat.lcmUpto m + m + 2) := by
  have hpos := Nat.lcmUpto_pos m
  have h : Nat.lcmUpto m + m + 2 = Nat.lcmUpto m - 1 + m + 3 := by omega
  rw [h]
  exact minimum_length (cycle m) (cycle_least m)

/-- The bound of Theorem 6 on the least common multiple, which is in mathlib:
`2 ^ m ≤ (m + 1) lcm(1, …, m)`. -/
theorem two_pow_le_mul_lcmUpto (m : ℕ) : 2 ^ m ≤ (m + 1) * Nat.lcmUpto m :=
  Chebyshev.two_pow_le_mul_lcmUpto m

/-- The bound of Theorem 6 on the shortest window of the family, `R_m ≥ 2 ^ m / (m + 1) + m + 2`,
cleared of the division. -/
theorem two_pow_le_mul_window (m : ℕ) :
    2 ^ m + (m + 1) * (m + 2) ≤ (m + 1) * (Nat.lcmUpto m + m + 2) := by
  have := two_pow_le_mul_lcmUpto m
  rw [Nat.add_assoc, Nat.mul_add (m + 1) (Nat.lcmUpto m) (m + 2)]
  omega

end Reduction

end SplitWindows
