module

public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.SetTheory.Cardinal.Finite
public import SplitWindows.Examples
public import SplitWindows.Profile
public import SplitWindows.Scan

/-!
# Lemma 7, short contexts

Lemma 7 (Short contexts) of Section 10 and what follows from it: the two lists of short words, which
do not depend on the window, their length bounds, the three claims of the lemma, the length bounds
of Theorem 13, and the decision of the questions about a given window through the lists, which opens
the membership proofs of Proposition 3 and of Appendix A.

The run `δ(b, w)` from a state or `⊥` is `runOpt b w`, with `none` for `⊥`. The lists are given by a
choice of the shortest words, a `ShortContexts`, and every statement holds for every choice.
-/

@[expose] public section

namespace SplitPoints

namespace Automaton

universe u v w

variable {α : Type u} {σ : Type v} {τ : Type w} (A : Automaton α σ τ)

/-- `δ(b, w)` for `b` a state or `⊥`: the run from `b`, with `δ(⊥, w) = ⊥`. -/
def runOpt (b : Option σ) (w : List α) : Option σ := b.bind fun s ↦ A.run s w

/-- `δ(b, w)` accepts: the run from `b` over `w` is defined and ends in an accepting state. -/
def AcceptsFrom (b : Option σ) (w : List α) : Prop := ∃ q, A.runOpt b w = some q ∧ A.Accepting q

/-- A non-empty word that leads from `q₀` to `q`. -/
def Entry (q : σ) (u : List α) : Prop := u ≠ [] ∧ A.run A.init u = some q

/-- A shortest non-empty word that leads from `q₀` to `q`: a possible `u_q`. -/
def IsShortestEntry (q : σ) (u : List α) : Prop :=
  A.Entry q u ∧ ∀ u', A.Entry q u' → u.length ≤ u'.length

/-- A non-empty word `v` such that `δ(p, v)` accepts and `δ(b, v')` accepts for no non-empty prefix
`v'` of `v`. -/
def Exit (p : σ) (b : Option σ) (v : List α) : Prop :=
  v ≠ [] ∧ A.AcceptsFrom (some p) v ∧ ∀ v', v' ≠ [] → v' <+: v → ¬ A.AcceptsFrom b v'

/-- A shortest word of the kind `Exit p b`: a possible `v_{p,b}`. -/
def IsShortestExit (p : σ) (b : Option σ) (v : List α) : Prop :=
  A.Exit p b v ∧ ∀ v', A.Exit p b v' → v.length ≤ v'.length

/-- The choices Lemma 7 fixes: a shortest word `u_q` for every state `q` that some non-empty word
leads to from `q₀`, and a shortest word `v_{p,b}` for every state `p` and every `b` that is a state
or `⊥`, when one exists. Where no word exists the value of the choice is not used. -/
structure ShortContexts (A : Automaton α σ τ) where
  /-- The word `u_q`. -/
  entry : σ → List α
  /-- The word `v_{p,b}`. -/
  exit : σ → Option σ → List α
  /-- `u_q` is a shortest non-empty word that leads from `q₀` to `q`. -/
  entry_spec : ∀ q, (∃ u, A.Entry q u) → A.IsShortestEntry q (entry q)
  /-- `v_{p,b}` is a shortest word of its kind. -/
  exit_spec : ∀ p b, (∃ v, A.Exit p b v) → A.IsShortestExit p b (exit p b)

variable {A}

/-- The list `𝒰`: the empty word and the words `u_q`. -/
def ShortContexts.U (C : A.ShortContexts) : Set (List α) :=
  {u | u = [] ∨ ∃ q, (∃ w, A.Entry q w) ∧ u = C.entry q}

/-- The list `𝒱`: the empty word and the words `v_{p,b}`. -/
def ShortContexts.V (C : A.ShortContexts) : Set (List α) :=
  {v | v = [] ∨ ∃ p b, (∃ w, A.Exit p b w) ∧ v = C.exit p b}

/-- The part of `𝒱` that the first two claims use: the empty word and the words `v_{p,⊥}`. -/
def ShortContexts.Vbot (C : A.ShortContexts) : Set (List α) :=
  {v | v = [] ∨ ∃ p, (∃ w, A.Exit p none w) ∧ v = C.exit p none}

/-- The empty word and the words `v_{p,⊥}` all lie in `𝒱`. -/
theorem ShortContexts.Vbot_subset_V (C : A.ShortContexts) : C.Vbot ⊆ C.V := by
  rintro v (rfl | ⟨p, hp, rfl⟩)
  · exact Or.inl rfl
  · exact Or.inr ⟨p, none, hp, rfl⟩

/-! ### Runs from a state or `⊥` -/

/-- `δ(p, w)` from a state `p` is the run from `p` over `w`. -/
@[simp] theorem runOpt_some (p : σ) (w : List α) : A.runOpt (some p) w = A.run p w := rfl

/-- `δ(⊥, w) = ⊥`. -/
@[simp] theorem runOpt_none (w : List α) : A.runOpt none w = none := rfl

/-- `δ(b, w w') = δ(δ(b, w), w')` for `b` a state or `⊥`. -/
theorem runOpt_append (b : Option σ) (w w' : List α) :
    A.runOpt b (w ++ w') = A.runOpt (A.runOpt b w) w' := by
  cases b with
  | none => rfl
  | some p => simp only [runOpt, Option.bind_some, run_append]

/-- `δ(⊥, w)` accepts for no word `w`. -/
theorem not_acceptsFrom_none (w : List α) : ¬ A.AcceptsFrom none w := by
  rintro ⟨q, hq, -⟩
  cases hq

/-- No word of the kind `Exit p b` exists when `b` is `p` itself. -/
theorem not_exit_self {p : σ} {v : List α} : ¬ A.Exit p (some p) v :=
  fun h ↦ h.2.2 v h.1 List.prefix_rfl h.2.1

/-- A state that a non-empty word leads to is the target of a transition. -/
theorem run_mem_of_ne_nil {Q : Set σ} (hstep : ∀ q a q', A.step q a = some q' → q' ∈ Q) {p r : σ}
    {w : List α} (hw : w ≠ []) (h : A.run p w = some r) :
    r ∈ Q := by
  obtain ⟨w', a, rfl⟩ := (List.eq_nil_or_concat w).resolve_left hw
  rw [List.concat_eq_append] at h
  obtain ⟨r', -, hr⟩ := A.run_append_eq_some.1 h
  obtain ⟨r'', hr'', hnil⟩ := A.run_cons_eq_some.1 hr
  cases hnil
  exact hstep _ _ _ hr''

/-! ### Shortest words exist -/

/-- A satisfiable property of words has a shortest word. -/
theorem exists_shortest_word {P : List α → Prop} (h : ∃ w, P w) :
    ∃ w, P w ∧ ∀ w', P w' → w.length ≤ w'.length := by
  classical
  obtain ⟨w, hw⟩ := h
  have hex : ∃ n, ∃ w, P w ∧ w.length = n := ⟨_, w, hw, rfl⟩
  obtain ⟨w₀, hw₀, hlen⟩ := Nat.find_spec hex
  exact ⟨w₀, hw₀, fun w' hw' ↦ hlen ▸ Nat.find_min' hex ⟨w', hw', rfl⟩⟩

/-- The choices of Lemma 7 can always be made. -/
theorem exists_choices (A : Automaton α σ τ) : Nonempty A.ShortContexts := by
  classical
  exact ⟨{
    entry := fun q ↦ if h : ∃ u, A.Entry q u then (exists_shortest_word h).choose else []
    exit := fun p b ↦ if h : ∃ v, A.Exit p b v then (exists_shortest_word h).choose else []
    entry_spec := fun q h ↦ by
      rw [dite_eq_left_of_eq_true (eq_true h)]
      exact (exists_shortest_word h).choose_spec
    exit_spec := fun p b h ↦ by
      rw [dite_eq_left_of_eq_true (eq_true h)]
      exact (exists_shortest_word h).choose_spec }⟩

/-! ### The length bounds of the lists -/

/-- Pigeonhole along a word: among the positions `1, …, L`, two carry the same value when the values
lie in a set of fewer than `L` elements. -/
theorem exists_repeat_of_card_lt {β : Type*} (f : ℕ → β) (T : Finset β) {L : ℕ} (hcard : T.card < L)
    (hmem : ∀ i, 1 ≤ i → i ≤ L → f i ∈ T) : ∃ i j, 1 ≤ i ∧ i < j ∧ j ≤ L ∧ f i = f j := by
  have hc : T.card < (Finset.Icc 1 L).card := by
    rw [Nat.card_Icc]
    omega
  obtain ⟨i, hi, j, hj, hne, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc
    (fun i hi ↦ hmem i (Finset.mem_Icc.1 hi).1 (Finset.mem_Icc.1 hi).2)
  rw [Finset.mem_Icc] at hi hj
  rcases Nat.lt_or_gt_of_ne hne with hij | hji
  · exact ⟨i, j, hi.1, hij, hj.2, he⟩
  · exact ⟨j, i, hj.1, hji, hi.2, he.symm⟩

/-- A word `u_q` has at most as many bytes as there are states that a transition leads to: a
shortest word visits no state twice after its first byte. -/
theorem IsShortestEntry.length_le {Q : Set σ} (hQ : Q.Finite)
    (hstep : ∀ q a q', A.step q a = some q' → q' ∈ Q) {q : σ} {u : List α}
    (h : A.IsShortestEntry q u) :
    u.length ≤ Q.ncard := by
  by_contra hlt
  obtain ⟨⟨hne, hrun⟩, hmin⟩ := h
  have hpre : ∀ i, 1 ≤ i → i ≤ u.length → ∃ r, A.run A.init (u.take i) = some r ∧ r ∈ Q := by
    intro i h1 h2
    have h := hrun
    rw [← List.take_append_drop i u] at h
    obtain ⟨r, hr, -⟩ := A.run_append_eq_some.1 h
    refine ⟨r, hr, run_mem_of_ne_nil hstep ?_ hr⟩
    intro hnil
    have := congrArg List.length hnil
    rw [List.length_take, List.length_nil] at this
    omega
  obtain ⟨i, j, h1, hij, hj, he⟩ := exists_repeat_of_card_lt (fun i ↦ A.run A.init (u.take i))
    (hQ.toFinset.map ⟨some, Option.some_injective σ⟩) (L := u.length)
    (by rw [Finset.card_map, ← Set.ncard_eq_toFinset_card _ hQ]; omega)
    (fun i h1 h2 ↦ by
      obtain ⟨r, hr, hrQ⟩ := hpre i h1 h2
      rw [hr]
      exact Finset.mem_map.2 ⟨r, hQ.mem_toFinset.2 hrQ, rfl⟩)
  have hshort : A.Entry q (u.take i ++ u.drop j) := by
    refine ⟨?_, ?_⟩
    · intro hnil
      have := congrArg List.length hnil
      rw [List.length_append, List.length_take, List.length_nil] at this
      omega
    · rw [run_append, he, ← run_append, List.take_append_drop]
      exact hrun
  have := hmin _ hshort
  rw [List.length_append, List.length_take, List.length_drop] at this
  omega

/-- Cutting a word `v` of the kind `Exit p b` between two positions at which the runs from `p` and
from `b` are in the same pair gives a word of that kind. -/
theorem Exit.cut {p : σ} {b : Option σ} {v : List α} (h : A.Exit p b v) {i j : ℕ} (h1 : 1 ≤ i)
    (hij : i ≤ j) (hj : j ≤ v.length) (hp : A.run p (v.take i) = A.run p (v.take j))
    (hb : A.runOpt b (v.take i) = A.runOpt b (v.take j)) :
    A.Exit p b (v.take i ++ v.drop j) := by
  obtain ⟨hne, ⟨qa, hqa, hacc⟩, hpre⟩ := h
  have hpos := List.length_pos_iff.2 hne
  refine ⟨?_, ⟨qa, ?_, hacc⟩, fun v' hv' hpv' ↦ ?_⟩
  · intro hnil
    have := congrArg List.length hnil
    rw [List.length_append, List.length_take, List.length_nil] at this
    omega
  · rw [runOpt_some] at hqa ⊢
    rw [run_append, hp, ← run_append, List.take_append_drop]
    exact hqa
  · rcases List.prefix_or_prefix_of_prefix hpv' (List.prefix_append _ _) with hin | ⟨d, rfl⟩
    · exact hpre v' hv' (hin.trans (List.take_prefix _ _))
    · have hd : d <+: v.drop j := (List.prefix_append_right_inj _).1 hpv'
      rw [AcceptsFrom, runOpt_append, hb, ← runOpt_append]
      refine hpre _ ?_ ?_
      · intro hnil
        have := congrArg List.length hnil
        rw [List.length_append, List.length_take, List.length_nil] at this
        omega
      · obtain ⟨e, he⟩ := hd
        exact ⟨e, by rw [List.append_assoc, he, List.take_append_drop]⟩

/-- Along a word `v_{p,b}` the runs from `p` and from `b` are never in the same state: they would
stay together and accept together at its end. -/
theorem Exit.runOpt_ne {p : σ} {b : Option σ} {v : List α} (h : A.Exit p b v) (i : ℕ) :
    A.runOpt b (v.take i) ≠ A.run p (v.take i) ∨ A.run p (v.take i) = none := by
  by_cases hnone : A.run p (v.take i) = none
  · exact Or.inr hnone
  · refine Or.inl fun he ↦ ?_
    obtain ⟨hne, ⟨qa, hqa, hacc⟩, hpre⟩ := h
    refine hpre v hne List.prefix_rfl ⟨qa, ?_, hacc⟩
    rw [runOpt_some] at hqa
    rw [← List.take_append_drop i v, runOpt_append, he, ← runOpt_some,
      ← runOpt_append, List.take_append_drop]
    exact hqa

/-- A word `v_{p,b}` is no longer than the number of pairs its two runs can pass after the first
byte. -/
theorem IsShortestExit.length_le_card {p : σ} {b : Option σ} {v : List α}
    (h : A.IsShortestExit p b v) (T : Finset (Option σ × Option σ))
    (hT : ∀ i, 1 ≤ i → i ≤ v.length → (A.run p (v.take i), A.runOpt b (v.take i)) ∈ T) :
    v.length ≤ T.card := by
  by_contra hlt
  obtain ⟨i, j, h1, hij, hj, he⟩ := exists_repeat_of_card_lt
    (fun i ↦ (A.run p (v.take i), A.runOpt b (v.take i))) T
    (L := v.length) (by omega) hT
  obtain ⟨he1, he2⟩ := Prod.mk.inj he
  have := h.2 _ (h.1.cut h1 hij.le hj he1 he2)
  rw [List.length_append, List.length_take, List.length_drop] at this
  omega

/-- The run from `p` is defined along a word of the kind `Exit p b`. -/
theorem Exit.exists_run {p : σ} {b : Option σ} {v : List α} (h : A.Exit p b v) (i : ℕ) :
    ∃ r, A.run p (v.take i) = some r := by
  obtain ⟨-, ⟨qa, hqa, -⟩, -⟩ := h
  rw [runOpt_some, ← List.take_append_drop i v] at hqa
  obtain ⟨r, hr, -⟩ := A.run_append_eq_some.1 hqa
  exact ⟨r, hr⟩

/-- A word `v_{p,b}` has at most `n²` bytes, for `n` the number of states that a transition leads
to: it leads `(p, b)` through pairs of a state and a different state or `⊥`. -/
theorem IsShortestExit.length_le {Q : Set σ} (hQ : Q.Finite)
    (hstep : ∀ q a q', A.step q a = some q' → q' ∈ Q) {p : σ} {b : Option σ} {v : List α}
    (h : A.IsShortestExit p b v) :
    v.length ≤ Q.ncard ^ 2 := by
  classical
  let φ : σ × σ → Option σ × Option σ := fun rc ↦
    (some rc.1, if rc.2 = rc.1 then none else some rc.2)
  have hcard : ((hQ.toFinset ×ˢ hQ.toFinset).image φ).card ≤ Q.ncard ^ 2 := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, ← Set.ncard_eq_toFinset_card _ hQ, pow_two]
  refine (h.length_le_card _ fun i h1 h2 ↦ ?_).trans hcard
  have hne : v.take i ≠ [] := by
    intro hnil
    have := congrArg List.length hnil
    rw [List.length_take, List.length_nil] at this
    omega
  obtain ⟨r, hr⟩ := h.1.exists_run i
  have hrQ : r ∈ Q := run_mem_of_ne_nil hstep hne hr
  have hdiff := (h.1.runOpt_ne i).resolve_right (by rw [hr]; exact Option.some_ne_none r)
  rw [hr] at hdiff ⊢
  cases hc : A.runOpt b (v.take i) with
  | none =>
    exact Finset.mem_image.2
      ⟨(r, r), Finset.mem_product.2 ⟨hQ.mem_toFinset.2 hrQ, hQ.mem_toFinset.2 hrQ⟩,
      by simp [φ]⟩
  | some c =>
    have hcQ : c ∈ Q := by
      cases b with
      | none => cases hc
      | some s => exact run_mem_of_ne_nil hstep hne hc
    have hcr : c ≠ r := fun e ↦ hdiff (by rw [hc, e])
    exact Finset.mem_image.2
      ⟨(r, c), Finset.mem_product.2 ⟨hQ.mem_toFinset.2 hrQ, hQ.mem_toFinset.2 hcQ⟩,
      by simp [φ, hcr]⟩

/-- A word `v_{p,⊥}` has at most `n` bytes: the second component stays `⊥`. -/
theorem IsShortestExit.length_le_of_none {Q : Set σ} (hQ : Q.Finite)
    (hstep : ∀ q a q', A.step q a = some q' → q' ∈ Q) {p : σ} {v : List α}
    (h : A.IsShortestExit p none v) :
    v.length ≤ Q.ncard := by
  classical
  have hcard :
    (hQ.toFinset.image fun r ↦ ((some r : Option σ), (none : Option σ))).card ≤ Q.ncard := by
    refine Finset.card_image_le.trans ?_
    rw [← Set.ncard_eq_toFinset_card _ hQ]
  refine (h.length_le_card _ fun i h1 h2 ↦ ?_).trans hcard
  have hne : v.take i ≠ [] := by
    intro hnil
    have := congrArg List.length hnil
    rw [List.length_take, List.length_nil] at this
    omega
  obtain ⟨r, hr⟩ := h.1.exists_run i
  rw [hr, runOpt_none]
  exact Finset.mem_image.2 ⟨r, hQ.mem_toFinset.2 (run_mem_of_ne_nil hstep hne hr), rfl⟩

/-! ### The scan surgery of the lemma -/

/-- In a completely tokenizable input, the token that contains the last byte of an occurrence of a
non-empty window begins at gap `o` exactly when a token begins at gap `o` and none begins at a later
gap below `k`. -/
theorem covers_occurrence_iff {u W v : List α} (hx : A.Complete (u ++ W ++ v)) (hW : W ≠ [])
    {o : ℕ} :
    A.Covers (u ++ W ++ v) (u.length + o) (u.length + W.length - 1) ↔
      o < W.length ∧ A.Boundary (u ++ W ++ v) (u.length + o) ∧
        ∀ g, o < g → g < W.length → ¬ A.Boundary (u ++ W ++ v) (u.length + g) := by
  have hpos := List.length_pos_iff.2 hW
  have hcon : A.con (u ++ W ++ v) = (u ++ W ++ v).length := hx
  rw [covers_iff, hcon]
  simp only [List.length_append]
  constructor
  · rintro ⟨hb, hle, -, hno⟩
    exact ⟨by omega, hb, fun g h1 h2 ↦ hno _ (by omega) (by omega)⟩
  · rintro ⟨ho, hb, hno⟩
    refine ⟨hb, by omega, by omega, fun i h1 h2 ↦ ?_⟩
    have := hno (i - u.length) (by omega) (by omega)
    rwa [show u.length + (i - u.length) = i by omega] at this

/-- The cut of the proof of Lemma 7: of a completely tokenizable input with an occurrence of `W`,
keep the bytes from the last boundary at or before the occurrence to the first boundary at or after
its end. What is kept is completely tokenizable, the gaps of the occurrence are boundaries exactly
where they were, no token begins inside the bytes kept before the occurrence, and none begins inside
the bytes kept after it. -/
theorem exists_tight_occurrence {a W c : List α} (hx : A.Complete (a ++ W ++ c)) :
    ∃ u v : List α, A.Complete (u ++ W ++ v) ∧
      (∀ g, g ≤ W.length →
        (A.Boundary (u ++ W ++ v) (u.length + g) ↔ A.Boundary (a ++ W ++ c) (a.length + g))) ∧
      (∀ e, 0 < e → e ≤ u.length → ¬ A.Boundary (u ++ W ++ v) e) ∧
      ∀ e, A.Boundary (u ++ W ++ v) e → u.length + W.length ≤ e → e = (u ++ W ++ v).length := by
  classical
  have hxlen : (a ++ W ++ c).length = a.length + W.length + c.length := by
    simp only [List.length_append]
  have hs : A.Boundary (a ++ W ++ c)
    (Nat.findGreatest (fun s ↦ A.Boundary (a ++ W ++ c) s) a.length) :=
    Nat.findGreatest_spec (P := fun s ↦ A.Boundary (a ++ W ++ c) s)
      (Nat.zero_le _) (boundary_zero _)
  have hsa : Nat.findGreatest (fun s ↦ A.Boundary (a ++ W ++ c) s) a.length ≤
    a.length := Nat.findGreatest_le _
  have hsmax : ∀ e,
      Nat.findGreatest (fun s ↦ A.Boundary (a ++ W ++ c) s) a.length < e → e ≤ a.length →
      ¬ A.Boundary (a ++ W ++ c) e := fun e h1 h2 ↦ Nat.findGreatest_is_greatest h1 h2
  generalize Nat.findGreatest (fun s ↦ A.Boundary (a ++ W ++ c) s) a.length = s at hs hsa hsmax
  have hex : ∃ e, A.Boundary (a ++ W ++ c) e ∧ a.length + W.length ≤ e :=
    ⟨_, (boundary_length_iff _).2 hx, by omega⟩
  obtain ⟨e, ⟨he, hae⟩, hemin⟩ : ∃ e, (A.Boundary (a ++ W ++ c) e ∧ a.length + W.length ≤ e) ∧
      ∀ e', A.Boundary (a ++ W ++ c) e' → a.length + W.length ≤ e' → e ≤ e' :=
    ⟨Nat.find hex, Nat.find_spec hex, fun e' h1 h2 ↦ Nat.find_min' hex ⟨h1, h2⟩⟩
  have hele : e ≤ (a ++ W ++ c).length := he.le_con.trans (con_le_length _)
  have hse : s ≤ e := by omega
  have hslice : ((a ++ W ++ c).take e).drop s =
    a.drop s ++ W ++ c.take (e - a.length - W.length) := by
    obtain ⟨d, rfl⟩ : ∃ d, e = a.length + (W.length + d) := ⟨e - a.length - W.length, by omega⟩
    rw [List.append_assoc, List.take_length_add_append, List.take_length_add_append,
      List.drop_append_of_le_length hsa,
        show a.length + (W.length + d) - a.length - W.length = d by omega,
      List.append_assoc]
  have hbd : ∀ i, A.Boundary (a.drop s ++ W ++ c.take (e - a.length - W.length)) i ↔
      s + i ≤ e ∧ A.Boundary (a ++ W ++ c) (s + i) := fun i ↦ by
    rw [← hslice, boundary_slice_iff hs he hse]
  have hulen : (a.drop s).length = a.length - s := List.length_drop
  refine ⟨a.drop s, c.take (e - a.length - W.length), ?_, fun g hg ↦
    ?_, fun i h0 hi ↦ ?_, fun i hi hle ↦ ?_⟩
  · rw [← hslice]
    exact complete_slice hs he hse
  · rw [hbd, hulen, show s + (a.length - s + g) = a.length + g by omega]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨by omega, h⟩⟩
  · rw [hbd]
    rintro ⟨-, hb⟩
    exact hsmax (s + i) (by omega) (by omega) hb
  · obtain ⟨h1, h2⟩ := (hbd i).1 hi
    have := hemin _ h2 (by omega)
    rw [← hslice, List.length_drop, List.length_take]
    omega

/-- The first replacement of the proof of Lemma 7: when no token begins inside the bytes `u` before
the occurrence, `u` is replaced by the empty word if it is empty and by the chosen word `u_q` for
`q = δ(q₀, u)` otherwise. The input stays completely tokenizable and every boundary keeps its
distance to the occurrence. -/
theorem ShortContexts.exists_entry_occurrence (C : A.ShortContexts) {u W v : List α}
    (hx : A.Complete (u ++ W ++ v))
    (hfirst : ∀ e, 0 < e → e ≤ u.length → ¬ A.Boundary (u ++ W ++ v) e) :
    ∃ u' ∈ C.U, A.Complete (u' ++ W ++ v) ∧
      ∀ g, A.Boundary (u' ++ W ++ v) (u'.length + g) ↔ A.Boundary (u ++ W ++ v) (u.length + g) := by
  rcases eq_or_ne u [] with rfl | hu
  · exact ⟨[], Or.inl rfl, hx, fun g ↦ Iff.rfl⟩
  have hupos := List.length_pos_iff.2 hu
  simp only [List.append_assoc] at hx hfirst ⊢
  rcases A.tok_cases (u ++ (W ++ v)) with ⟨hnil, -⟩ | ⟨n, t, hl, -⟩
  · rw [Complete, con_of_tok_nil hnil, List.length_append] at hx
    omega
  have hn : u.length < n := by
    by_contra hle
    refine hfirst n hl.1.pos (by omega)
      ((boundary_iff_zero_or_drop hl).2 (Or.inr ⟨Nat.le_refl _, ?_⟩))
    rw [Nat.sub_self]
    exact boundary_zero _
  obtain ⟨d, hd, rfl⟩ : ∃ d, 0 < d ∧ n = u.length + d := ⟨n - u.length, by omega, by omega⟩
  obtain ⟨-, -, qa, hrun, -⟩ := hl.1
  rw [List.take_length_add_append] at hrun
  obtain ⟨q, hq, -⟩ := A.run_append_eq_some.1 hrun
  obtain ⟨⟨hne', hq'⟩, -⟩ := C.entry_spec q ⟨u, hu, hq⟩
  have hpos' := List.length_pos_iff.2 hne'
  have heq : A.run A.init u = A.run A.init (C.entry q) := hq.trans hq'.symm
  refine ⟨C.entry q, Or.inr ⟨q, ⟨u, hu, hq⟩, rfl⟩, hx.replace_prefix heq hl hd, fun g ↦ ?_⟩
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · rw [Nat.add_zero, Nat.add_zero]
    constructor <;> intro hb
    · exact absurd hb (not_boundary_of_lt_longestMatch (hl.replace_prefix heq hd) hpos' (by omega))
    · exact absurd hb (not_boundary_of_lt_longestMatch hl hupos (by omega))
  · exact boundary_replace_prefix heq hl hd hg

/-- The normal form the two replacements start from: the left context is in `𝒰`, the gaps of the
occurrence are boundaries exactly where they were, and no token begins at or after the end of the
occurrence. -/
theorem ShortContexts.exists_normal_occurrence (C : A.ShortContexts) {a W c : List α}
    (hx : A.Complete (a ++ W ++ c)) :
    ∃ u ∈ C.U, ∃ v : List α, A.Complete (u ++ W ++ v) ∧
      (∀ g, g ≤ W.length →
        (A.Boundary (u ++ W ++ v) (u.length + g) ↔ A.Boundary (a ++ W ++ c) (a.length + g))) ∧
      ∀ e, A.Boundary (u ++ W ++ v) e → (u ++ W).length ≤ e → e = (u ++ W ++ v).length := by
  obtain ⟨u₀, v, hx₀, hprof, hfirst, hlast⟩ := exists_tight_occurrence hx
  obtain ⟨u, hu, hx₁, hiff⟩ := C.exists_entry_occurrence hx₀ hfirst
  refine ⟨u, hu, v, hx₁, fun g hg ↦ (hiff g).trans (hprof g hg), fun e he hle ↦ ?_⟩
  rw [List.length_append] at hle
  obtain ⟨g, rfl⟩ : ∃ g, e = u.length + g := ⟨e - u.length, by omega⟩
  have := hlast _ ((hiff g).1 he) (by omega)
  simp only [List.length_append] at this ⊢
  omega

/-- The second replacement of the proof of Lemma 7. Let `z v` be completely tokenizable with `v`
non-empty and no token beginning at or after the end of `z`, and let `b` be a state or `⊥` such that
`δ(b, v')` accepts for no non-empty prefix `v'` of `v`. Then for some token start `s` inside `z`,
with `p` the state its run is in at the end of `z`, the word `v_{p,b}` exists and `z v_{p,b}` is
completely tokenizable, with the tokens of `z v` before `s` and one token from `s` to its end. -/
theorem ShortContexts.exists_exit_occurrence (C : A.ShortContexts) {z v : List α}
    (hx : A.Complete (z ++ v)) (hv : v ≠ [])
    (hlast : ∀ e, A.Boundary (z ++ v) e → z.length ≤ e → e = (z ++ v).length) (b : Option σ)
    (hb : ∀ v', v' ≠ [] → v' <+: v → ¬ A.AcceptsFrom b v') :
    ∃ s p, A.Boundary (z ++ v) s ∧ s < z.length ∧ A.run A.init (z.drop s) = some p ∧
      A.IsShortestExit p b (C.exit p b) ∧ A.Complete (z ++ C.exit p b) ∧
      ∀ e, A.Boundary (z ++ C.exit p b) e ↔
        (e ≤ s ∧ A.Boundary (z ++ v) e) ∨ e = (z ++ C.exit p b).length := by
  classical
  have hvpos := List.length_pos_iff.2 hv
  have hcon : A.con (z ++ v) = (z ++ v).length := hx
  have hlen : (z ++ v).length = z.length + v.length := List.length_append
  -- the last token of `z v`
  obtain ⟨sj, l, hl1, hl2, hl3⟩ :=
    exists_covers (A := A) (x := z ++ v) (p := (z ++ v).length - 1) (by omega)
  have hend : A.offs (z ++ v) (l + 1) = (z ++ v).length := by
    have := offs_le_con (A := A) (z ++ v) (l + 1)
    omega
  have hsjb : A.Boundary (z ++ v) sj := ⟨l, hl1⟩
  have hsjz : sj < z.length := by
    by_contra hge
    have := hlast sj hsjb (by omega)
    omega
  obtain ⟨n, t, hlm, hn⟩ :=
    exists_longestMatch_of_offs_lt (A := A) (x := z ++ v) (k := l) (by omega)
  rw [hl1] at hlm hn
  obtain ⟨-, -, qa, hrun, hacc⟩ := hlm.1
  have htake : ((z ++ v).drop sj).take n = z.drop sj ++ v := by
    rw [List.take_of_length_le (by rw [List.length_drop]; omega),
      List.drop_append_of_le_length (by omega)]
  rw [htake] at hrun
  obtain ⟨pj, hpj, hpjv⟩ := A.run_append_eq_some.1 hrun
  have hexit : A.Exit pj b v := ⟨hv, ⟨qa, hpjv, t, hacc⟩, hb⟩
  -- the choice: a shortest word over all token starts, and the least start that has it
  let R : ℕ → ℕ → Prop := fun s m ↦ A.Boundary (z ++ v) s ∧ s < z.length ∧
    ∃ p v', A.run A.init (z.drop s) = some p ∧ A.Exit p b v' ∧ v'.length = m
  have hexm : ∃ m s, R s m := ⟨_, sj, hsjb, hsjz, pj, v, hpj, hexit, rfl⟩
  have hexs : ∃ s, R s (Nat.find hexm) := Nat.find_spec hexm
  obtain ⟨m, s₀, ⟨hs₀, hs₀z, p, v', hp, hv', hv'len⟩, hmin, hsmin⟩ :
      ∃ m s₀, R s₀ m ∧ (∀ s m', R s m' → m ≤ m') ∧ ∀ s, R s m → s₀ ≤ s :=
    ⟨Nat.find hexm, Nat.find hexs, Nat.find_spec hexs, fun s m' h ↦ Nat.find_min' hexm ⟨s, h⟩,
      fun s h ↦ Nat.find_min' hexs h⟩
  have hsh := C.exit_spec p b ⟨v', hv'⟩
  have hhlen : (C.exit p b).length = m := by
    have h1 := hsh.2 v' hv'
    have h2 := hmin s₀ _ ⟨hs₀, hs₀z, p, _, hp, hsh.1, rfl⟩
    omega
  obtain ⟨hhne, ⟨qh, hqh, hqhacc⟩, hhpre⟩ := hsh.1
  rw [runOpt_some] at hqh
  have hw : A.Word (z.drop s₀ ++ C.exit p b) :=
    ⟨by simp [hhne], qh, A.run_append_eq_some.2 ⟨p, hp, hqh⟩, hqhacc⟩
  have hno : ∀ s', A.Boundary (z ++ v) s' → s' < s₀ → ∀ m' t',
      A.Match (z.drop s' ++ C.exit p b) m' t' →
      m' ≤ z.length - s' := by
    intro s' hs' hlt m' t' hm
    by_contra hgt
    obtain ⟨d, hd0, rfl⟩ : ∃ d, 0 < d ∧ m' = (z.drop s').length + d :=
      ⟨m' - (z.length - s'), by omega, by rw [List.length_drop]; omega⟩
    obtain ⟨hdle, qa', hrun', hacc'⟩ := (match_append_add hd0).1 hm
    cases hp' : A.run A.init (z.drop s') with
    | none =>
      rw [hp'] at hrun'
      cases hrun'
    | some p' =>
      rw [hp', Option.bind_some] at hrun'
      have hex' : A.Exit p' b ((C.exit p b).take d) := by
        refine ⟨?_, ⟨qa', hrun', t', hacc'⟩, fun w hw hpw ↦
          hhpre w hw (hpw.trans (List.take_prefix _ _))⟩
        intro hnil
        have := congrArg List.length hnil
        rw [List.length_take, List.length_nil] at this
        omega
      have hR : R s' ((C.exit p b).take d).length := ⟨hs', by omega, p', _, hp', hex', rfl⟩
      have h1 := hmin _ _ hR
      have h2 : ((C.exit p b).take d).length = m := by
        rw [List.length_take] at h1 ⊢
        omega
      have := hsmin s' (h2 ▸ hR)
      omega
  obtain ⟨hcomp, hbd⟩ := complete_swap_tail hs₀ hs₀z.le hw hno
  exact ⟨s₀, p, hs₀, hs₀z, hp, hsh, hcomp, hbd⟩

/-! ### Lemma 7 -/

/-- Lemma 7, first claim: if `W` occurs in a completely tokenizable input, then `u W v` is
completely tokenizable for some `u ∈ 𝒰` and some `v` that is empty or one of the words `v_{p,⊥}`. -/
theorem ShortContexts.occurs (C : A.ShortContexts) {W : List α} (h : A.Occurs W) :
    ∃ u ∈ C.U, ∃ v ∈ C.Vbot, A.Complete (u ++ W ++ v) := by
  obtain ⟨a, c, hx⟩ := h
  obtain ⟨u, hu, v, hx', -, hlast⟩ := C.exists_normal_occurrence hx
  rcases eq_or_ne v [] with rfl | hv
  · exact ⟨u, hu, [], Or.inl rfl, hx'⟩
  · obtain ⟨s, p, -, -, -, hsh, hcomp, -⟩ :=
      C.exists_exit_occurrence hx' hv hlast none (fun v' _ _ ↦ not_acceptsFrom_none v')
    exact ⟨u, hu, _, Or.inr ⟨p, ⟨_, hsh.1⟩, rfl⟩, hcomp⟩

/-- Lemma 7, second claim: if a token crosses gap `g` at some occurrence of `W` in a completely
tokenizable input, then a token crosses gap `g` at the occurrence at offset `|u|` in a completely
tokenizable `u W v`, for some `u ∈ 𝒰` and some `v` that is empty or one of the words `v_{p,⊥}`. -/
theorem ShortContexts.crossing (C : A.ShortContexts) {a W c : List α} {g : ℕ} (hg : g ≤ W.length)
    (hx : A.Complete (a ++ W ++ c)) (hcross : ¬ A.Boundary (a ++ W ++ c) (a.length + g)) :
    ∃ u ∈ C.U, ∃ v ∈ C.Vbot, A.Complete (u ++ W ++ v) ∧
      ¬ A.Boundary (u ++ W ++ v) (u.length + g) := by
  obtain ⟨u, hu, v, hx', hprof, hlast⟩ := C.exists_normal_occurrence hx
  have hcross' : ¬ A.Boundary (u ++ W ++ v) (u.length + g) := fun hb ↦ hcross ((hprof g hg).1 hb)
  rcases eq_or_ne v [] with rfl | hv
  · exact ⟨u, hu, [], Or.inl rfl, hx', hcross'⟩
  · obtain ⟨s, p, -, -, -, hsh, hcomp, hbd⟩ :=
      C.exists_exit_occurrence hx' hv hlast none (fun v' _ _ ↦ not_acceptsFrom_none v')
    refine ⟨u, hu, _, Or.inr ⟨p, ⟨_, hsh.1⟩, rfl⟩, hcomp, fun hb ↦ ?_⟩
    rcases (hbd _).1 hb with ⟨-, hb'⟩ | he
    · exact hcross' hb'
    · have := List.length_pos_iff.2 hsh.1.1
      simp only [List.length_append] at he
      omega

/-- Lemma 7, third claim: if at some occurrence of `W` in a completely tokenizable input the token
containing the last byte of `W` does not begin at gap `o`, then the same holds at the occurrence at
offset `|u|` in a completely tokenizable `u W v`, for some `u ∈ 𝒰` and `v ∈ 𝒱`. -/
theorem ShortContexts.refutation (C : A.ShortContexts) {a W c : List α} {o : ℕ}
    (hx : A.Complete (a ++ W ++ c))
    (href : ¬ A.Covers (a ++ W ++ c) (a.length + o) (a.length + W.length - 1)) :
    ∃ u ∈ C.U, ∃ v ∈ C.V, A.Complete (u ++ W ++ v) ∧
      ¬ A.Covers (u ++ W ++ v) (u.length + o) (u.length + W.length - 1) := by
  classical
  rcases eq_or_ne W [] with rfl | hW
  · refine ⟨[], Or.inl rfl, [], Or.inl rfl, ?_, fun h ↦ ?_⟩
    · simp [Complete, con]
    · have := h.lt_con
      simp [con] at this
  obtain ⟨u, hu, v, hx', hprof, hlast⟩ := C.exists_normal_occurrence hx
  have href' : ¬ A.Covers (u ++ W ++ v) (u.length + o) (u.length + W.length - 1) := by
    rw [covers_occurrence_iff hx' hW]
    rw [covers_occurrence_iff hx hW] at href
    rintro ⟨h1, h2, h3⟩
    exact href ⟨h1, (hprof o h1.le).1 h2, fun g hg1 hg2 hb ↦ h3 g hg1 hg2 ((hprof g hg2.le).2 hb)⟩
  rcases eq_or_ne v [] with rfl | hv
  · exact ⟨u, hu, [], Or.inl rfl, hx', href'⟩
  -- where the last token of the new input begins when it begins at gap `o`
  have key : ∀ (h : List α) (s : ℕ), h ≠ [] → A.Boundary (u ++ W ++ v) s → s < (u ++ W).length →
      A.Complete (u ++ W ++ h) →
      (∀ e, A.Boundary (u ++ W ++ h) e ↔
        (e ≤ s ∧ A.Boundary (u ++ W ++ v) e) ∨ e = (u ++ W ++ h).length) →
      A.Covers (u ++ W ++ h) (u.length + o) (u.length + W.length - 1) → s = u.length + o := by
    intro h s hh hs hsz hcomp hbd hcov
    obtain ⟨h1, h2, h3⟩ := (covers_occurrence_iff hcomp hW).1 hcov
    have hhpos := List.length_pos_iff.2 hh
    rw [List.length_append] at hsz
    have h2' : u.length + o ≤ s := by
      rcases (hbd _).1 h2 with ⟨h, -⟩ | h
      · exact h
      · simp only [List.length_append] at h
        omega
    have hsb : A.Boundary (u ++ W ++ h) s := (hbd s).2 (Or.inl ⟨Nat.le_refl _, hs⟩)
    by_contra hne
    have := h3 (s - u.length) (by omega) (by omega)
    rw [show u.length + (s - u.length) = s by omega] at this
    exact this hsb
  by_cases hcase : A.Boundary (u ++ W ++ v) (u.length + o) ∧
      ∃ e, A.Boundary (u ++ W ++ v) e ∧ u.length + o < e ∧ e < (u ++ W).length
  · -- an earlier token begins at gap `o`: `b` is the state its run is in after the last byte of `W`
    obtain ⟨hbo, e₁, he₁, hlt₁, hlt₂⟩ := hcase
    have hb : ∀ v', v' ≠ [] → v' <+: v →
        ¬ A.AcceptsFrom (A.run A.init ((u ++ W).drop (u.length + o))) v' := by
      rintro v' hv' hpv' ⟨q, hq, t', ht'⟩
      have hxlen : (u ++ W ++ v).length = (u ++ W).length + v.length := List.length_append
      obtain ⟨n, t, hlm, -, hnext⟩ := hx'.exists_longestMatch_of_boundary hbo (by omega)
      rw [List.drop_append_of_le_length (by omega)] at hlm
      have hm : A.Match ((u ++ W).drop (u.length + o) ++ v)
          (((u ++ W).drop (u.length + o)).length + v'.length)
          t' := by
        refine (match_append_add (List.length_pos_iff.2 hv')).2 ⟨hpv'.length_le, q, ?_, ht'⟩
        rw [← List.prefix_iff_eq_take.1 hpv']
        exact hq
      have h1 := hlm.2 _ _ hm
      rw [List.length_drop] at h1
      rcases hnext e₁ he₁ with h2 | h2 <;> omega
    obtain ⟨s, p, hs, hsz, hp, hsh, hcomp, hbd⟩ := C.exists_exit_occurrence hx' hv hlast _ hb
    refine ⟨u, hu, _, Or.inr ⟨p, _, ⟨_, hsh.1⟩, rfl⟩, hcomp, fun hcov ↦ ?_⟩
    have hseq := key _ s hsh.1.1 hs hsz hcomp hbd hcov
    subst hseq
    rw [hp] at hsh
    exact hsh.1.2.2 _ hsh.1.1 List.prefix_rfl hsh.1.2.1
  · -- otherwise `b = ⊥`
    obtain ⟨s, p, hs, hsz, hp, hsh, hcomp, hbd⟩ :=
      C.exists_exit_occurrence hx' hv hlast none (fun v' _ _ ↦ not_acceptsFrom_none v')
    refine ⟨u, hu, _, Or.inr ⟨p, none, ⟨_, hsh.1⟩, rfl⟩, hcomp, fun hcov ↦ ?_⟩
    have hseq := key _ s hsh.1.1 hs hsz hcomp hbd hcov
    subst hseq
    rw [List.length_append] at hsz
    refine href'
      ((covers_occurrence_iff hx' hW).2
      ⟨by omega, hs, fun g hg1 hg2 hbg ↦ hcase ⟨hs, _, hbg, ?_, ?_⟩⟩)
    · omega
    · rw [List.length_append]
      omega

/-! ### The lengths of the listed words -/

section Lengths

variable {Q : Set σ}

/-- The words of `𝒰` have at most `n` bytes, for `n` the number of states that a transition leads
to. -/
theorem ShortContexts.length_le_of_mem_U (C : A.ShortContexts) (hQ : Q.Finite)
    (hstep : ∀ q a q', A.step q a = some q' → q' ∈ Q) {u : List α} (hu : u ∈ C.U) :
    u.length ≤ Q.ncard := by
  rcases hu with rfl | ⟨q, hq, rfl⟩
  · exact Nat.zero_le _
  · exact (C.entry_spec q hq).length_le hQ hstep

/-- The words of `𝒱` have at most `n²` bytes. -/
theorem ShortContexts.length_le_of_mem_V (C : A.ShortContexts) (hQ : Q.Finite)
    (hstep : ∀ q a q', A.step q a = some q' → q' ∈ Q) {v : List α} (hv : v ∈ C.V) :
    v.length ≤ Q.ncard ^ 2 := by
  rcases hv with rfl | ⟨p, b, hpb, rfl⟩
  · exact Nat.zero_le _
  · exact (C.exit_spec p b hpb).length_le hQ hstep

/-- The words `v_{p,⊥}` have at most `n` bytes. -/
theorem ShortContexts.length_le_of_mem_Vbot (C : A.ShortContexts) (hQ : Q.Finite)
    (hstep : ∀ q a q', A.step q a = some q' → q' ∈ Q) {v : List α} (hv : v ∈ C.Vbot) :
    v.length ≤ Q.ncard := by
  rcases hv with rfl | ⟨p, hp, rfl⟩
  · exact Nat.zero_le _
  · exact (C.exit_spec p none hp).length_le_of_none hQ hstep

/-- The length bounds of Lemma 7 over a finite state set of `n` states: every word of `𝒰` has at
most `n` bytes, every word of `𝒱` at most `n²`, and the words `v_{p,⊥}` at most `n`. -/
theorem ShortContexts.length_bounds [Finite σ] (C : A.ShortContexts) :
    (∀ u ∈ C.U, u.length ≤ Nat.card σ) ∧ (∀ v ∈ C.V, v.length ≤ Nat.card σ ^ 2) ∧
      ∀ v ∈ C.Vbot, v.length ≤ Nat.card σ := by
  have hstep : ∀ q a q', A.step q a = some q' →
    q' ∈ (Set.univ : Set σ) := fun _ _ _ _ ↦ Set.mem_univ _
  rw [← Set.ncard_univ]
  exact ⟨fun u hu ↦ C.length_le_of_mem_U Set.finite_univ hstep hu,
    fun v hv ↦ C.length_le_of_mem_V Set.finite_univ hstep hv,
    fun v hv ↦ C.length_le_of_mem_Vbot Set.finite_univ hstep hv⟩

/-- The sizes of the lists over `n` states: `𝒰` has at most `n + 1` words and `𝒱` at most `n² + 1`,
since no word `v_{p,b}` exists for `b = p`. -/
theorem ShortContexts.ncard_le [Finite σ] (C : A.ShortContexts) :
    C.U.ncard ≤ Nat.card σ + 1 ∧ C.V.ncard ≤ Nat.card σ ^ 2 + 1 := by
  classical
  constructor
  · have hsub : C.U ⊆ insert [] (C.entry '' Set.univ) := by
      rintro u (rfl | ⟨q, -, rfl⟩)
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ ⟨q, Set.mem_univ _, rfl⟩
    refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ((Set.ncard_insert_le _ _).trans ?_)
    exact Nat.succ_le_succ ((Set.ncard_image_le Set.finite_univ).trans (Set.ncard_univ σ).le)
  · have hsub : C.V ⊆ insert []
        ((fun rc : σ × σ ↦ C.exit rc.1 (if rc.2 = rc.1 then none else some rc.2)) '' Set.univ) := by
      rintro v (rfl | ⟨p, b, ⟨w, hw⟩, rfl⟩)
      · exact Set.mem_insert _ _
      · refine Set.mem_insert_of_mem _ ?_
        cases b with
        | none => exact ⟨(p, p), Set.mem_univ _, by simp⟩
        | some c =>
          have hcp : c ≠ p := fun e ↦ not_exit_self (e ▸ hw)
          exact ⟨(p, c), Set.mem_univ _, by simp [hcp]⟩
    refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ((Set.ncard_insert_le _ _).trans ?_)
    refine Nat.succ_le_succ ((Set.ncard_image_le Set.finite_univ).trans ?_)
    rw [Set.ncard_univ, Nat.card_prod, pow_two]

/-- Over finitely many states the lists `𝒰` and `𝒱` are finite. -/
theorem ShortContexts.finite [Finite σ] (C : A.ShortContexts) : C.U.Finite ∧ C.V.Finite := by
  constructor
  · refine ((Set.finite_univ.image C.entry).insert []).subset ?_
    rintro u (rfl | ⟨q, -, rfl⟩)
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨q, Set.mem_univ _, rfl⟩
  · refine ((Set.finite_univ.image fun pb : σ × Option σ ↦ C.exit pb.1 pb.2).insert []).subset ?_
    rintro v (rfl | ⟨p, b, -, rfl⟩)
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨(p, b), Set.mem_univ _, rfl⟩

/-! ### The length bounds of Theorem 13 -/

/-- A window that occurs in a completely tokenizable input occurs in one whose contexts have at most
`n` bytes each, for `n` the number of states that a transition leads to. -/
theorem exists_short_occurrence_of_targets (hQ : Q.Finite)
    (hstep : ∀ q a q', A.step q a = some q' → q' ∈ Q) {W : List α} (h : A.Occurs W) :
    ∃ u v : List α, A.Complete (u ++ W ++ v) ∧ u.length ≤ Q.ncard ∧ v.length ≤ Q.ncard := by
  obtain ⟨C⟩ := exists_choices A
  obtain ⟨u, hu, v, hv, hx⟩ := C.occurs h
  exact ⟨u, v, hx, C.length_le_of_mem_U hQ hstep hu, C.length_le_of_mem_Vbot hQ hstep hv⟩

/-- A crossing of a gap at an occurrence in a completely tokenizable input is found between contexts
of at most `n` bytes each. -/
theorem exists_short_crossing_of_targets (hQ : Q.Finite)
    (hstep : ∀ q a q', A.step q a = some q' → q' ∈ Q) {a W c : List α} {g : ℕ} (hg : g ≤ W.length)
    (hx : A.Complete (a ++ W ++ c)) (hcross : ¬ A.Boundary (a ++ W ++ c) (a.length + g)) :
    ∃ u v : List α, A.Complete (u ++ W ++ v) ∧ ¬ A.Boundary (u ++ W ++ v) (u.length + g) ∧
      u.length ≤ Q.ncard ∧ v.length ≤ Q.ncard := by
  obtain ⟨C⟩ := exists_choices A
  obtain ⟨u, hu, v, hv, hx', hcross'⟩ := C.crossing hg hx hcross
  exact ⟨u, v, hx', hcross', C.length_le_of_mem_U hQ hstep hu, C.length_le_of_mem_Vbot hQ hstep hv⟩

/-- An occurrence in a completely tokenizable input at which the token containing the window's last
byte does not begin at gap `o` is found between a left context of at most `n` bytes and a right
context of at most `n²`. -/
theorem exists_short_refutation_of_targets (hQ : Q.Finite)
    (hstep : ∀ q a q', A.step q a = some q' → q' ∈ Q) {a W c : List α} {o : ℕ}
    (hx : A.Complete (a ++ W ++ c))
    (href : ¬ A.Covers (a ++ W ++ c) (a.length + o) (a.length + W.length - 1)) :
    ∃ u v : List α, A.Complete (u ++ W ++ v) ∧
      ¬ A.Covers (u ++ W ++ v) (u.length + o) (u.length + W.length - 1) ∧
      u.length ≤ Q.ncard ∧ v.length ≤ Q.ncard ^ 2 := by
  obtain ⟨C⟩ := exists_choices A
  obtain ⟨u, hu, v, hv, hx', href'⟩ := C.refutation hx href
  exact ⟨u, v, hx', href', C.length_le_of_mem_U hQ hstep hu, C.length_le_of_mem_V hQ hstep hv⟩

end Lengths

/-- Theorem 13, the first length bound: over `n` states, a window of `k` bytes that occurs in a
completely tokenizable input occurs in one of at most `k + 2n` bytes. -/
theorem exists_short_occurrence [Finite σ] {W : List α} (h : A.Occurs W) :
    ∃ u v : List α, A.Complete (u ++ W ++ v) ∧
      (u ++ W ++ v).length ≤ W.length + 2 * Nat.card σ := by
  obtain ⟨u, v, hx, hu, hv⟩ := exists_short_occurrence_of_targets (Q := Set.univ) Set.finite_univ
    (fun _ _ _ _ ↦ Set.mem_univ _) h
  rw [Set.ncard_univ] at hu hv
  refine ⟨u, v, hx, ?_⟩
  simp only [List.length_append]
  omega

/-- Theorem 13, the second length bound: over `n` states, a token crossing gap `g` of a window of
`k` bytes at an occurrence in a completely tokenizable input is found in an input of at most
`k + 2n` bytes. -/
theorem exists_short_crossing [Finite σ] {a W c : List α} {g : ℕ} (hg : g ≤ W.length)
    (hx : A.Complete (a ++ W ++ c)) (hcross : ¬ A.Boundary (a ++ W ++ c) (a.length + g)) :
    ∃ u v : List α, A.Complete (u ++ W ++ v) ∧ ¬ A.Boundary (u ++ W ++ v) (u.length + g) ∧
      (u ++ W ++ v).length ≤ W.length + 2 * Nat.card σ := by
  obtain ⟨u, v, hx', hcross', hu, hv⟩ := exists_short_crossing_of_targets
    (Q := Set.univ) Set.finite_univ
    (fun _ _ _ _ ↦ Set.mem_univ _) hg hx hcross
  rw [Set.ncard_univ] at hu hv
  refine ⟨u, v, hx', hcross', ?_⟩
  simp only [List.length_append]
  omega

/-- Theorem 13, the third length bound: over `n` states, an occurrence of a window of `k` bytes at
which the token containing the window's last byte does not begin at gap `o` is found in an input of
at most `k + n² + n` bytes, when some completely tokenizable input has one. -/
theorem exists_short_refutation [Finite σ] {a W c : List α} {o : ℕ} (hx : A.Complete (a ++ W ++ c))
    (href : ¬ A.Covers (a ++ W ++ c) (a.length + o) (a.length + W.length - 1)) :
    ∃ u v : List α, A.Complete (u ++ W ++ v) ∧
      ¬ A.Covers (u ++ W ++ v) (u.length + o) (u.length + W.length - 1) ∧
      (u ++ W ++ v).length ≤ W.length + Nat.card σ ^ 2 + Nat.card σ := by
  obtain ⟨u, v, hx', href', hu, hv⟩ := exists_short_refutation_of_targets
    (Q := Set.univ) Set.finite_univ
    (fun _ _ _ _ ↦ Set.mem_univ _) hx href
  rw [Set.ncard_univ] at hu hv
  refine ⟨u, v, hx', href', ?_⟩
  simp only [List.length_append]
  omega

/-! ### The questions about a given window, decided through the lists -/

/-- `W` occurs in a completely tokenizable input exactly when `u W v` is completely tokenizable for
some `u ∈ 𝒰` and some `v` that is empty or one of the words `v_{p,⊥}`. -/
theorem ShortContexts.occurs_iff (C : A.ShortContexts) {W : List α} :
    A.Occurs W ↔ ∃ u ∈ C.U, ∃ v ∈ C.Vbot, A.Complete (u ++ W ++ v) :=
  ⟨C.occurs, fun ⟨u, _, v, _, hx⟩ ↦ ⟨u, v, hx⟩⟩

/-- A token crosses gap `g` at some occurrence of `W` in a completely tokenizable input exactly when
one does at the occurrence at offset `|u|` of a completely tokenizable `u W v` from the lists. -/
theorem ShortContexts.exists_crossing_iff (C : A.ShortContexts) {W : List α} {g : ℕ}
    (hg : g ≤ W.length) :
    (∃ a c : List α, A.Complete (a ++ W ++ c) ∧ ¬ A.Boundary (a ++ W ++ c) (a.length + g)) ↔
      ∃ u ∈ C.U, ∃ v ∈ C.Vbot, A.Complete (u ++ W ++ v) ∧
        ¬ A.Boundary (u ++ W ++ v) (u.length + g) :=
  ⟨fun ⟨_, _, hx, hcross⟩ ↦
    C.crossing hg hx hcross, fun ⟨u, _, v, _, hx, hcross⟩ ↦ ⟨u, v, hx, hcross⟩⟩

/-- The verdict forced at a gap `g` of `W` holds exactly when no input `u W v` from the lists is
completely tokenizable with a token crossing gap `g` at offset `|u|`. -/
theorem ShortContexts.forced_iff (C : A.ShortContexts) {W : List α} {g : ℕ} (hg : g ≤ W.length) :
    A.Forced W g ↔
      ∀ u ∈ C.U, ∀ v ∈ C.Vbot,
        A.Complete (u ++ W ++ v) → A.Boundary (u ++ W ++ v) (u.length + g) := by
  constructor
  · exact fun h u _ v _ hx ↦ h u v hx
  · intro h a c hx
    by_contra hcross
    obtain ⟨u, hu, v, hv, hx', hcross'⟩ := C.crossing hg hx hcross
    exact hcross' (h u hu v hv hx')

/-- The characterization that opens the membership proof of Appendix A: `(W, o)` is a certified
split window exactly when `o < k` and, in every completely tokenizable `u W v` with `u ∈ 𝒰` and
`v ∈ 𝒱`, the token containing the last byte of the occurrence at offset `|u|` begins at gap `o`. -/
theorem ShortContexts.certifiedWindow_iff (C : A.ShortContexts) {W : List α} {o : ℕ} :
    A.CertifiedWindow W o ↔
      o < W.length ∧ ∀ u ∈ C.U, ∀ v ∈ C.V, A.Complete (u ++ W ++ v) →
        A.Covers (u ++ W ++ v) (u.length + o) (u.length + W.length - 1) := by
  constructor
  · exact fun h ↦ ⟨h.1, fun u _ v _ hx ↦ h.2 u v hx⟩
  · rintro ⟨ho, h⟩
    refine ⟨ho, fun a c hx ↦ ?_⟩
    by_contra href
    obtain ⟨u, hu, v, hv, hx', href'⟩ := C.refutation hx href
    exact href' (h u hu v hv hx')

/-- The characterization that opens the membership proof of Proposition 3: `(W, o)` is a witnessed
certified split window exactly when `u W v` is completely tokenizable for some `u ∈ 𝒰` and `v ∈ 𝒱`,
and in every completely tokenizable `u W v` with `u ∈ 𝒰` and `v ∈ 𝒱` the token containing the last
byte of the occurrence at offset `|u|` begins at gap `o`. -/
theorem ShortContexts.witnessed_iff (C : A.ShortContexts) {W : List α} {o : ℕ} :
    A.Witnessed W o ↔
      o < W.length ∧ (∃ u ∈ C.U, ∃ v ∈ C.V, A.Complete (u ++ W ++ v)) ∧
        ∀ u ∈ C.U, ∀ v ∈ C.V, A.Complete (u ++ W ++ v) →
          A.Covers (u ++ W ++ v) (u.length + o) (u.length + W.length - 1) := by
  rw [Witnessed, C.certifiedWindow_iff]
  constructor
  · rintro ⟨⟨ho, h⟩, hocc⟩
    obtain ⟨u, hu, v, hv, hx⟩ := C.occurs hocc
    exact ⟨ho, ⟨u, hu, v, C.Vbot_subset_V hv, hx⟩, h⟩
  · rintro ⟨ho, ⟨u, -, v, -, hx⟩, h⟩
    exact ⟨⟨ho, h⟩, u, v, hx⟩

/-! ### Sanity: the predicates in general -/

/-- A word `u_q` exists exactly for the states that a non-empty word leads to from `q₀`. -/
theorem exists_isShortestEntry_iff {q : σ} :
    (∃ u, A.IsShortestEntry q u) ↔ ∃ u, u ≠ [] ∧ A.run A.init u = some q :=
  ⟨fun ⟨u, hu, _⟩ ↦ ⟨u, hu⟩, fun h ↦ exists_shortest_word (P := A.Entry q) h⟩

/-- The states of a literal token set's automaton that a transition leads to are prefixes of its
words. -/
theorem trie_step_mem_prefixes [DecidableEq α] {L : List (List α)} (q : List α) (a : α)
    (q' : List α) (h : (trie L).step q a = some q') :
    q' ∈ {q | q ∈ prefixes L} := by
  obtain ⟨rfl, hp⟩ := trie_step.1 h
  exact hp

end Automaton

end SplitPoints

namespace SplitWindows

namespace Examples

open SplitPoints SplitPoints.Automaton SplitWindows.Examples.Sym

/-! ### Sanity: the lists over `{a, ab, b}` and the bounds over `{a, abx, b, x}` -/

/-- Over `{a, ab, b}`, `a` is the word `u_q` of the state reached by `a`, and it is not one for the
state reached by `ab`. The start state has none, since nothing enters the root of a trie. -/
theorem strictOne_entries :
    strictOne.IsShortestEntry [a] [a] ∧ ¬ strictOne.IsShortestEntry [a, b] [a] ∧
      ¬ ∃ u, strictOne.IsShortestEntry [] u := by
  refine ⟨⟨⟨by decide, by decide⟩, fun u' hu' ↦ List.length_pos_iff.2 hu'.1⟩, fun h ↦ ?_, ?_⟩
  · exact absurd h.1.2 (by decide)
  · rintro ⟨u, ⟨hne, hrun⟩, -⟩
    exact hne (trie_run.1 hrun).1.symm

/-- Over `{a, ab, b}`, `b` is the word `v_{p,⊥}` of the state `p` reached by `a`. With `b` the start
state that state has no word: the only accepted continuation is `b`, which the start state accepts
too. The state reached by `ab`, which has no transition, has no word either. -/
theorem strictOne_exits :
    strictOne.IsShortestExit [a] none [b] ∧ (¬ ∃ v, strictOne.Exit [a] (some []) v) ∧
      ¬ ∃ v, strictOne.Exit [a, b] none v := by
  refine ⟨⟨⟨by decide, ⟨[a, b], by decide, trie_accepting.2 (by decide)⟩,
    fun v' _ _ ↦ not_acceptsFrom_none v'⟩,
    fun v' hv' ↦ List.length_pos_iff.2 hv'.1⟩, ?_, ?_⟩
  · rintro ⟨v, hne, ⟨q, hq, hacc⟩, hpre⟩
    obtain ⟨rfl, -⟩ := trie_run.1 hq
    have hv : v = [b] := by simpa [hne] using trie_accepting.1 hacc
    subst hv
    exact hpre [b] (by decide) List.prefix_rfl ⟨[b], by decide, trie_accepting.2 (by decide)⟩
  · rintro ⟨v, hne, ⟨q, hq, -⟩, -⟩
    obtain ⟨-, hv | hv⟩ := trie_run.1 hq
    · exact hne hv
    · have hlen : ∀ r ∈ prefixes [[a], [a, b], [b]], r.length ≤ 2 := by decide
      have := hlen _ hv
      have := List.length_pos_iff.2 hne
      simp only [List.length_append, List.length_cons, List.length_nil] at *
      omega

/-- Over `{a, ab, b}` the factorization `ab` is greedy and the factorization `a, b` of the same word
is not. -/
theorem strictOne_greedy : strictOne.Greedy [[a, b]] ∧ ¬ strictOne.Greedy [[a], [b]] := by
  simp only [greedy_iff_isScan, IsScan]
  decide

/-- The automaton of `{a, abx, b, x}` has six live states, the prefixes of its words. -/
theorem anchored_prefixes_ncard : Set.ncard {q | q ∈ prefixes [[a], [a, b, x], [b], [x]]} = 6 := by
  have h : {q : List Sym | q ∈ prefixes [[a], [a, b, x], [b], [x]]} =
      ↑(prefixes [[a], [a, b, x], [b], [x]]).toFinset := by
    ext q
    simp
  rw [h, Set.ncard_coe_finset]
  decide

/-- The third bound at work over `{a, abx, b, x}`: in `abx` the token containing the last byte of
the window `ab` does not begin at gap 1, so some completely tokenizable input shows this between a
left context of at most 6 bytes and a right context of at most 36. -/
theorem anchored_short_refutation :
    ∃ u v : List Sym, anchored.Complete (u ++ [a, b] ++ v) ∧
      ¬ anchored.Covers (u ++ [a, b] ++ v) (u.length + 1) (u.length + 2 - 1) ∧
      u.length ≤ 6 ∧ v.length ≤ 6 ^ 2 := by
  have h := exists_short_refutation_of_targets (A := anchored)
    (Q := {q | q ∈ prefixes [[a], [a, b, x], [b], [x]]})
      (List.finite_toSet _) trie_step_mem_prefixes
    (a := []) (W := [a, b]) (c := [x]) (o := 1) anchored_covers.2.2.1
    (fun hc ↦ absurd (hc.unique anchored_covers.2.2.2) (by decide))
  rwa [anchored_prefixes_ncard] at h

/-- The six prefixes are the live states of the automaton of `{a, abx, b, x}`. -/
theorem anchored_live_ncard : {q | anchored.Live q}.Finite ∧ {q | anchored.Live q}.ncard = 6 := by
  have h : {q | anchored.Live q} = {q : List Sym | q ∈ prefixes [[a], [a, b, x], [b], [x]]} := by
    ext q
    exact trie_live
  rw [h]
  exact ⟨List.finite_toSet _, anchored_prefixes_ncard⟩

/-- In the input `abx` the token containing the last byte of the window `ab` does not begin at gap
1. -/
theorem anchored_not_covers : anchored.Complete [a, b, x] ∧ ¬ anchored.Covers [a, b, x] 1 1 :=
  ⟨anchored_covers.2.2.1, fun hc ↦ absurd (hc.unique anchored_covers.2.2.2) (by decide)⟩

/-- The second bound at work over `{a, abx, b, x}`: a token crosses gap 1 of the window `ab` in
`abx`, so one does in a completely tokenizable input with contexts of at most 6 bytes each. -/
theorem anchored_short_crossing :
    ∃ u v : List Sym, anchored.Complete (u ++ [a, b] ++ v) ∧
      ¬ anchored.Boundary (u ++ [a, b] ++ v) (u.length + 1) ∧
      u.length ≤ 6 ∧ v.length ≤ 6 := by
  have h := exists_short_crossing_of_targets (A := anchored)
    (Q := {q | q ∈ prefixes [[a], [a, b, x], [b], [x]]})
      (List.finite_toSet _) trie_step_mem_prefixes
    (a := []) (W := [a, b]) (c := [x]) (g := 1) (by decide) anchored_covers.2.2.1 (by decide)
  rwa [anchored_prefixes_ncard] at h

end Examples

end SplitWindows
