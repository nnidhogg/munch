module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Option
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.SetTheory.Cardinal.Finite
public import SplitWindows.Labels

/-!
# Theorem 14, shortest windows of the definition

Theorem 14 (Shortest windows of the definition): the count of the labels of the gaps of a window,
and the bound `(n + 1) 7^n + 4^n + 1` on the length of a shortest certified split window and of a
shortest witnessed one over a token automaton of `n` states.
-/

@[expose] public section

namespace SplitPoints

namespace Automaton

universe u v w

variable {α : Type u} {σ : Type v} {τ : Type w} {A : Automaton α σ τ}

/-! ### The implications between the answers -/

/-- `R` implies `O`: an input that answers guarded refutation answers occurrence. -/
theorem occT_snd_of_grdT_snd {b : Option σ} {T : List α} (h : (A.grdT b T).2 = true) :
    (A.occT T).2 = true := by
  cases T with
  | nil => cases h
  | cons a T =>
    obtain ⟨v, -, hc⟩ := (grdT_snd_iff b (List.cons_ne_nil a T)).1 h
    exact (occT_snd_iff (List.cons_ne_nil a T)).2 ⟨v, hc⟩

/-- `D` implies `O` at a gap up to the origin: an input that answers refutation answers occurrence.
-/
theorem occT_snd_of_refT_snd {P S : List α} (hS : S ≠ []) (h : (A.refT P S).2 = true) :
    (A.occT (P ++ S)).2 = true := by
  obtain ⟨v, hc, -⟩ := (refT_sem hS P).1.1 h
  exact (occT_snd_iff (by simp [hS])).2 ⟨v, hc⟩

/-- `G(p)` implies `H(p)`. -/
theorem GuardedCompletes.completes {b : Option σ} {p : σ} (h : A.GuardedCompletes b p) :
    A.Completes p := by
  obtain ⟨v, hv, -⟩ := h
  exact ⟨v, hv, trivial⟩

/-! ### The seven triples and the four pairs -/

/-- The seven triples of maps `(F, G, A)` of a state at a gap between the origin and the end:
`(ι, ι, ι)`, `(1, ι, ι)`, `(1, 1, ι)`, `(0, 0, 0)`, `(1, 0, 0)`, `(1, 1, 0)` and `(1, 1, 1)`. -/
def seven : Finset ((Bool → Bool) × (Bool → Bool) × (Bool → Bool)) :=
  {(id, id, id), (fun _ ↦ true, id, id), (fun _ ↦ true, fun _ ↦ true, id),
    (fun _ ↦ false, fun _ ↦ false, fun _ ↦ false), (fun _ ↦ true, fun _ ↦ false, fun _ ↦ false),
    (fun _ ↦ true, fun _ ↦ true, fun _ ↦ false), (fun _ ↦ true, fun _ ↦ true, fun _ ↦ true)}

/-- The four pairs of maps `(F, B)` of a state at a gap to the left of the origin: `(ι, ι)`,
`(0, 0)`, `(1, 0)` and `(1, 1)`. -/
def four : Finset ((Bool → Bool) × (Bool → Bool)) :=
  {(id, id), (fun _ ↦ false, fun _ ↦ false),
    (fun _ ↦ true, fun _ ↦ false), (fun _ ↦ true, fun _ ↦ true)}

/-- The seven triples are seven distinct triples. -/
theorem seven_card : seven.card = 7 := by decide

/-- The four pairs are four distinct pairs. -/
theorem four_card : four.card = 4 := by decide

/-- For Booleans `h` and `g` with `g` implying `h`, the triple `(x ↦ h || x, x ↦ g || x, ι)` is one
of the seven. -/
theorem mem_seven_of_none :
    ∀ h g : Bool, (g = true → h = true) →
      ((fun x ↦ h || x, fun x ↦ g || x, fun x ↦ x) : (Bool → Bool) ×
      (Bool → Bool) × (Bool → Bool)) ∈ seven := by
  decide

/-- For Booleans `h`, `g`, `o`, `r` with `g` implying `h` and `r` implying `o`, the constant triple
`(h || o, g || r, r)` is one of the seven. -/
theorem mem_seven_of_some :
    ∀ h g o r : Bool, (g = true → h = true) → (r = true → o = true) →
      ((fun _ ↦ h || o, fun _ ↦ g || r, fun _ ↦ r) : (Bool → Bool) ×
      (Bool → Bool) × (Bool → Bool)) ∈ seven := by
  decide

/-- For a Boolean `h`, the pair `(x ↦ h || x, x ↦ h || x)` is one of the four. -/
theorem mem_four_of_none : ∀ h : Bool,
    ((fun x ↦ h || x, fun x ↦ h || x) : (Bool → Bool) × (Bool → Bool)) ∈ four := by
  decide

/-- For Booleans `h`, `o`, `d` with `d` implying `o`, the constant pair `(h || o, h || d)` is one of
the four. -/
theorem mem_four_of_some : ∀ h o d : Bool, (d = true → o = true) →
    ((fun _ ↦ h || o, fun _ ↦ h || d) : (Bool → Bool) × (Bool → Bool)) ∈ four := by
  decide

open Classical in
/-- Between the origin and the end a state has one of seven triples of maps. When its run over the
rest of the window accepts at no gap after the start, `A` is the identity and `F` and `G` are each
the identity or constantly true, the second only if the first. When it accepts at one, the three
maps are constant, and `A` implies `G`, which implies `F`. -/
theorem triple_mem_seven (b : Option σ) (S : List α) (q : σ) :
    ((A.occT S).1 q, (A.grdT b S).1 q, A.amap b S q) ∈ seven := by
  have hF : (A.occT S).1 q = fun x ↦ ((A.run q S).elim false fun p ↦ decide (A.Completes p)) ||
      (A.lastAcc q S).elim x fun m ↦ (A.occT (S.drop m)).2 :=
        funext fun x ↦ tower_baseOf_apply _ S q x
  have hG : (A.grdT b S).1 q =
      fun x ↦ ((A.run q S).elim false fun p ↦ decide (A.GuardedCompletes b p)) ||
      (A.lastAcc q S).elim x fun m ↦ (A.grdT b (S.drop m)).2 :=
        funext fun x ↦ tower_baseOf_apply _ S q x
  have hA : A.amap b S q = fun x ↦ (A.lastAcc q S).elim x fun m ↦ (A.grdT b (S.drop m)).2 :=
    funext fun x ↦ amap_apply b S q x
  have hgh : ((A.run q S).elim false fun p ↦ decide (A.GuardedCompletes b p)) = true →
      ((A.run q S).elim false fun p ↦ decide (A.Completes p)) = true := by
    cases A.run q S with
    | none => exact id
    | some p =>
      simp only [Option.elim_some, decide_eq_true_eq]
      exact GuardedCompletes.completes
  rw [hF, hG, hA]
  cases hl : A.lastAcc q S with
  | none => exact mem_seven_of_none _ _ hgh
  | some m => exact mem_seven_of_some _ _ _ _ hgh occT_snd_of_grdT_snd

open Classical in
/-- To the left of the origin the two maps of a state are both the identity, or they are constant
with `B` implying `F`. -/
theorem pair_mem_four {S : List α} (hS : S ≠ []) (P : List α) (q : σ) :
    ((A.occT (P ++ S)).1 q, (A.refT P S).1 q) ∈ four := by
  have hF : (A.occT (P ++ S)).1 q =
      fun x ↦ ((A.run q (P ++ S)).elim false fun p ↦ decide (A.Completes p)) ||
      (A.lastAcc q (P ++ S)).elim x fun m ↦ (A.occT ((P ++ S).drop m)).2 :=
    funext fun x ↦ tower_baseOf_apply _ (P ++ S) q x
  have hB : (A.refT P S).1 q =
      fun x ↦ ((A.run q (P ++ S)).elim false fun p ↦ decide (A.Completes p)) ||
      (A.lastAcc q (P ++ S)).elim x fun m ↦
        if m ≤ P.length then (A.refT (P.drop m) S).2 else (A.occT ((P ++ S).drop m)).2 :=
    funext fun x ↦ refT_apply P S q x
  rw [hF, hB]
  cases hl : A.lastAcc q (P ++ S) with
  | none => exact mem_four_of_none _
  | some m =>
    refine mem_four_of_some _ _ _ fun hd ↦ ?_
    have hd' :
      (if m ≤ P.length then (A.refT (P.drop m) S).2 else (A.occT ((P ++ S).drop m)).2) = true := hd
    change (A.occT ((P ++ S).drop m)).2 = true
    by_cases hmP : m ≤ P.length
    · simp only [hmP, ↓reduceIte] at hd'
      rw [List.drop_append_of_le_length hmP]
      exact occT_snd_of_refT_snd hS hd'
    · simp only [hmP, ↓reduceIte] at hd'
      exact hd'

/-! ### The count of the labels -/

/-- Between the origin and the end there are at most `(n + 1) 7^n` labels: among more gaps than
that, two have the same label. -/
theorem exists_rightLabel_eq [Finite σ] {W : List α} {o : ℕ}
    (h : (Nat.card σ + 1) * 7 ^ Nat.card σ < W.length - o - 1) :
    ∃ c c', o < c ∧ c < c' ∧ c' < W.length ∧ A.rightLabel W o c = A.rightLabel W o c' := by
  classical
  have := Fintype.ofFinite σ
  have hmem : ∀ c ∈ Finset.Ioo o W.length,
      A.rightLabel W o c ∈
        (Fintype.piFinset fun _ : σ ↦ seven) ×ˢ (Finset.univ : Finset (Option σ)) :=
    fun c _ ↦ Finset.mem_product.2
      ⟨Fintype.mem_piFinset.2 fun q ↦ triple_mem_seven _ _ q, Finset.mem_univ _⟩
  have hcard : ((Fintype.piFinset fun _ : σ ↦ seven) ×ˢ (Finset.univ : Finset (Option σ))).card <
      (Finset.Ioo o W.length).card := by
    rw [Finset.card_product, Fintype.card_piFinset, Finset.prod_const,
      Finset.card_univ, Finset.card_univ,
      seven_card, Fintype.card_option, Nat.card_Ioo, ← Nat.card_eq_fintype_card, Nat.mul_comm]
    exact h
  obtain ⟨c, hc, c', hc', hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmem
  rw [Finset.mem_Ioo] at hc hc'
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact ⟨c, c', hc.1, hlt, hc'.2, heq⟩
  · exact ⟨c', c, hc'.1, hlt, hc.2, heq.symm⟩

/-- To the left of the origin there are at most `4^n` labels: among more gaps than that, two have
the same label. -/
theorem exists_leftLabel_eq [Finite σ] {W : List α} {o : ℕ} (ho : o < W.length)
    (h : 4 ^ Nat.card σ < o) :
    ∃ c c', c < c' ∧ c' < o ∧ A.leftLabel W o c = A.leftLabel W o c' := by
  classical
  have := Fintype.ofFinite σ
  have hS : W.drop o ≠ [] := List.ne_nil_of_length_pos (by rw [List.length_drop]; omega)
  have hmem : ∀ c ∈ Finset.range o, A.leftLabel W o c ∈ Fintype.piFinset fun _ : σ ↦ four := by
    intro c hc
    rw [Finset.mem_range] at hc
    have hd : W.drop c = (W.take o).drop c ++ W.drop o := by
      rw [← List.drop_append_of_le_length (by rw [List.length_take]; omega), List.take_append_drop]
    refine Fintype.mem_piFinset.2 fun q ↦ ?_
    rw [leftLabel, hd]
    exact pair_mem_four hS _ q
  have hcard : (Fintype.piFinset fun _ : σ ↦ four).card < (Finset.range o).card := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, four_card, Finset.card_range,
      ← Nat.card_eq_fintype_card]
    exact h
  obtain ⟨c, hc, c', hc', hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmem
  rw [Finset.mem_range] at hc hc'
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact ⟨c, c', hlt, hc', heq⟩
  · exact ⟨c', c, hlt, hc, heq.symm⟩

/-! ### The theorem -/

/-- A window longer than `(n + 1) 7^n + 4^n + 1` bytes has two gaps of the same label on one side of
its origin, and removing the bytes between them gives a shorter window that occurs exactly when it
does and is certified, at the byte of the origin, exactly when it is. -/
theorem exists_shorter_window [Finite σ] {W : List α} {o : ℕ} (ho : o < W.length)
    (hlen : (Nat.card σ + 1) * 7 ^ Nat.card σ + 4 ^ Nat.card σ + 1 < W.length) :
    ∃ W' o', W'.length < W.length ∧ (A.Occurs W ↔ A.Occurs W') ∧
      (A.CertifiedWindow W o ↔ A.CertifiedWindow W' o') := by
  by_cases hl : 4 ^ Nat.card σ < o
  · obtain ⟨c, c', hcc, hco, heq⟩ := exists_leftLabel_eq (A := A) ho hl
    obtain ⟨h1, h2⟩ := pump_left hcc hco ho heq
    refine ⟨_, _, ?_, h1, h2⟩
    rw [List.length_append, List.length_take, List.length_drop]
    omega
  · obtain ⟨c, c', hoc, hcc, hck, heq⟩ := exists_rightLabel_eq (A := A) (W := W) (o := o) (by omega)
    obtain ⟨h1, h2⟩ := pump_right hoc hcc hck heq
    refine ⟨_, _, ?_, h1, h2⟩
    rw [List.length_append, List.length_take, List.length_drop]
    omega

/-- Theorem 14, certified split windows: over a token automaton of `n` states, if the token set has
a certified split window then it has one of at most `(n + 1) 7^n + 4^n + 1` bytes. -/
theorem exists_short_certifiedWindow [Finite σ] (h : ∃ W o, A.CertifiedWindow W o) :
    ∃ W o, A.CertifiedWindow W o ∧
      W.length ≤ (Nat.card σ + 1) * 7 ^ Nat.card σ + 4 ^ Nat.card σ + 1 := by
  obtain ⟨W, o, hW⟩ := h
  induction hk : W.length using Nat.strongRecOn generalizing W o with
  | ind k ih =>
    by_cases hle : W.length ≤ (Nat.card σ + 1) * 7 ^ Nat.card σ + 4 ^ Nat.card σ + 1
    · exact ⟨W, o, hW, hle⟩
    · obtain ⟨W', o', hlt, -, hcert⟩ := exists_shorter_window (A := A) hW.1 (by omega)
      exact ih W'.length (hk ▸ hlt) W' o' (hcert.1 hW) rfl

/-- Theorem 14, witnessed windows: over a token automaton of `n` states, if the token set has a
witnessed certified split window then it has one of at most `(n + 1) 7^n + 4^n + 1` bytes. -/
theorem exists_short_witnessed [Finite σ] (h : ∃ W o, A.Witnessed W o) :
    ∃ W o, A.Witnessed W o ∧ W.length ≤ (Nat.card σ + 1) * 7 ^ Nat.card σ + 4 ^ Nat.card σ + 1 := by
  obtain ⟨W, o, hW⟩ := h
  induction hk : W.length using Nat.strongRecOn generalizing W o with
  | ind k ih =>
    by_cases hle : W.length ≤ (Nat.card σ + 1) * 7 ^ Nat.card σ + 4 ^ Nat.card σ + 1
    · exact ⟨W, o, hW, hle⟩
    · obtain ⟨W', o', hlt, hocc, hcert⟩ := exists_shorter_window (A := A) hW.1.1 (by omega)
      exact ih W'.length (hk ▸ hlt) W' o' ⟨hcert.1 hW.1, hocc.1 hW.2⟩ rfl

/-! ### The opening remark: only the live states count -/

variable (A)

open Classical in
/-- The automaton `A` with the states that are not live removed, when `q₀` is live. -/
noncomputable def liveAut (h₀ : A.Live A.init) : Automaton α {q // A.Live q} τ where
  init := ⟨A.init, h₀⟩
  step q a := (A.step q.1 a).bind fun r ↦ if h : A.Live r then some ⟨r, h⟩ else none
  accept q := A.accept q.1

variable {A}

/-- The live automaton steps from `q` to `q'` on `a` exactly when `A` does. -/
theorem liveAut_step_eq_some {h₀ : A.Live A.init} {q q' : {q // A.Live q}} {a : α} :
    (A.liveAut h₀).step q a = some q' ↔ A.step q.1 a = some q'.1 := by
  simp only [liveAut]
  constructor
  · intro h
    cases hs : A.step q.1 a with
    | none =>
      rw [hs] at h
      cases h
    | some r =>
      rw [hs, Option.bind_some] at h
      by_cases hr : A.Live r
      · rw [dite_eq_left hr] at h
        cases h
        rfl
      · rw [dite_eq_right hr] at h
        cases h
  · intro h
    rw [h, Option.bind_some, dite_eq_left q'.2]

/-- A run of the live automaton is a run of `A`. -/
theorem liveAut_run {h₀ : A.Live A.init} {q q' : {q // A.Live q}} {u : List α}
    (h : (A.liveAut h₀).run q u = some q') : A.run q.1 u = some q'.1 := by
  induction u generalizing q with
  | nil =>
    cases h
    rfl
  | cons a u ih =>
    obtain ⟨r, hr, hru⟩ := (A.liveAut h₀).run_cons_eq_some.1 h
    exact A.run_cons_eq_some.2 ⟨r.1, liveAut_step_eq_some.1 hr, ih hru⟩

/-- A run to a state from which an accepting state can be reached passes live states only. -/
theorem liveAut_run_of {h₀ : A.Live A.init} {q : {q // A.Live q}} {u : List α} {r : σ}
    (h : A.run q.1 u = some r) (hr : A.CoAcc r) :
    ∃ hl : A.Live r, (A.liveAut h₀).run q u = some ⟨r, hl⟩ := by
  induction u generalizing q with
  | nil =>
    cases h
    exact ⟨q.2, rfl⟩
  | cons a u ih =>
    obtain ⟨r₁, hr₁, hru⟩ := A.run_cons_eq_some.1 h
    have hl₁ : A.Live r₁ := ⟨q.2.1.step hr₁, CoAcc.of_run hru hr⟩
    obtain ⟨hl, hrun⟩ := ih (q := ⟨r₁, hl₁⟩) hru
    exact ⟨hl, (A.liveAut h₀).run_cons_eq_some.2 ⟨⟨r₁, hl₁⟩, liveAut_step_eq_some.2 hr₁, hrun⟩⟩

/-- The live automaton accepts the same prefixes, with the same tokens, as `A`. -/
theorem liveAut_match {h₀ : A.Live A.init} {w : List α} {n : ℕ} {t : τ} :
    (A.liveAut h₀).Match w n t ↔ A.Match w n t := by
  constructor
  · rintro ⟨h0, hle, qa, hrun, hacc⟩
    exact ⟨h0, hle, qa.1, liveAut_run hrun, hacc⟩
  · rintro ⟨h0, hle, qa, hrun, hacc⟩
    obtain ⟨hl, hrun'⟩ :=
      liveAut_run_of (h₀ := h₀) (q := ⟨A.init, h₀⟩) hrun (Accepting.coAcc ⟨t, hacc⟩)
    exact ⟨h0, hle, ⟨qa, hl⟩, hrun', hacc⟩

/-- Removing the states that are not live changes no scan. -/
theorem liveAut_tok {h₀ : A.Live A.init} (w : List α) : (A.liveAut h₀).tok w = A.tok w := by
  induction hn : w.length using Nat.strongRecOn generalizing w with
  | ind k ih =>
    rcases A.tok_cases w with ⟨hnil, hno⟩ | ⟨n, t, hl, htok⟩
    · rw [hnil]
      exact tok_of_no_match fun n t hm ↦ hno n t (liveAut_match.1 hm)
    · have hl' : (A.liveAut h₀).LongestMatch w n t :=
        ⟨liveAut_match.2 hl.1, fun m t' hm ↦ hl.2 m t' (liveAut_match.1 hm)⟩
      have hpos := hl.1.pos
      have hle := hl.1.le_length
      rw [htok, tok_of_longestMatch hl',
        ih (w.drop n).length (by rw [List.length_drop]; omega) _ rfl]

/-- The live automaton has the same completely tokenizable inputs as `A`. -/
theorem liveAut_complete {h₀ : A.Live A.init} {x : List α} :
    (A.liveAut h₀).Complete x ↔ A.Complete x := by
  simp only [Complete, con, liveAut_tok]

/-- In the live automaton the token that contains an offset begins where it does in `A`. -/
theorem liveAut_covers {h₀ : A.Live A.init} {x : List α} {s p : ℕ} :
    (A.liveAut h₀).Covers x s p ↔ A.Covers x s p := by
  simp only [Covers, offs, liveAut_tok]

/-- The live automaton has the same certified split windows as `A`. -/
theorem liveAut_certifiedWindow {h₀ : A.Live A.init} {W : List α} {o : ℕ} :
    (A.liveAut h₀).CertifiedWindow W o ↔ A.CertifiedWindow W o := by
  simp only [CertifiedWindow, liveAut_complete, liveAut_covers]

/-- A window occurs for the live automaton exactly when it occurs for `A`. -/
theorem liveAut_occurs {h₀ : A.Live A.init} {W : List α} :
    (A.liveAut h₀).Occurs W ↔ A.Occurs W := by
  simp only [Occurs, liveAut_complete]

/-- When `q₀` is not live only the empty input is completely tokenizable. -/
theorem eq_nil_of_complete_of_not_live (h₀ : ¬ A.Live A.init) {x : List α} (hx : A.Complete x) :
    x = [] := by
  by_contra hne
  obtain ⟨n, t, hl⟩ := hx.exists_longestMatch hne
  obtain ⟨-, -, qa, hrun, hacc⟩ := hl.1
  exact h₀ ⟨A.reachable_init, CoAcc.of_run hrun (Accepting.coAcc ⟨t, hacc⟩)⟩

/-- When `q₀` is not live every window of one byte is certified. -/
theorem certifiedWindow_of_not_live (h₀ : ¬ A.Live A.init) (a : α) : A.CertifiedWindow [a] 0 := by
  refine ⟨Nat.one_pos, fun u v hx ↦ ?_⟩
  have := eq_nil_of_complete_of_not_live h₀ hx
  simp at this

/-- Theorem 14 with `n` read as the number of live states, certified split windows. -/
theorem exists_short_certifiedWindow_live [Finite {q // A.Live q}]
    (h : ∃ W o, A.CertifiedWindow W o) :
    ∃ W o, A.CertifiedWindow W o ∧
      W.length ≤
        (Nat.card {q // A.Live q} + 1) * 7 ^ Nat.card {q // A.Live q} +
        4 ^ Nat.card {q // A.Live q} + 1 := by
  by_cases h₀ : A.Live A.init
  · obtain ⟨W, o, hW⟩ := h
    obtain ⟨W', o', hW', hlen⟩ := exists_short_certifiedWindow (A := A.liveAut h₀)
      ⟨W, o, liveAut_certifiedWindow.2 hW⟩
    exact ⟨W', o', liveAut_certifiedWindow.1 hW', hlen⟩
  · obtain ⟨W, o, hW⟩ := h
    cases W with
    | nil => exact absurd hW.1 (Nat.not_lt_zero _)
    | cons a W => exact ⟨[a], 0, certifiedWindow_of_not_live h₀ a, by simp⟩

/-- Theorem 14 with `n` read as the number of live states, witnessed windows. -/
theorem exists_short_witnessed_live [Finite {q // A.Live q}] (h : ∃ W o, A.Witnessed W o) :
    ∃ W o, A.Witnessed W o ∧
      W.length ≤
        (Nat.card {q // A.Live q} + 1) * 7 ^ Nat.card {q // A.Live q} +
        4 ^ Nat.card {q // A.Live q} + 1 := by
  obtain ⟨W, o, hW⟩ := h
  by_cases h₀ : A.Live A.init
  · obtain ⟨W', o', hW', hlen⟩ := exists_short_witnessed (A := A.liveAut h₀)
      ⟨W, o, liveAut_certifiedWindow.2 hW.1, liveAut_occurs.2 hW.2⟩
    exact ⟨W', o', ⟨liveAut_certifiedWindow.1 hW'.1, liveAut_occurs.1 hW'.2⟩, hlen⟩
  · obtain ⟨u, v, hx⟩ := hW.2
    have := eq_nil_of_complete_of_not_live h₀ hx
    have hlen := congrArg List.length this
    have ho := hW.1.1
    simp only [List.length_append, List.length_nil] at hlen
    omega

end Automaton

end SplitPoints

namespace SplitWindows

namespace Examples

open SplitPoints SplitPoints.Automaton

/-! ### Sanity: the token set whose only word is a single byte -/

/-- The automaton of the token set whose only word is the single byte: two states, the start and the
accepting state after one byte. -/
def oneByte : Automaton Unit Bool Unit where
  init := false
  step q _ := if q then none else some true
  accept q := if q then some () else none

/-- The longest match of every non-empty input is its first byte. -/
theorem oneByte_longestMatch (a : Unit) (x : List Unit) : oneByte.LongestMatch (a :: x) 1 () := by
  refine ⟨⟨Nat.one_pos, by simp, true, rfl, rfl⟩, fun m t hm ↦ ?_⟩
  obtain ⟨q', hq', h | ⟨m', rfl, hm'⟩⟩ := matchFrom_cons.1 hm
  · exact Nat.le_of_eq h.1
  · cases Option.some.inj hq'
    cases x with
    | nil => exact absurd hm' matchFrom_nil
    | cons c x =>
      obtain ⟨q'', hq'', -⟩ := matchFrom_cons.1 hm'
      cases hq''

/-- Every offset of an input is a boundary. -/
theorem oneByte_boundary (x : List Unit) {i : ℕ} (hi : i ≤ x.length) : oneByte.Boundary x i := by
  induction x generalizing i with
  | nil =>
    rw [show i = 0 by simpa using hi]
    exact boundary_zero _
  | cons a x ih =>
    rw [boundary_iff_zero_or_drop (oneByte_longestMatch a x)]
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · exact Or.inl h0
    · exact Or.inr ⟨h0, ih (by simp at hi; omega)⟩

/-- A window is certified at its last byte. -/
theorem oneByte_certifiedWindow {W : List Unit} {o : ℕ} (ho : o + 1 = W.length) :
    oneByte.CertifiedWindow W o := by
  refine ⟨by omega, fun u v hx ↦
    covers_iff.2 ⟨oneByte_boundary _ (by simp; omega), by omega, ?_, fun i h1 h2 ↦ ?_⟩⟩
  · rw [show oneByte.con (u ++ W ++ v) = (u ++ W ++ v).length from hx]
    simp
    omega
  · omega

/-- The window of three bytes is witnessed at its last byte. -/
theorem oneByte_witnessed : oneByte.Witnessed [(), (), ()] 2 :=
  ⟨oneByte_certifiedWindow rfl, [], [],
    (boundary_length_iff _).1 (oneByte_boundary _ (Nat.le_refl _))⟩

/-- Both states have a completion, the accepting state the empty one. -/
theorem oneByte_completes (p : Bool) : oneByte.Completes p := by
  cases p
  · exact ⟨[()], ⟨true, rfl, (), rfl⟩, trivial⟩
  · exact ⟨[], ⟨true, rfl, (), rfl⟩, trivial⟩

/-- `G` is stricter than `H`: with `b` the start state, the start state has no completion that meets
the condition on `b`, since `b` accepts after the first byte of any, while with `b = ⊥` it has one.
-/
theorem oneByte_guardedCompletes :
    ¬ oneByte.GuardedCompletes (some false) false ∧ oneByte.GuardedCompletes none false := by
  refine ⟨?_, [()], ⟨true, rfl, (), rfl⟩, fun v' _ _ ↦ not_acceptsFrom_none v'⟩
  rintro ⟨v, ⟨qa, hrun, t, hacc⟩, hq⟩
  cases v with
  | nil =>
    cases hrun
    cases hacc
  | cons a v => exact hq [a] (List.cons_ne_nil _ _) ⟨v, rfl⟩ ⟨true, rfl, (), rfl⟩

/-- The last accepting gap of a run: gap 1 from the start state, none from the accepting state. -/
theorem oneByte_lastAcc :
    oneByte.lastAcc false [(), ()] = some 1 ∧ oneByte.lastAcc true [(), ()] = none :=
  ⟨rfl, rfl⟩

/-- One step of the recursion from the right over the byte: the accepting state keeps the fallback,
and the start state takes the value of the map after the byte at the accepting state with the answer
there as fallback. -/
theorem oneByte_stepMap (a : Unit) (Φ : Bool → Bool → Bool) (y : Bool) :
    oneByte.stepMap a Φ y = fun q x ↦ if q then x else Φ true y := by
  funext q x
  cases q <;> rfl

/-- The start state is `false`. -/
theorem oneByte_init : oneByte.init = false := rfl

/-- The answers of the recursion on small windows: the window of one byte occurs, and the window of
two bytes is refuted at origin 0 and not at origin 1. -/
theorem oneByte_verdicts :
    oneByte.OccVerdict [()] ∧ oneByte.RefVerdict [(), ()] 0 ∧ ¬ oneByte.RefVerdict [(), ()] 1 := by
  have h1 : oneByte.CertifiedWindow [(), ()] 1 := oneByte_certifiedWindow rfl
  refine ⟨(occurs_iff_occVerdict (by simp)).1
    ⟨[], [], (boundary_length_iff _).1 (oneByte_boundary _ (Nat.le_refl _))⟩,
    ?_, (certifiedWindow_iff_not_refVerdict.1 h1).2⟩
  by_contra hno
  have h0 : oneByte.CertifiedWindow [(), ()] 0 :=
    certifiedWindow_iff_not_refVerdict.2 ⟨by decide, hno⟩
  have hx : oneByte.Complete ([] ++ [(), ()] ++ []) :=
    (boundary_length_iff _).1 (oneByte_boundary _ (Nat.le_refl _))
  exact absurd ((h0.2 [] [] hx).unique (h1.2 [] [] hx)) (by decide)

/-- Two gaps to the left of the origin with the same label. -/
theorem oneByte_leftLabel :
    oneByte.leftLabel [(), (), ()] 2 0 = oneByte.leftLabel [(), (), ()] 2 1 := by
  funext q
  cases q <;>
  simp [leftLabel, occT, refT, amap, grdT, tower, maps, oneByte_stepMap, baseOf, oneByte_init,
    show ∀ p, oneByte.CompletesWith (fun _ ↦ True) p from oneByte_completes]

/-- The pumping lemma shortens a window: removing the byte between gaps 0 and 1 of the window of
three bytes, which is witnessed at origin 2, leaves the window of two bytes witnessed at origin 1.
-/
theorem oneByte_pumped : oneByte.Witnessed [(), ()] 1 := by
  obtain ⟨h1, h2⟩ := pump_left (A := oneByte) (W := [(), (), ()]) (o := 2)
    (c := 0) (c' := 1) (by decide)
    (by decide) (by decide) oneByte_leftLabel
  exact ⟨h2.1 oneByte_witnessed.1, h1.1 oneByte_witnessed.2⟩

/-- Two gaps between the origin and the end with the same label, and two with different labels: the
run from the origin is in a state at gap 1 and undefined at gap 2. -/
theorem oneByte_rightLabel :
    oneByte.rightLabel [(), (), (), (), ()] 0 2 = oneByte.rightLabel [(), (), (), (), ()] 0 3 ∧
      oneByte.rightLabel [(), (), ()] 0 1 ≠ oneByte.rightLabel [(), (), ()] 0 2 := by
  constructor
  · refine Prod.ext (funext fun q ↦ ?_) rfl
    cases q <;>
    simp [rightLabel, occT, amap, grdT, tower, maps, oneByte_stepMap, baseOf, oneByte_init,
      show ∀ p, oneByte.CompletesWith (fun _ ↦ True) p from oneByte_completes]
  · intro h
    have h2 : oneByte.run oneByte.init [()] =
      oneByte.run oneByte.init [(), ()] := congrArg Prod.snd h
    cases h2

/-- The pumping lemma between the origin and the end: the window of five bytes is certified at
origin 0 exactly when the window of four bytes is, and neither is. -/
theorem oneByte_pumped_right :
    (oneByte.CertifiedWindow [(), (), (), (), ()] 0 ↔ oneByte.CertifiedWindow [(), (), (), ()] 0) ∧
      ¬ oneByte.CertifiedWindow [(), (), (), ()] 0 := by
  refine ⟨(pump_right (A := oneByte) (W := [(), (), (), (), ()]) (o := 0) (c := 2)
    (c' := 3) (by decide) (by decide)
    (by decide) oneByte_rightLabel.1).2, fun h0 ↦ ?_⟩
  have h3 : oneByte.CertifiedWindow [(), (), (), ()] 3 := oneByte_certifiedWindow rfl
  have hx : oneByte.Complete ([] ++ [(), (), (), ()] ++ []) :=
    (boundary_length_iff _).1 (oneByte_boundary _ (Nat.le_refl _))
  exact absurd ((h0.2 [] [] hx).unique (h3.2 [] [] hx)) (by decide)

/-- Theorem 14 at work over two states: a witnessed window of at most `3 · 7² + 4² + 1` bytes
exists. -/
theorem oneByte_short : ∃ W o, oneByte.Witnessed W o ∧ W.length ≤ (2 + 1) * 7 ^ 2 + 4 ^ 2 + 1 := by
  have h := exists_short_witnessed ⟨_, _, oneByte_witnessed⟩
  rwa [Nat.card_eq_fintype_card, Fintype.card_bool] at h

end Examples

end SplitWindows
