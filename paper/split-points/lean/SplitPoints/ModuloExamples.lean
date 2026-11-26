module

public import SplitPoints.Derive
public import SplitPoints.ModuloCheck

/-!
# The token sets of Section 5

The token sets of Section 5: the examples after Definitions 3 and 5, those of Propositions 3 and 4,
the two token sets after Theorem 7 and the named example of Section 6.1.
-/

@[expose] public section

namespace SplitPoints

namespace Examples

open Automaton

/-- The letters of the literal token sets. -/
inductive Ltr
  | a | b | c | d | k
  deriving DecidableEq

/-- The letters of the literal token sets form a finite type. -/
instance : Fintype Ltr := ⟨{.a, .b, .c, .d, .k}, by rintro ⟨⟩ <;> decide⟩

/-- Token kinds: two discarded kinds `D` and `E` and a kept kind `K`. -/
inductive Kind
  | D | E | K
  deriving DecidableEq

/-- The token kinds form a finite type. -/
instance : Fintype Kind := ⟨{.D, .E, .K}, by rintro ⟨⟩ <;> decide⟩

/-- The discarded set `I = {D, E}`. -/
abbrev Disc : Kind → Prop := fun t ↦ t ≠ .K

open Ltr Kind

/-! ### Proposition 4, the first change: `a`, `ab` of kind `D`, `b` of kind `E`, kept `k` -/

/-- The states of the automaton of `a`, `ab`, `b` and `k`. -/
inductive P₁
  | q0 | a | ab | b | k
  deriving DecidableEq

/-- The states of the automaton of `a`, `ab`, `b` and `k` form a finite type. -/
instance : Fintype P₁ := ⟨{.q0, .a, .ab, .b, .k}, by rintro ⟨⟩ <;> decide⟩

/-- The automaton of the literals `a` and `ab` of kind `D`, `b` of kind `E` and `k` of kind `K`. -/
def twoKinds : Automaton Ltr P₁ Kind where
  init := .q0
  step
    | .q0, a => some .a
    | .q0, b => some .b
    | .q0, k => some .k
    | .a, b => some .ab
    | _, _ => none
  accept
    | .a => some D
    | .ab => some D
    | .b => some E
    | .k => some K
    | .q0 => none

/-- Every state of the automaton of `a`, `ab`, `b` and `k` is live. -/
theorem twoKinds_live (q : P₁) : twoKinds.Live q := mem_liveMarks.1 (by revert q; decide)

/-- The states after `ab` and after `b` are equivalent once `D` and `E` share a color, and distinct.
-/
theorem twoKinds_equiv : twoKinds.EquivMod Disc .b .ab ∧ P₁.b ≠ P₁.ab :=
  ⟨EquivMod.of_bisim twoKinds_live (fun p r ↦ p = .b ∧ r = .ab) (by decide)
    (by decide) ⟨rfl, rfl⟩, by decide⟩

/-- Definition 4 admits `b`. -/
theorem twoKinds_co : twoKinds.CertifiedCo Disc b := by
  intro q hq hd
  have key : ∀ q, (twoKinds.step q b).isSome = true → q = .q0 ∨ q = .a := by decide
  rcases key q (by obtain ⟨q', hs, _⟩ := hd; rw [hs]; rfl) with rfl | rfl
  · exact Or.inl
      ⟨rfl, not_reEntrant_of_no_incoming (L := fun _ ↦ True) (fun _ _ ↦ trivial) (by decide)⟩
  · refine Or.inr
      ⟨⟨D, rfl, by decide⟩, ⟨.b, .ab, twoKinds_live _, rfl, twoKinds_live _, rfl, twoKinds_equiv.1⟩,
      fun p hs t ht ↦ ?_⟩
    have hp : p = .ab := Option.some.inj (hs.symm.trans rfl)
    exact tokens_of_closed (C := fun q ↦ q = .ab) (by decide) (by decide) hp ht

/-- Definition 3 refuses `b`: after `a` the scan advances on `b` to a state other than the one `q₀`
advances to. -/
theorem twoKinds_not_mod : ¬ twoKinds.CertifiedMod Disc b := by
  intro h
  rcases h .a (twoKinds_live _) ⟨.ab, rfl, twoKinds_live _⟩ with ⟨h0, _⟩ | ⟨_, ⟨p, _, h1, h2⟩, _⟩
  · exact absurd h0 (by decide)
  · exact absurd (h1.trans h2.symm) (by decide)

/-! ### Proposition 4, the second change: `a`, `b`, `c`, `ab` of kind `D`, kept `ac` -/

/-- The states of the minimized automaton of `a`, `b`, `c`, `ab` and `ac`. -/
inductive P₂
  | q0 | a | leaf | ac
  deriving DecidableEq

/-- The states of the minimized automaton of `a`, `b`, `c`, `ab` and `ac` form a finite type. -/
instance : Fintype P₂ := ⟨{.q0, .a, .leaf, .ac}, by rintro ⟨⟩ <;> decide⟩

/-- The automaton of the literals `a`, `b`, `c`, `ab` of kind `D` and `ac` of kind `K`. The states
accepting `ab`, `b` and `c` are one state. -/
def keptAfter : Automaton Ltr P₂ Kind where
  init := .q0
  step
    | .q0, a => some .a
    | .q0, b => some .leaf
    | .q0, c => some .leaf
    | .a, b => some .leaf
    | .a, c => some .ac
    | _, _ => none
  accept
    | .a => some D
    | .leaf => some D
    | .ac => some K
    | .q0 => none

/-- Every state of the automaton of `a`, `b`, `c`, `ab` and `ac` is live. -/
theorem keptAfter_live (q : P₂) : keptAfter.Live q := mem_liveMarks.1 (by revert q; decide)

/-- Definition 4 admits `b`. -/
theorem keptAfter_co : keptAfter.CertifiedCo Disc b := by
  intro q hq hd
  have key : ∀ q, (keptAfter.step q b).isSome = true → q = .q0 ∨ q = .a := by decide
  rcases key q (by obtain ⟨q', hs, _⟩ := hd; rw [hs]; rfl) with rfl | rfl
  · exact Or.inl
      ⟨rfl, not_reEntrant_of_no_incoming (L := fun _ ↦ True) (fun _ _ ↦ trivial) (by decide)⟩
  · refine Or.inr ⟨⟨D, rfl, by decide⟩,
      ⟨.leaf, .leaf, keptAfter_live _, rfl, keptAfter_live _, rfl,
        EquivMod.refl _⟩, fun p hs t ht ↦ ?_⟩
    have hp : p = .leaf := Option.some.inj (hs.symm.trans rfl)
    exact tokens_of_closed (C := fun q ↦ q = .leaf) (by decide) (by decide) hp ht

/-- Clauses 1 and 2 of Definition 3 hold after `a`, and its clause 3 fails there: the kept `ac` is
still reachable. So Definition 3 refuses `b`. -/
theorem keptAfter_not_mod :
    (∃ t, keptAfter.accept .a = some t) ∧ keptAfter.step keptAfter.init b = keptAfter.step .a b ∧
      keptAfter.Tokens .a K ∧ ¬ keptAfter.CertifiedMod Disc b := by
  have hK : keptAfter.Tokens .a K := ⟨[c], .ac, ⟨.ac, rfl, keptAfter_live _, rfl⟩, rfl⟩
  refine ⟨⟨D, rfl⟩, rfl, hK, fun h ↦ ?_⟩
  rcases h .a (keptAfter_live _) ⟨.leaf, rfl, keptAfter_live _⟩ with ⟨h0, _⟩ | ⟨_, _, h3⟩
  · exact absurd h0 (by decide)
  · exact absurd rfl (h3 K hK)

/-! ### Proposition 4, incompleteness: `a`, `b`, `c`, `abc` of kind `D`, kept `k` and `kk` -/

/-- The states of the automaton of `a`, `b`, `c`, `abc`, `k` and `kk`. -/
inductive P₃
  | q0 | a | ab | leaf | k1 | k2
  deriving DecidableEq

/-- The states of the automaton of `a`, `b`, `c`, `abc`, `k` and `kk` form a finite type. -/
instance : Fintype P₃ := ⟨{.q0, .a, .ab, .leaf, .k1, .k2}, by rintro ⟨⟩ <;> decide⟩

/-- The automaton of the literals `a`, `b`, `c`, `abc` of kind `D` and `k`, `kk` of kind `K`. -/
def rejoin : Automaton Ltr P₃ Kind where
  init := .q0
  step
    | .q0, a => some .a
    | .q0, b => some .leaf
    | .q0, c => some .leaf
    | .q0, k => some .k1
    | .a, b => some .ab
    | .ab, c => some .leaf
    | .k1, k => some .k2
    | _, _ => none
  accept
    | .a => some D
    | .leaf => some D
    | .k1 => some K
    | .k2 => some K
    | _ => none

/-- Every state of the automaton of `a`, `b`, `c`, `abc`, `k` and `kk` is live. -/
theorem rejoin_live (q : P₃) : rejoin.Live q := mem_liveMarks.1 (by revert q; decide)

/-- The state reached on `b`, on `c` and on `abc` has no transition. -/
theorem rejoin_leaf_dead : ∀ y, rejoin.step .leaf y = none := by decide

/-- Every cut before `b` is safe: a cut inside `abc` leaves `a` on the left, and the right chunk
emits `b` and `c` and rejoins the scan where `abc` ended. -/
theorem rejoin_safe : rejoin.SafeMod Disc b := by
  refine safeMod_of_cut fun u v m t hu hl _ ↦ ?_
  obtain ⟨q, p, qa, hq, hp, hz, hacc, hm⟩ := hl.1.cut_runs
  have key : ∀ q, (rejoin.step q b).isSome = true → q = .q0 ∨ q = .a := by decide
  rcases key q (by rw [hp]; rfl) with rfl | rfl
  · exact absurd hq (run_ne_init_of_no_incoming (by decide) hu)
  · have hp' : p = .ab := Option.some.inj (hp.symm.trans rfl)
    subst hp'
    -- the rest of the token is `c`
    have hzc : v.take m = [c] ∧ t = D := by
      cases hv : v.take m with
      | nil =>
        rw [hv] at hz
        cases Option.some.inj hz
        cases hacc
      | cons y z =>
        rw [hv] at hz
        obtain ⟨s, hs, hsz⟩ := rejoin.run_cons_eq_some.1 hz
        cases y <;> cases hs
        obtain ⟨rfl, rfl⟩ := run_of_dead (A := rejoin) (q := .leaf) rejoin_leaf_dead hsz
        exact ⟨rfl, (Option.some.inj hacc).symm⟩
    obtain ⟨hzc, rfl⟩ := hzc
    obtain ⟨rfl, v', rfl⟩ := take_eq_singleton hm hzc
    have htu : rejoin.tok u = [(D, u.length)] := tok_single hu hq rfl
    have h1 : rejoin.tok (b :: c :: v') = (D, 1) :: rejoin.tok (c :: v') :=
      tok_of_run_stuck (A := rejoin) (u := [b]) (qa := .leaf) (by simp) rfl rfl
        (fun y _ ↦ rejoin_leaf_dead y)
    have h2 : rejoin.tok (c :: v') = (D, 1) :: rejoin.tok v' :=
      tok_of_run_stuck (A := rejoin) (u := [c]) (qa := .leaf) (by simp) rfl rfl
        (fun y _ ↦ rejoin_leaf_dead y)
    refine ⟨by simp [Complete, con, htu], [(D, 1), (D, 1)], [], 1,
      Nat.le_refl 1, by simp [h1, h2], by simp,
      rfl, rfl, ?_⟩
    rw [htu]
    rfl

/-- Definition 4 refuses `b`: after `a` the scan advances on `b` to a state that observes reject,
and from `q₀` to one that observes discard. -/
theorem rejoin_not_co : ¬ rejoin.CertifiedCo Disc b := by
  intro h
  rcases h .a (rejoin_live _) ⟨.ab, rfl, rejoin_live _⟩ with ⟨h0, _⟩ |
    ⟨_, ⟨p₀, p, _, hs₀, _, hs, heq⟩, _⟩
  · exact absurd h0 (by decide)
  · have e₀ : p₀ = .leaf := Option.some.inj (hs₀.symm.trans rfl)
    have e : p = .ab := Option.some.inj (hs.symm.trans rfl)
    subst e₀ e
    exact absurd heq.obs_eq (by decide)

/-! ### After Theorem 7: discarded `a`, `ab`, `b`, `bc` and kept `c` -/

/-- The states of the automaton of `a`, `ab`, `b`, `bc` and `c`. -/
inductive P₄
  | q0 | a | ab | b | bc | c
  deriving DecidableEq

/-- The automaton of the literals `a`, `ab`, `b`, `bc` of kind `D` and `c` of kind `K`. -/
def perToken : Automaton Ltr P₄ Kind where
  init := .q0
  step
    | .q0, a => some .a
    | .q0, b => some .b
    | .q0, c => some .c
    | .a, b => some .ab
    | .b, c => some .bc
    | _, _ => none
  accept
    | .a => some D
    | .ab => some D
    | .b => some D
    | .bc => some D
    | .c => some K
    | .q0 => none

/-- The input `abc` scans as `ab` then `c`, while the chunks `a` and `bc` are both discarded and
both complete: a kept token vanishes. Each token that contains `b` can be cut there on its own, `ab`
into `a` and `b`. -/
theorem perToken_scans :
    perToken.tok [a, b, c] = [(D, 2), (K, 1)] ∧ perToken.tok [a] = [(D, 1)] ∧
      perToken.tok [b, c] = [(D, 2)] ∧ perToken.tok [b] = [(D, 1)] := by
  decide

/-- So `b` is not safe modulo the discarded kind. -/
theorem perToken_not_safe : ¬ perToken.SafeMod Disc b := by
  intro h
  have := (h [a, b, c] (by decide) 1 (by decide) (by decide) rfl).2.2
  revert this
  decide

/-! ### After Theorem 7: discarded `a`, `ab`, `b`, `d` and kept `bc`, `cd` of one kind -/

/-- The states of the automaton of `a`, `ab`, `b`, `d`, `bc` and `cd`. -/
inductive P₅
  | q0 | a | ab | b | bc | c | cd | d
  deriving DecidableEq

/-- The states of the automaton of `a`, `ab`, `b`, `d`, `bc` and `cd` form a finite type. -/
instance : Fintype P₅ := ⟨{.q0, .a, .ab, .b, .bc, .c, .cd, .d}, by rintro ⟨⟩ <;> decide⟩

/-- The automaton of the literals `a`, `ab`, `b`, `d` of kind `D` and `bc`, `cd` of kind `K`. -/
def moves : Automaton Ltr P₅ Kind where
  init := .q0
  step
    | .q0, a => some .a
    | .q0, b => some .b
    | .q0, c => some .c
    | .q0, d => some .d
    | .a, b => some .ab
    | .b, c => some .bc
    | .c, d => some .cd
    | _, _ => none
  accept
    | .a => some D
    | .ab => some D
    | .b => some D
    | .d => some D
    | .bc => some K
    | .cd => some K
    | _ => none

/-- Every state of the automaton of `a`, `ab`, `b`, `d`, `bc` and `cd` is live. -/
theorem moves_live (q : P₅) : moves.Live q := mem_liveMarks.1 (by revert q; decide)

/-- On `abcd` the kept token moves, from `cd` at offset two to `bc` at offset one. -/
theorem moves_scans :
    moves.tok [a, b, c, d] = [(D, 2), (K, 2)] ∧ moves.tok [a] = [(D, 1)] ∧
      moves.tok [b, c, d] = [(K, 2), (D, 1)] := by
  decide

/-- Every cut before `b` is safe. A cut inside `ab` leaves `a` on the left. If `cd` follows, the
right chunk emits `bc` and `d` where the scan of the whole emits `ab` and `cd`, and the two rejoin
after `d`; otherwise the right chunk emits `b` and rejoins at once. -/
theorem moves_safe : moves.SafeMod Disc b := by
  refine safeMod_of_cut fun u v m t hu hl hcompl ↦ ?_
  obtain ⟨q, p, qa, hq, hp, hz, hacc, hm⟩ := hl.1.cut_runs
  have key : ∀ q, (moves.step q b).isSome = true → q = .q0 ∨ q = .a := by decide
  rcases key q (by rw [hp]; rfl) with rfl | rfl
  · exact absurd hq (run_ne_init_of_no_incoming (by decide) hu)
  · have hp' : p = .ab := Option.some.inj (hp.symm.trans rfl)
    subst hp'
    have hdead : ∀ y, moves.step .ab y = none := by decide
    obtain ⟨hz0, rfl⟩ := run_of_dead hdead hz
    obtain rfl : m = 0 := take_eq_nil_of_le hm hz0
    obtain rfl : t = D := (Option.some.inj hacc).symm
    rw [List.drop_zero] at hcompl
    have htu : moves.tok u = [(D, u.length)] := tok_single hu hq rfl
    have hcu : moves.Complete u := by simp [Complete, con, htu]
    have hbdead : ∀ y, y ≠ c → moves.step .b y = none := by decide
    have hleaf : ∀ y, moves.step .bc y = none ∧
      moves.step .cd y = none ∧ moves.step .d y = none := by
      decide
    have hb1 : ∀ r : List Ltr, (∀ y, r.head? = some y → y ≠ c) →
      moves.tok (b :: r) = (D, 1) :: moves.tok r :=
      fun r hr ↦ tok_of_run_stuck (A := moves) (u := [b]) (qa := .b) (by simp) rfl rfl
        (fun y hy ↦ hbdead y (hr y hy))
    cases v with
    | nil =>
      exact ⟨hcu, [(D, 1)], [], 0, Nat.le_refl 0,
        by simpa using hb1 [] (by simp), by simp, rfl, rfl,
        by rw [htu]; rfl⟩
    | cons x v₁ =>
      by_cases hx : x = c
      · subst hx
        cases v₁ with
        | nil => exact absurd hcompl (by decide)
        | cons y v₂ =>
          by_cases hy : y = d
          · subst hy
            have h1 : moves.tok (b :: c :: d :: v₂) = (K, 2) :: moves.tok (d :: v₂) :=
              tok_of_run_stuck (A := moves) (u := [b, c]) (qa := .bc) (by simp) rfl rfl
                (fun y _ ↦ (hleaf y).1)
            have h2 : moves.tok (d :: v₂) = (D, 1) :: moves.tok v₂ :=
              tok_of_run_stuck (A := moves) (u := [d]) (qa := .d) (by simp) rfl rfl
                (fun y _ ↦ (hleaf y).2.2)
            have h3 : moves.tok (c :: d :: v₂) = (K, 2) :: moves.tok v₂ :=
              tok_of_run_stuck (A := moves) (u := [c, d]) (qa := .cd) (by simp) rfl rfl
                (fun y _ ↦ (hleaf y).2.1)
            exact ⟨hcu, [(K, 2), (D, 1)], [(K, 2)], 2, by omega,
              by simp [h1, h2], by simp [h3], rfl, rfl,
              by rw [htu]; rfl⟩
          · exfalso
            have hno : moves.tok (c :: y :: v₂) = [] := by
              refine tok_of_no_match fun n t' hn ↦ ?_
              obtain ⟨hn0, _, qb, hrun, haccb⟩ := hn
              obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
              rw [List.take_succ_cons] at hrun
              obtain ⟨s, hs, hrest⟩ := moves.run_cons_eq_some.1 hrun
              cases hs
              cases n' with
              | zero =>
                cases Option.some.inj hrest
                cases haccb
              | succ n'' =>
                rw [List.take_succ_cons] at hrest
                obtain ⟨s', hs', _⟩ := moves.run_cons_eq_some.1 hrest
                cases y <;> first | exact hy rfl | cases hs'
            rw [Complete, con, hno] at hcompl
            simp at hcompl
      · exact ⟨hcu, [(D, 1)], [], 0, Nat.le_refl 0,
          by simpa using hb1 (x :: v₁) (fun y hy ↦ by cases hy; exact hx), by simp, rfl, rfl,
          by rw [htu]; rfl⟩

/-- Both local tests refuse `b` on their clause 2: the state the restart reaches on `b` can still
reach the kept `bc`, the state past `ab` reaches nothing, and the two are neither equal nor
equivalent. -/
theorem moves_not_co :
    ¬ moves.EquivMod Disc .b .ab ∧ ¬ moves.CertifiedCo Disc b ∧ ¬ moves.CertifiedMod Disc b := by
  have hne : ¬ moves.EquivMod Disc .b .ab := by
    intro heq
    have h1 : moves.ObsAfter Disc .b [c] (.keep K) :=
      (obsAfter_cons_of_step (p' := .bc) rfl (moves_live _)).2 (obsAfter_nil.2 rfl)
    have h2 := (heq [c] (.keep K)).1 h1
    rw [obsAfter_cons_of_none (by rfl)] at h2
    cases h2
  have hco : ¬ moves.CertifiedCo Disc b := by
    intro h
    rcases h .a (moves_live _) ⟨.ab, rfl, moves_live _⟩ with ⟨h0, _⟩ |
      ⟨_, ⟨p₀, p, _, hs₀, _, hs, heq⟩, _⟩
    · exact absurd h0 (by decide)
    · have e₀ : p₀ = .b := Option.some.inj (hs₀.symm.trans rfl)
      have e : p = .ab := Option.some.inj (hs.symm.trans rfl)
      subst e₀ e
      exact hne heq
  exact ⟨hne, hco, fun h ↦ hco h.certifiedCo⟩

/-! ### Section 6.1: discarded `ab*` and `b+` beside a kept `c` -/

/-- The states of the automaton of `ab*`, `b+` and `c`. -/
inductive P₆
  | q0 | ab | bs | c
  deriving DecidableEq

/-- The states of the automaton of `ab*`, `b+` and `c` form a finite type. -/
instance : Fintype P₆ := ⟨{.q0, .ab, .bs, .c}, by rintro ⟨⟩ <;> decide⟩

/-- The automaton of `ab*` of kind `D`, `b+` of kind `E` and `c` of kind `K`. -/
def runs : Automaton Ltr P₆ Kind where
  init := .q0
  step
    | .q0, a => some .ab
    | .q0, b => some .bs
    | .q0, c => some .c
    | .ab, b => some .ab
    | .bs, b => some .bs
    | _, _ => none
  accept
    | .ab => some D
    | .bs => some E
    | .c => some K
    | .q0 => none

/-- Every state of the automaton of `ab*`, `b+` and `c` is live. -/
theorem runs_live (q : P₆) : runs.Live q := mem_liveMarks.1 (by revert q; decide)

/-- With the two discarded kinds one color, the states inside `b+` and inside `ab*` have the same
future. -/
theorem runs_equiv : runs.EquivMod Disc .bs .ab :=
  EquivMod.of_bisim runs_live (fun p r ↦ p = .bs ∧ r = .ab) (by decide) (by decide) ⟨rfl, rfl⟩

/-- The coalesced test admits `b`. -/
theorem runs_co : runs.CertifiedCo Disc b := by
  intro q hq hd
  have key : ∀ q, (runs.step q b).isSome = true → q = .q0 ∨ q = .ab ∨ q = .bs := by decide
  rcases key q (by obtain ⟨q', hs, _⟩ := hd; rw [hs]; rfl) with rfl | rfl | rfl
  · exact Or.inl
      ⟨rfl, not_reEntrant_of_no_incoming (L := fun _ ↦ True) (fun _ _ ↦ trivial) (by decide)⟩
  · refine Or.inr ⟨⟨D, rfl, by decide⟩, ⟨.bs, .ab, runs_live _, rfl, runs_live _, rfl, runs_equiv⟩,
      fun p hs t ht ↦ ?_⟩
    have hp : p = .ab := Option.some.inj (hs.symm.trans rfl)
    exact tokens_of_closed (C := fun q ↦ q = .ab) (by decide) (by decide) hp ht
  · refine Or.inr
      ⟨⟨E, rfl, by decide⟩, ⟨.bs, .bs, runs_live _, rfl, runs_live _, rfl, EquivMod.refl _⟩,
      fun p hs t ht ↦ ?_⟩
    have hp : p = .bs := Option.some.inj (hs.symm.trans rfl)
    exact tokens_of_closed (C := fun q ↦ q = .bs) (by decide) (by decide) hp ht

/-- Condition 2 of Definition 3 fails inside `ab*`, so the state-equality condition refuses `b`. -/
theorem runs_not_mod : ¬ runs.CertifiedMod Disc b := by
  intro h
  rcases h .ab (runs_live _) ⟨.ab, rfl, runs_live _⟩ with ⟨h0, _⟩ | ⟨_, ⟨p, _, h1, h2⟩, _⟩
  · exact absurd h0 (by decide)
  · exact absurd (h1.trans h2.symm) (by decide)

/-! ### After Definition 5: the single discarded token `ab` -/

/-- The states of the automaton of `ab`. -/
inductive P₇
  | q0 | a | ab
  deriving DecidableEq

/-- The automaton of the single literal `ab`, of kind `D`. -/
def single : Automaton Ltr P₇ Kind where
  init := .q0
  step
    | .q0, a => some .a
    | .a, b => some .ab
    | _, _ => none
  accept
    | .ab => some D
    | _ => none

/-- Cutting `ab` before `b` leaves two empty kept streams and two chunks neither of which tokenizes,
so `b` is not safe although the kept streams agree. -/
theorem single_cut :
    single.Complete [a, b] ∧ ¬ single.Complete [a] ∧ ¬ single.Complete [b] ∧
      kept Disc (single.tok [a, b]) = kept Disc (single.tok [a]) ++ kept Disc (single.tok [b]) ∧
      ¬ single.SafeMod Disc b := by
  refine ⟨by decide, by decide, by decide, by decide, fun h ↦ ?_⟩
  exact absurd (h [a, b] (by decide) 1 (by decide) (by decide) rfl).1 (by decide)

/-! ### Section 5: a line comment and an identifier -/

/-- The symbols of the comment example: the slash and two letters. -/
inductive Cs
  | slash | a | b
  deriving DecidableEq

/-- The states of the automaton of a line comment and an identifier. -/
inductive Pc
  | q0 | s | cm | id
  deriving DecidableEq

/-- The automaton of the line comment `//` followed by any symbols, of kind `D`, and of the
identifiers over the two letters, of kind `K`. -/
def comment : Automaton Cs Pc Kind where
  init := .q0
  step
    | .q0, .slash => some .s
    | .s, .slash => some .cm
    | .cm, _ => some .cm
    | .q0, .a => some .id
    | .q0, .b => some .id
    | .id, .a => some .id
    | .id, .b => some .id
    | _, _ => none
  accept
    | .cm => some D
    | .id => some K
    | _ => none

/-- Being discarded is not sufficient: cutting the comment `//ab` between its last two symbols
leaves the comment `//a`, which is discarded, and the identifier `b`, which is not. So the letter is
not safe modulo the comment kind, and no local test admits it. -/
theorem comment_cut :
    comment.tok [.slash, .slash, .a, .b] = [(D, 4)] ∧ comment.tok [.slash, .slash, .a] = [(D, 3)] ∧
      comment.tok [.b] = [(K, 1)] ∧ ¬ comment.SafeMod Disc .b ∧ ¬ comment.CertifiedCo Disc .b ∧
      ¬ comment.CertifiedMod Disc .b := by
  have hns : ¬ comment.SafeMod Disc .b := by
    intro h
    have := (h [.slash, .slash, .a, .b] (by decide) 3 (by decide) (by decide) rfl).2.2
    revert this
    decide
  exact ⟨by decide, by decide, by decide, hns, fun h ↦ hns h.safeMod, fun h ↦ hns h.safeMod⟩

/-! ### Proposition 3: identifiers, punctuation and a whitespace run -/

/-- The symbols of the whitespace example: a letter, a punctuation mark, space and newline. -/
inductive Wsym
  | x | semi | sp | nl
  deriving DecidableEq

/-- The symbols of the whitespace example form a finite type. -/
instance : Fintype Wsym := ⟨{.x, .semi, .sp, .nl}, by rintro ⟨⟩ <;> decide⟩

/-- The states of the automaton of identifiers, punctuation and whitespace runs. -/
inductive Pw
  | q0 | id | punct | ws
  deriving DecidableEq

/-- The states of the automaton of identifiers, punctuation and whitespace runs form a finite
type. -/
instance : Fintype Pw := ⟨{.q0, .id, .punct, .ws}, by rintro ⟨⟩ <;> decide⟩

/-- The automaton of identifiers, of kind `K`, a punctuation mark, of kind `E`, and whitespace runs
over space and newline, of kind `D`. -/
def whitespace : Automaton Wsym Pw Kind where
  init := .q0
  step
    | .q0, .x => some .id
    | .id, .x => some .id
    | .q0, .semi => some .punct
    | .q0, .sp => some .ws
    | .q0, .nl => some .ws
    | .ws, .sp => some .ws
    | .ws, .nl => some .ws
    | _, _ => none
  accept
    | .id => some K
    | .punct => some E
    | .ws => some D
    | .q0 => none

/-- Every state of the automaton of identifiers, punctuation and whitespace runs is live. -/
theorem whitespace_live (q : Pw) : whitespace.Live q := mem_liveMarks.1 (by revert q; decide)

/-- Newline is not certified: the state inside a whitespace run consumes it. -/
theorem whitespace_not_certified : ¬ whitespace.Certified .nl := fun h ↦
  absurd (h.1 .ws (whitespace_live _) ⟨.ws, rfl, whitespace_live _⟩) (by decide)

/-- Newline is certified modulo the whitespace kind: the run state accepts the whitespace token,
reaches no other token, and advancing on newline from it and from `q₀` reaches the run state either
way. -/
theorem whitespace_certifiedMod : whitespace.CertifiedMod (fun t ↦ t = D) .nl := by
  intro q hq hd
  have key : ∀ q, (whitespace.step q .nl).isSome = true → q = .q0 ∨ q = .ws := by decide
  rcases key q (by obtain ⟨q', hs, _⟩ := hd; rw [hs]; rfl) with rfl | rfl
  · exact Or.inl
      ⟨rfl, not_reEntrant_of_no_incoming (L := fun _ ↦ True) (fun _ _ ↦ trivial) (by decide)⟩
  · exact Or.inr ⟨⟨D, rfl⟩, ⟨.ws, whitespace_live _, rfl, rfl⟩,
      fun t ht ↦ tokens_of_closed (A := whitespace) (I := fun t ↦ t = D) (C := fun q ↦ q = Pw.ws)
        (by decide) (by decide) rfl ht⟩

/-! ### After Definition 3: the discarded token `a*` -/

/-- For the discarded `a*` the initial state is re-entrant, so `A(q₀)` fails; yet `C(q₀)` holds, `a`
is certified modulo `I`, and cutting `aa` replaces one discarded token by two. -/
theorem star_certifiedMod :
    ¬ star.ExactAlt () ∧ star.RelaxedAlt (fun t ↦ t = 1) Sym.a () ∧
      star.CertifiedMod (fun t ↦ t = 1) Sym.a ∧
      kept (fun t ↦ t = 1) (star.tok [Sym.a, Sym.a]) = [] ∧
      kept (fun t ↦ t = 1) (star.tok [Sym.a] ++ star.tok [Sym.a]) = [] := by
  have hC : star.RelaxedAlt (fun t ↦ t = 1) Sym.a () :=
    ⟨⟨1, rfl⟩, ⟨(), star_live, rfl, rfl⟩,
      fun t ht ↦ tokens_of_closed (A := star) (I := fun t ↦ t = 1) (C := fun _ ↦ True)
        (fun _ _ _ _ _ ↦ trivial) (fun _ t _ h ↦ (Option.some.inj h).symm) trivial ht⟩
  exact ⟨fun h ↦
    h.2 ⟨[Sym.a], by simp, (), rfl, star_live, rfl⟩, hC, fun _ _ _ ↦ Or.inr hC, by decide,
    by decide⟩

end Examples

end SplitPoints
