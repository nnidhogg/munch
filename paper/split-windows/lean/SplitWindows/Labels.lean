module

public import SplitWindows.Contexts
public import SplitWindows.GivenWindow

/-!
# The labels of Theorem 14

The semantic layer of Theorem 14 (Shortest windows of the definition): the questions asked of a
token that is followed through a window, the maps of a gap and their recursion from the right, the
label of a gap, the characterization of the windows that occur and of the certified pairs by the
maps of gap `0`, and the pumping lemma: removing the bytes between two gaps of equal label changes
neither answer.
-/

@[expose] public section

namespace SplitPoints

namespace Automaton

universe u v w

variable {α : Type u} {σ : Type v} {τ : Type w} (A : Automaton α σ τ)

/-! ### Completions -/

/-- The condition on `b` of a completion `v`: `δ(b, v')` accepts for no non-empty prefix `v'` of
`v`. -/
def Silent (b : Option σ) (v : List α) : Prop := ∀ v', v' ≠ [] → v' <+: v → ¬ A.AcceptsFrom b v'

/-- Some word, possibly empty, that satisfies `P` leads `p` to an accepting state. -/
def CompletesWith (P : List α → Prop) (p : σ) : Prop := ∃ v, A.AcceptsFrom (some p) v ∧ P v

/-- `H(p)`: some word, possibly empty, leads `p` to an accepting state. -/
def Completes (p : σ) : Prop := A.CompletesWith (fun _ ↦ True) p

/-- `G(p)`: some word `v`, possibly empty, leads `p` to an accepting state while `δ(b, v')` accepts
for no non-empty prefix `v'` of `v`. -/
def GuardedCompletes (b : Option σ) (p : σ) : Prop := A.CompletesWith (A.Silent b) p

/-! ### The last accepting gap of a run -/

/-- The run from `q` over `T` accepts at gap `m` of `T`. -/
def AccAt (q : σ) (T : List α) (m : ℕ) : Prop := ∃ qa, A.run q (T.take m) = some qa ∧ A.Accepting qa

/-- The last gap after the start, the end included, at which the run from `q` over `T` accepts, when
there is one. -/
def lastAcc : σ → List α → Option ℕ
  | _, [] => none
  | q, a :: T =>
    match A.step q a with
    | none => none
    | some r =>
      match lastAcc r T with
      | some m => some (m + 1)
      | none => if (A.accept r).isSome then some 1 else none

/-! ### The maps of a gap -/

/-- One step of the recursion from the right: the map of the gap before the byte `a` from the map
`Φ` of the gap after it and the answer `y` of a token that begins at the gap after it. -/
def stepMap (a : α) (Φ : σ → Bool → Bool) (y : Bool) : σ → Bool → Bool := fun q x ↦
  match A.step q a with
  | none => x
  | some r => Φ r (if (A.accept r).isSome then y else x)

/-- The map of the gap before `S` from the map `base` of the gap after it, with `y T` the answer of
a token that begins at the gap before the suffix `T`. -/
def maps (base : σ → Bool → Bool) (y : List α → Bool) : List α → σ → Bool → Bool
  | [] => base
  | a :: S => A.stepMap a (maps base y S) (y S)

/-- A map together with the answer of a token that begins at its gap, computed from the right: the
answer at the gap before a byte is the value of the map there at `q₀` with the fallback false. -/
def tower (base : σ → Bool → Bool) (y₀ : Bool) : List α → (σ → Bool → Bool) × Bool
  | [] => (base, y₀)
  | a :: S =>
    (A.stepMap a (tower base y₀ S).1 (tower base y₀ S).2,
      A.stepMap a (tower base y₀ S).1 (tower base y₀ S).2 A.init false)

open Classical in
/-- The map of the gap after the last byte of the window for completions that satisfy `P`: the token
is selected there, or the fallback stands. -/
noncomputable def baseOf (P : List α → Prop) : σ → Bool → Bool :=
  fun p x ↦ decide (A.CompletesWith P p) || x

/-- The map `F` of the gap before the suffix `S` of a window, with the answer `O` to occurrence of a
token that begins there. -/
noncomputable def occT (S : List α) : (σ → Bool → Bool) × Bool :=
  A.tower (A.baseOf fun _ ↦ True) false S

/-- The map `G` of the gap before the suffix `S` of a window, with the answer `R` to guarded
refutation of a token that begins there. -/
noncomputable def grdT (b : Option σ) (S : List α) : (σ → Bool → Bool) × Bool :=
  A.tower (A.baseOf (A.Silent b)) false S

/-- The map `A` of the gap before the suffix `S` of a window. -/
noncomputable def amap (b : Option σ) (S : List α) : σ → Bool → Bool :=
  A.maps (fun _ x ↦ x) (fun T ↦ (A.grdT b T).2) S

/-- The map `B` of the gap before `P ++ S`, where the origin is the gap before `S`, with the answer
`D` to refutation of a token that begins there. At the origin `B` is `F` and the answer is
`A(q₀, false)`. -/
noncomputable def refT (P S : List α) : (σ → Bool → Bool) × Bool :=
  A.tower (A.occT S).1 (A.amap (A.run A.init S) S A.init false) P

/-- The answer of the recursion to whether `W` occurs: `O₀`, or `F₀(q, false)` for a state `q` that
a non-empty word leads to from `q₀`. -/
def OccVerdict (W : List α) : Prop :=
  (A.occT W).2 = true ∨ ∃ q u, A.Entry q u ∧ (A.occT W).1 q false = true

/-- The answer of the recursion to whether `(W, o)` is refuted: `R₀`, or `B₀(q, false)` for a state
`q` that a non-empty word leads to from `q₀`. -/
def RefVerdict (W : List α) (o : ℕ) : Prop :=
  (A.refT (W.take o) (W.drop o)).2 = true ∨
    ∃ q u, A.Entry q u ∧ (A.refT (W.take o) (W.drop o)).1 q false = true

variable {A}

/-! ### The last accepting gap -/

/-- The run from `q` accepts at gap `0` exactly when `q` is accepting. -/
theorem accAt_zero {q : σ} {T : List α} : A.AccAt q T 0 ↔ A.Accepting q := by
  simp [AccAt]

/-- The run from `q` over `a :: T` accepts at gap `m + 1` exactly when `q` steps on `a` to a state
`r` whose run over `T` accepts at gap `m`. -/
theorem accAt_cons_succ {q : σ} {a : α} {T : List α} {m : ℕ} :
    A.AccAt q (a :: T) (m + 1) ↔ ∃ r, A.step q a = some r ∧ A.AccAt r T m := by
  simp only [AccAt, List.take_succ_cons, run_cons_eq_some]
  constructor
  · rintro ⟨qa, ⟨r, h1, h2⟩, h3⟩
    exact ⟨r, h1, qa, h2, h3⟩
  · rintro ⟨r, h1, qa, h2, h3⟩
    exact ⟨qa, ⟨r, h1, h2⟩, h3⟩

/-- A state is accepting exactly when its accept value is `some`. -/
theorem accepting_iff_isSome {q : σ} : A.Accepting q ↔ (A.accept q).isSome = true := by
  rw [Accepting, Option.isSome_iff_exists]

/-- When `q` has no transition on `a`, the run from `q` over `a :: T` has no last accepting gap. -/
theorem lastAcc_cons_none {q : σ} {a : α} {T : List α} (h : A.step q a = none) :
    A.lastAcc q (a :: T) = none := by
  simp only [lastAcc, h]

/-- When `q` steps on `a` to `r`, the last accepting gap over `a :: T` is one more than that of `r`
over `T`, or `1` when `r` has none and is accepting, and none otherwise. -/
theorem lastAcc_cons_some {q r : σ} {a : α} {T : List α} (h : A.step q a = some r) :
    A.lastAcc q (a :: T) =
      (A.lastAcc r T).elim (if (A.accept r).isSome then some 1 else none) fun m ↦ some (m + 1) := by
  simp only [lastAcc, h]
  cases A.lastAcc r T <;> rfl

/-- A last accepting gap `m` of the run from `q` over `T` lies in `1, ..., |T|`, the run accepts
there and at no later gap; when there is none, the run accepts at no gap in `1, ..., |T|`. -/
theorem lastAcc_spec (T : List α) (q : σ) :
    (∀ m, A.lastAcc q T = some m →
      0 < m ∧ m ≤ T.length ∧ A.AccAt q T m ∧ ∀ m', m < m' → m' ≤ T.length → ¬ A.AccAt q T m') ∧
    (A.lastAcc q T = none → ∀ m', 0 < m' → m' ≤ T.length → ¬ A.AccAt q T m') := by
  induction T generalizing q with
  | nil =>
    refine ⟨fun m h ↦ (nomatch h), fun _ m' h0 h1 ↦ ?_⟩
    simp at h1
    omega
  | cons a T ih =>
    cases hs : A.step q a with
    | none =>
      rw [lastAcc_cons_none hs]
      refine ⟨fun m h ↦ (nomatch h), fun _ m' h0 _ ↦ ?_⟩
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 h0)
      rw [accAt_cons_succ]
      rintro ⟨r, hr, -⟩
      rw [hs] at hr
      cases hr
    | some r =>
      rw [lastAcc_cons_some hs]
      have hstep : ∀ m, A.AccAt q (a :: T) (m + 1) ↔ A.AccAt r T m := fun m ↦ by
        rw [accAt_cons_succ]
        constructor
        · rintro ⟨r', hr', h⟩
          rw [hs] at hr'
          cases hr'
          exact h
        · exact fun h ↦ ⟨r, hs, h⟩
      obtain ⟨ih1, ih2⟩ := ih r
      cases hl : A.lastAcc r T with
      | some m₀ =>
        obtain ⟨h0, hle, hacc, hmax⟩ := ih1 m₀ hl
        refine ⟨fun m h ↦ ?_, fun h ↦ by cases h⟩
        cases h
        refine ⟨Nat.succ_pos _, by simpa using hle, (hstep m₀).2 hacc, fun m' h1 h2 ↦ ?_⟩
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m' ≠ 0 by omega)
        rw [hstep]
        exact hmax m (by omega) (by simpa using h2)
      | none =>
        have hno := ih2 hl
        by_cases hacc : (A.accept r).isSome = true
        · simp only [Option.elim_none, hacc, ite_true]
          refine ⟨fun m h ↦ ?_, fun h ↦ by cases h⟩
          cases h
          refine ⟨Nat.one_pos, by simp,
            (hstep 0).2 (accAt_zero.2 (accepting_iff_isSome.2 hacc)), fun m' h1 h2 ↦ ?_⟩
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m' ≠ 0 by omega)
          rw [hstep]
          exact hno m (by omega) (by simpa using h2)
        · simp only [Option.elim_none, hacc]
          refine ⟨fun m h ↦ (nomatch h), fun _ m' h0 h2 ↦ ?_⟩
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 h0)
          rw [hstep]
          rcases Nat.eq_zero_or_pos m with rfl | hm
          · rw [accAt_zero, accepting_iff_isSome]
            exact hacc
          · exact hno m hm (by simpa using h2)

/-- A last accepting gap `m` of the run from `q` over `T` lies in `1, ..., |T|`, the run accepts
there and at no later gap up to `|T|`. -/
theorem lastAcc_some {q : σ} {T : List α} {m : ℕ} (h : A.lastAcc q T = some m) :
    0 < m ∧ m ≤ T.length ∧ A.AccAt q T m ∧ ∀ m', m < m' → m' ≤ T.length → ¬ A.AccAt q T m' :=
  (lastAcc_spec T q).1 m h

/-- The last accepting gap is the gap after the start at which the run accepts and after which it
does not. -/
theorem lastAcc_eq_some {q : σ} {T : List α} {m : ℕ} (h0 : 0 < m) (hle : m ≤ T.length)
    (hacc : A.AccAt q T m) (hmax : ∀ m', m < m' → m' ≤ T.length → ¬ A.AccAt q T m') :
    A.lastAcc q T = some m := by
  cases hl : A.lastAcc q T with
  | none => exact absurd hacc ((lastAcc_spec T q).2 hl m h0 hle)
  | some m₀ =>
    obtain ⟨-, hle', hacc', hmax'⟩ := lastAcc_some hl
    rcases Nat.lt_trichotomy m m₀ with h | rfl | h
    · exact absurd hacc' (hmax m₀ h hle')
    · rfl
    · exact absurd hacc (hmax' m h hle)

/-! ### The maps in closed form -/

/-- The map of a gap in closed form. With `p = δ(q, S)` and `e` the last gap after the start at
which the run from `q` over `S` accepts, the value at `(q, x)` is the base map at `p`, or the
identity when `p = ⊥`, applied to the answer at `e` when `e` exists and to `x` when it does not. -/
theorem maps_apply (base : σ → Bool → Bool) (y : List α → Bool) (S : List α) (q : σ) (x : Bool) :
    A.maps base y S q x =
      (A.run q S).elim ((A.lastAcc q S).elim x fun m ↦ y (S.drop m))
        fun p ↦ base p ((A.lastAcc q S).elim x fun m ↦ y (S.drop m)) := by
  induction S generalizing q x with
  | nil => rfl
  | cons a S ih =>
    cases hs : A.step q a with
    | none =>
      have hr : A.run q (a :: S) = none := by rw [run_cons, hs]; rfl
      rw [hr, lastAcc_cons_none hs]
      simp only [maps, stepMap, hs]
      rfl
    | some r =>
      have hr : A.run q (a :: S) = A.run r S := by rw [run_cons, hs]; rfl
      rw [hr, lastAcc_cons_some hs]
      simp only [maps, stepMap, hs]
      rw [ih]
      cases hl : A.lastAcc r S with
      | some m => rfl
      | none =>
        by_cases hacc : (A.accept r).isSome = true
        · simp [hacc]
        · simp [hacc]

/-- The map that `tower` computes is the map `maps` with the answers of the tower at the
suffixes. -/
theorem tower_fst (base : σ → Bool → Bool) (y₀ : Bool) (S : List α) :
    (A.tower base y₀ S).1 = A.maps base (fun T ↦ (A.tower base y₀ T).2) S := by
  induction S with
  | nil => rfl
  | cons a S ih =>
    simp only [tower, maps]
    rw [ih]

/-- The answer of a token that begins at a gap before the end is the value of the map there at `q₀`
with the fallback false. -/
theorem tower_snd_of_ne_nil (base : σ → Bool → Bool) (y₀ : Bool) {S : List α} (hS : S ≠ []) :
    (A.tower base y₀ S).2 = (A.tower base y₀ S).1 A.init false := by
  cases S with
  | nil => exact absurd rfl hS
  | cons a S => rfl

/-- The map of `tower` in closed form: at `(q, x)` it is the base map at `δ(q, S)`, or the identity
when that is `⊥`, applied to the tower's answer at the last accepting gap when there is one and to
`x` when there is not. -/
theorem tower_apply (base : σ → Bool → Bool) (y₀ : Bool) (S : List α) (q : σ) (x : Bool) :
    (A.tower base y₀ S).1 q x =
      (A.run q S).elim ((A.lastAcc q S).elim x fun m ↦ (A.tower base y₀ (S.drop m)).2)
        fun p ↦ base p ((A.lastAcc q S).elim x fun m ↦ (A.tower base y₀ (S.drop m)).2) := by
  rw [tower_fst, maps_apply]

open Classical in
/-- The maps `F` and `G` in closed form: selection, or the answer at the last accepting gap, or the
fallback. -/
theorem tower_baseOf_apply (P : List α → Prop) (S : List α) (q : σ) (x : Bool) :
    (A.tower (A.baseOf P) false S).1 q x =
      (((A.run q S).elim false fun p ↦ decide (A.CompletesWith P p)) ||
        (A.lastAcc q S).elim x fun m ↦ (A.tower (A.baseOf P) false (S.drop m)).2) := by
  rw [tower_apply]
  cases A.run q S with
  | none => simp only [Option.elim_none, Bool.false_or]
  | some p => simp only [Option.elim_some, baseOf]

/-- The map `A` in closed form: the answer to guarded refutation at the last accepting gap, or the
fallback. -/
theorem amap_apply (b : Option σ) (S : List α) (q : σ) (x : Bool) :
    A.amap b S q x = (A.lastAcc q S).elim x fun m ↦ (A.grdT b (S.drop m)).2 := by
  rw [amap, maps_apply]
  cases A.run q S <;> rfl

/-- The maps of a gap depend only on the bytes after it: equal maps and answers at two suffixes stay
equal when the same bytes are put before both. -/
theorem tower_append_congr (base : σ → Bool → Bool) (y₀ : Bool) {T₁ T₂ : List α}
    (h : A.tower base y₀ T₁ = A.tower base y₀ T₂) (X : List α) :
    A.tower base y₀ (X ++ T₁) = A.tower base y₀ (X ++ T₂) := by
  induction X with
  | nil => exact h
  | cons a X ih =>
    simp only [List.cons_append, tower]
    rw [ih]

/-- Equal maps at two suffixes stay equal when the same bytes are put before both, provided the
answers agree at the two suffixes after any common prefix. -/
theorem maps_append_congr (base : σ → Bool → Bool) (y : List α → Bool) {T₁ T₂ : List α}
    (h : A.maps base y T₁ = A.maps base y T₂) (hy : ∀ X, y (X ++ T₁) = y (X ++ T₂)) (X : List α) :
    A.maps base y (X ++ T₁) = A.maps base y (X ++ T₂) := by
  induction X with
  | nil => exact h
  | cons a X ih =>
    simp only [List.cons_append, maps]
    rw [ih, hy]

/-! ### The first token of an input -/

/-- An accepted prefix that ends inside `T`, read as an accepting gap of the run from the state `u`
leads to. -/
theorem exists_match_iff_accAt {u T v : List α} {q : σ} {m : ℕ} (hq : A.run A.init u = some q)
    (hm : 0 < m) (hle : m ≤ T.length) :
    (∃ t, A.Match (u ++ (T ++ v)) (u.length + m) t) ↔ A.AccAt q T m := by
  simp only [match_append_add hm, hq, Option.bind_some,
    List.take_append_of_le_length hle, AccAt, Accepting,
    List.length_append]
  constructor
  · rintro ⟨t, -, qa, h1, h2⟩
    exact ⟨qa, h1, t, h2⟩
  · rintro ⟨qa, h1, t, h2⟩
    exact ⟨t, by omega, qa, h1, h2⟩

/-- A completely tokenizable non-empty input begins with a token. -/
theorem Complete.exists_longestMatch {x : List α} (hx : A.Complete x) (hne : x ≠ []) :
    ∃ n t, A.LongestMatch x n t := by
  rcases A.tok_cases x with ⟨hnil, -⟩ | ⟨n, t, hl, -⟩
  · rw [Complete, con_of_tok_nil hnil] at hx
    exact absurd (List.length_eq_zero_iff.1 hx.symm) hne
  · exact ⟨n, t, hl⟩

/-- The rest of a completely tokenizable input after its first token is completely tokenizable. -/
theorem Complete.drop_longestMatch {x : List α} {n : ℕ} {t : τ} (hx : A.Complete x)
    (hl : A.LongestMatch x n t) :
    A.Complete (x.drop n) := by
  have h1 := con_of_longestMatch hl
  have h2 := hl.1.le_length
  rw [Complete] at hx ⊢
  rw [List.length_drop]
  omega

/-- Putting a first token before a completely tokenizable input gives one. -/
theorem complete_of_longestMatch {x : List α} {n : ℕ} {t : τ} (hl : A.LongestMatch x n t)
    (hx : A.Complete (x.drop n)) : A.Complete x := by
  have h1 := con_of_longestMatch hl
  have h2 := hl.1.le_length
  rw [Complete] at hx ⊢
  rw [List.length_drop] at hx
  omega

/-- The first token of `u T v`, when it ends after `u`: the run of `u` is defined, and either the
token ends inside `T`, at the last accepting gap of the run over `T`, and the rest is completely
tokenizable, or it contains the last byte of `T` and ends with a completion from the state after
`T`. -/
theorem first_token_cases {u T v : List α} {m : ℕ} {t : τ} (hx : A.Complete (u ++ (T ++ v)))
    (hl : A.LongestMatch (u ++ (T ++ v)) (u.length + m) t) (hm : 0 < m) :
    ∃ q, A.run A.init u = some q ∧
      (m < T.length → A.lastAcc q T = some m ∧ A.Complete (T.drop m ++ v)) ∧
      (T.length ≤ m →
        ∃ p, A.run q T = some p ∧ A.AcceptsFrom (some p) (v.take (m - T.length))) := by
  obtain ⟨hmle, qa, hrun, hacc⟩ := (match_append_add hm).1 hl.1
  cases hq : A.run A.init u with
  | none => rw [hq] at hrun; cases hrun
  | some q =>
    rw [hq, Option.bind_some] at hrun
    refine ⟨q, rfl, fun hlt ↦ ⟨?_, ?_⟩, fun hge ↦ ?_⟩
    · refine lastAcc_eq_some hm (Nat.le_of_lt hlt)
        ((exists_match_iff_accAt hq hm (Nat.le_of_lt hlt)).1 ⟨t, hl.1⟩)
        fun m' h1 h2 h3 ↦ ?_
      obtain ⟨t', ht'⟩ := (exists_match_iff_accAt (v := v) hq (by omega) h2).2 h3
      have := hl.2 _ _ ht'
      omega
    · have := hx.drop_longestMatch hl
      rwa [List.drop_length_add_append, List.drop_append_of_le_length (Nat.le_of_lt hlt)] at this
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hge
      rw [List.take_length_add_append] at hrun
      obtain ⟨p, hp, hpv⟩ := A.run_append_eq_some.1 hrun
      exact ⟨p, hp, qa, by rwa [Nat.add_sub_cancel_left], _, hacc⟩

/-- A token that ends at the last accepting gap `m` of its run over `T` is committed in `u T v` when
the rest is completely tokenizable, unless a non-empty prefix of `v` completes the run over `T`. -/
theorem extend_or_commit {u T v : List α} {q : σ} {m : ℕ} (hq : A.run A.init u = some q)
    (hl : A.lastAcc q T = some m) (hx : A.Complete (T.drop m ++ v)) :
    (∃ v', v' ≠ [] ∧ v' <+: v ∧ ∃ p, A.run q T = some p ∧ A.AcceptsFrom (some p) v') ∨
      ∃ t, A.LongestMatch (u ++ (T ++ v)) (u.length + m) t ∧ A.Complete (u ++ (T ++ v)) := by
  obtain ⟨hm, hle, hacc, hmax⟩ := lastAcc_some hl
  by_cases hext : ∃ v', v' ≠ [] ∧ v' <+: v ∧ ∃ p, A.run q T = some p ∧ A.AcceptsFrom (some p) v'
  · exact Or.inl hext
  · right
    obtain ⟨t, ht⟩ := (exists_match_iff_accAt (v := v) hq hm hle).2 hacc
    have hlm : A.LongestMatch (u ++ (T ++ v)) (u.length + m) t := by
      refine ⟨ht, fun m₂ t₂ h₂ ↦ ?_⟩
      by_contra hgt
      obtain ⟨m', rfl⟩ : ∃ m', m₂ = u.length + m' := ⟨m₂ - u.length, by omega⟩
      have hm' : 0 < m' := by omega
      rcases Nat.lt_or_ge T.length m' with h | h
      swap
      · exact hmax m' (by omega) h ((exists_match_iff_accAt hq hm' h).1 ⟨t₂, h₂⟩)
      · obtain ⟨hmle, qa, hrun, hqa⟩ := (match_append_add hm').1 h₂
        rw [hq, Option.bind_some] at hrun
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt h)
        rw [List.take_length_add_append] at hrun
        obtain ⟨p, hp, hpv⟩ := A.run_append_eq_some.1 hrun
        refine hext ⟨v.take d, ?_, List.take_prefix _ _, p, hp, qa, hpv, _, hqa⟩
        rw [List.length_append] at hmle
        intro h0
        have := congrArg List.length h0
        rw [List.length_take, List.length_nil] at this
        omega
    refine ⟨t, hlm, complete_of_longestMatch hlm ?_⟩
    rwa [List.drop_length_add_append, List.drop_append_of_le_length hle]

/-- A token that begins before `T` and contains its last byte, with its completion, is a word of the
token language. -/
theorem word_of_completion {u T v : List α} {q p : σ} (hq : A.run A.init u = some q)
    (hp : A.run q T = some p) (hv : A.AcceptsFrom (some p) v) (hne : T ≠ []) :
    A.Word (u ++ (T ++ v)) := by
  obtain ⟨qa, hqa, hacc⟩ := hv
  refine ⟨by simp [hne], qa,
    A.run_append_eq_some.2 ⟨q, hq, A.run_append_eq_some.2 ⟨p, hp, hqa⟩⟩, hacc⟩

/-- The first token contains every offset before its end. -/
theorem covers_zero_of_match {x : List α} {n p : ℕ} {t : τ} (h : A.Match x n t) (hp : p < n) :
    A.Covers x 0 p :=
  Covers.of_match (boundary_zero x) h (Nat.zero_le _) (by omega)

/-- The token that contains an offset after the first token is a token of the rest of the input. -/
theorem covers_drop_iff {x : List α} {n s p : ℕ} {t : τ} (hl : A.LongestMatch x n t) (hp : n ≤ p) :
    A.Covers x s p ↔ n ≤ s ∧ A.Covers (x.drop n) (s - n) (p - n) := by
  constructor
  · rintro ⟨k, hk, hsp, hlt⟩
    cases k with
    | zero =>
      rw [offs_succ hl, offs_zero] at hlt
      omega
    | succ j =>
      rw [offs_succ hl] at hk hlt
      exact ⟨by omega, j, by omega, by omega, by omega⟩
  · rintro ⟨hns, j, hj, hsp, hlt⟩
    exact ⟨j + 1, by rw [offs_succ hl]; omega, by omega, by rw [offs_succ hl]; omega⟩

/-- The first token ends at a boundary. -/
theorem LongestMatch.boundary {x : List α} {n : ℕ} {t : τ} (hl : A.LongestMatch x n t) :
    A.Boundary x n :=
  ⟨1, by rw [offs_succ hl, offs_zero, Nat.add_zero]⟩

/-- A token that begins before `T` and contains its last byte, with its completion, is the only
token of its input. -/
theorem word_first {u T v : List α} {q p : σ} (hq : A.run A.init u = some q)
    (hp : A.run q T = some p) (hv : A.AcceptsFrom (some p) v) (hne : T ≠ []) :
    A.Complete (u ++ (T ++ v)) ∧
      ∃ m t, A.LongestMatch (u ++ (T ++ v)) (u.length + m) t ∧ 0 < m := by
  have hw := word_of_completion hq hp hv hne
  obtain ⟨t, hl⟩ := hw.longestMatch
  have hpos := List.length_pos_iff.2 hne
  refine ⟨hw.complete, T.length + v.length, t, ?_, by omega⟩
  rwa [List.length_append, List.length_append] at hl

/-- A prefix of a completion silent for `b` is silent for `b`. -/
theorem Silent.of_prefix {b : Option σ} {v v' : List α} (h : A.Silent b v) (hpre : v' <+: v) :
    A.Silent b v' :=
  fun w hw hw' ↦ h w hw (hw'.trans hpre)

/-! ### The answers to occurrence and to guarded refutation -/

open Classical in
/-- The map of a gap at a token and the inputs it stands for. Let `u` lead from `q₀` to `q` and let
`T` be the non-empty rest of the window. The map built on completions that satisfy a prefix-closed
condition `P` has the value true at `(q, false)` exactly when `u T v` is completely tokenizable for
some `v` that satisfies `P`, with a first token that ends after `u`. -/
theorem tower_baseOf_iff {P : List α → Prop} (hP : ∀ v v', P v → v' <+: v → P v') (T : List α)
    (hT : T ≠ []) (u : List α) (q : σ) (hq : A.run A.init u = some q) :
    (A.tower (A.baseOf P) false T).1 q false = true ↔
      ∃ v, P v ∧ A.Complete (u ++ (T ++ v)) ∧
        ∃ m t, A.LongestMatch (u ++ (T ++ v)) (u.length + m) t ∧ 0 < m := by
  induction hn : T.length using Nat.strongRecOn generalizing T u q with
  | ind n ih =>
    have hsnd : ∀ T' : List α, T'.length < n → T' ≠ [] →
        ((A.tower (A.baseOf P) false T').2 = true ↔ ∃ v, P v ∧ A.Complete (T' ++ v)) := by
      intro T' hlen hne
      rw [tower_snd_of_ne_nil _ _ hne, ih T'.length (hn ▸ hlen) T' hne [] A.init rfl rfl]
      constructor
      · rintro ⟨v, hv, hc, -⟩
        exact ⟨v, hv, hc⟩
      · rintro ⟨v, hv, hc⟩
        obtain ⟨m, t, hl⟩ := hc.exists_longestMatch (by simp [hne])
        exact ⟨v, hv, hc, m, t, by simpa using hl, hl.1.pos⟩
    rw [tower_baseOf_apply]
    constructor
    · intro h
      rw [Bool.or_eq_true] at h
      rcases h with h | h
      · cases hp : A.run q T with
        | none =>
          rw [hp] at h
          cases h
        | some p =>
          rw [hp, Option.elim_some, decide_eq_true_eq] at h
          obtain ⟨v, hv, hPv⟩ := h
          exact ⟨v, hPv, word_first hq hp hv hT⟩
      · cases hl : A.lastAcc q T with
        | none =>
          rw [hl] at h
          cases h
        | some m =>
          rw [hl, Option.elim_some] at h
          obtain ⟨hm, hle, -, -⟩ := lastAcc_some hl
          have hne : T.drop m ≠ [] := by
            intro h0
            rw [h0] at h
            cases h
          obtain ⟨v, hPv, hc⟩ := (hsnd _ (by rw [List.length_drop]; omega) hne).1 h
          rcases extend_or_commit (u := u) hq hl hc with
            ⟨v', -, hpre, p, hp, hacc⟩ | ⟨t, hlm, hcomp⟩
          · exact ⟨v', hP v v' hPv hpre, word_first hq hp hacc hT⟩
          · exact ⟨v, hPv, hcomp, m, t, hlm, hm⟩
    · rintro ⟨v, hPv, hc, m, t, hl, hm⟩
      obtain ⟨q', hq', h1, h2⟩ := first_token_cases hc hl hm
      rw [hq] at hq'
      cases hq'
      rcases Nat.lt_or_ge m T.length with hlt | hge
      · obtain ⟨hla, hcd⟩ := h1 hlt
        have hne : T.drop m ≠ [] := by
          intro h0
          have := congrArg List.length h0
          rw [List.length_drop, List.length_nil] at this
          omega
        have := (hsnd _ (by rw [List.length_drop]; omega) hne).2 ⟨v, hPv, hcd⟩
        rw [hla, Option.elim_some, this, Bool.or_true]
      · obtain ⟨p, hp, hacc⟩ := h2 hge
        rw [hp, Option.elim_some, Bool.or_eq_true, decide_eq_true_eq]
        exact Or.inl ⟨_, hacc, hP v _ hPv (List.take_prefix _ _)⟩

open Classical in
/-- The answer of a token that begins at a gap before the end, for completions that satisfy a
prefix-closed condition `P`: the rest of the window has a completion that satisfies `P` to a
completely tokenizable input. -/
theorem tower_baseOf_snd_iff {P : List α → Prop} (hP : ∀ v v', P v → v' <+: v → P v') {T : List α}
    (hT : T ≠ []) :
    (A.tower (A.baseOf P) false T).2 = true ↔ ∃ v, P v ∧ A.Complete (T ++ v) := by
  rw [tower_snd_of_ne_nil _ _ hT, tower_baseOf_iff hP T hT [] A.init rfl]
  constructor
  · rintro ⟨v, hv, hc, -⟩
    exact ⟨v, hv, hc⟩
  · rintro ⟨v, hv, hc⟩
    obtain ⟨m, t, hl⟩ := hc.exists_longestMatch (by simp [hT])
    exact ⟨v, hv, hc, m, t, by simpa using hl, hl.1.pos⟩

/-- The answer `O` to occurrence of a token that begins before the non-empty rest `T` of the window:
some input that begins with `T` is completely tokenizable. -/
theorem occT_snd_iff {T : List α} (hT : T ≠ []) :
    (A.occT T).2 = true ↔ ∃ v, A.Complete (T ++ v) := by
  rw [occT, tower_baseOf_snd_iff (fun _ _ _ _ ↦ trivial) hT]
  simp only [true_and]

/-- The answer `F(q, false)` to occurrence of a token that began with `u` before the window `T` and
is in `q` at its first gap. -/
theorem occT_fst_iff {T u : List α} {q : σ} (hT : T ≠ []) (hq : A.run A.init u = some q) :
    (A.occT T).1 q false = true ↔
      ∃ v, A.Complete (u ++ (T ++ v)) ∧
        ∃ m t, A.LongestMatch (u ++ (T ++ v)) (u.length + m) t ∧ 0 < m := by
  rw [occT, tower_baseOf_iff (fun _ _ _ _ ↦ trivial) T hT u q hq]
  simp only [true_and]

/-- The answer `R` to guarded refutation of a token that begins before the non-empty rest `T` of the
window: some input that begins with `T` is completely tokenizable and continues after `T` with a
word that meets the condition on `b`. -/
theorem grdT_snd_iff (b : Option σ) {T : List α} (hT : T ≠ []) :
    (A.grdT b T).2 = true ↔ ∃ v, A.Silent b v ∧ A.Complete (T ++ v) :=
  tower_baseOf_snd_iff (fun _ _ h hpre ↦ h.of_prefix hpre) hT

/-- The answer `A(q₀, false)` to refutation of a token that begins at the origin, where `S` is the
window from the origin on: some completely tokenizable input begins with `S` and its first token
does not contain the last byte of `S`. -/
theorem amap_origin_iff {S : List α} (hS : S ≠ []) :
    A.amap (A.run A.init S) S A.init false = true ↔
      ∃ v, A.Complete (S ++ v) ∧ ¬ A.Covers (S ++ v) 0 (S.length - 1) := by
  have hpos := List.length_pos_iff.2 hS
  rw [amap_apply]
  constructor
  · intro h
    cases hl : A.lastAcc A.init S with
    | none =>
      rw [hl] at h
      cases h
    | some m =>
      rw [hl, Option.elim_some] at h
      obtain ⟨hm, hle, -, -⟩ := lastAcc_some hl
      have hne : S.drop m ≠ [] := by
        intro h0
        rw [h0] at h
        cases h
      have hlt : m < S.length := by
        by_contra hge
        exact hne (List.drop_eq_nil_of_le (by omega))
      obtain ⟨v, hQ, hc⟩ := (grdT_snd_iff _ hne).1 h
      rcases extend_or_commit (u := []) rfl hl hc with
        ⟨v', hv', hpre, p, hp, hacc⟩ | ⟨t, hlm, hcomp⟩
      · rw [← hp] at hacc
        exact absurd hacc (hQ v' hv' hpre)
      · rw [List.nil_append, List.length_nil, Nat.zero_add] at hlm
        refine ⟨v, hcomp, fun hcov ↦ ?_⟩
        have := ((covers_drop_iff hlm (by omega)).1 hcov).1
        omega
  · rintro ⟨v, hc, hncov⟩
    obtain ⟨n, t, hl⟩ := hc.exists_longestMatch (by simp [hS])
    have hlt : n < S.length := by
      by_contra hge
      exact hncov (covers_zero_of_match hl.1 (by omega))
    obtain ⟨q', hq', h1, -⟩ := first_token_cases (u := []) hc (by simpa using hl) hl.1.pos
    cases hq'
    obtain ⟨hla, hcd⟩ := h1 hlt
    have hne : S.drop n ≠ [] := by
      intro h0
      have := congrArg List.length h0
      rw [List.length_drop, List.length_nil] at this
      omega
    have hQ : A.Silent (A.run A.init S) v := by
      rintro v' hv' ⟨w, rfl⟩ ⟨qa, hqa, t', ht'⟩
      have hv'pos := List.length_pos_iff.2 hv'
      have hm : A.Match (S ++ (v' ++ w)) (S.length + v'.length) t' := by
        refine ⟨by omega, by simp, qa, ?_, ht'⟩
        rw [← List.append_assoc, ← List.length_append, List.take_left, run_append]
        exact hqa
      have := hl.2 _ _ hm
      omega
    rw [hla, Option.elim_some]
    exact (grdT_snd_iff _ hne).2 ⟨v, hQ, hcd⟩

/-! ### The answer to refutation -/

open Classical in
/-- The map `B` in closed form, for a gap at or before the origin: selection, or the answer `D` at
the last accepting gap, which is the answer to refutation up to the origin and the answer to
occurrence after it, or the fallback. -/
theorem refT_apply (P S : List α) (q : σ) (x : Bool) :
    (A.refT P S).1 q x =
      (((A.run q (P ++ S)).elim false fun p ↦ decide (A.Completes p)) ||
        (A.lastAcc q (P ++ S)).elim x fun m ↦
          if m ≤ P.length then (A.refT (P.drop m) S).2 else (A.occT ((P ++ S).drop m)).2) := by
  induction P generalizing q x with
  | nil =>
    have h : (A.refT [] S).1 = (A.occT S).1 := rfl
    rw [h, occT, tower_baseOf_apply]
    simp only [List.nil_append, List.length_nil, Completes]
    cases hl : A.lastAcc q S with
    | none => rfl
    | some m =>
      have := (lastAcc_some hl).1
      simp only [Option.elim_some, show ¬ m ≤ 0 by omega, ite_false]
      rfl
  | cons a P ih =>
    have h : (A.refT (a :: P) S).1 = A.stepMap a (A.refT P S).1 (A.refT P S).2 := rfl
    rw [h]
    cases hs : A.step q a with
    | none =>
      have hr : A.run q (a :: P ++ S) = none := by rw [List.cons_append, run_cons, hs]; rfl
      rw [hr, List.cons_append, lastAcc_cons_none hs]
      simp only [stepMap, hs]
      rfl
    | some r =>
      have hr : A.run q (a :: P ++ S) = A.run r (P ++ S) := by
        rw [List.cons_append, run_cons, hs]; rfl
      rw [hr, List.cons_append, lastAcc_cons_some hs]
      simp only [stepMap, hs]
      rw [ih]
      cases hl : A.lastAcc r (P ++ S) with
      | some m =>
        simp only [Option.elim_some, List.length_cons,
          Nat.add_le_add_iff_right, List.drop_succ_cons]
      | none =>
        by_cases hacc : (A.accept r).isSome = true
        · simp [hacc]
        · simp [hacc]

/-- A token that begins before the origin and contains the last byte of the window, with its
completion, refutes the pair. -/
theorem word_refutes {u P S v : List α} {q p : σ} (hq : A.run A.init u = some q)
    (hp : A.run q (P ++ S) = some p) (hv : A.AcceptsFrom (some p) v) (hS : S ≠ [])
    (hne : u ≠ [] ∨ P ≠ []) :
    A.Complete (u ++ (P ++ S ++ v)) ∧
      (∃ m t, A.LongestMatch (u ++ (P ++ S ++ v)) (u.length + m) t ∧ 0 < m) ∧
      ¬ A.Covers (u ++ (P ++ S ++ v)) (u.length + P.length)
        (u.length + P.length + S.length - 1) := by
  have hT : P ++ S ≠ [] := by simp [hS]
  have hpos := List.length_pos_iff.2 hS
  have hw := word_of_completion hq hp hv hT
  obtain ⟨t, hl⟩ := hw.longestMatch
  have hlen : (u ++ (P ++ S ++ v)).length = u.length + (P.length + S.length + v.length) := by
    simp only [List.length_append]
  rw [hlen] at hl
  refine ⟨hw.complete, ⟨_, t, hl, by omega⟩, fun hcov ↦ ?_⟩
  have h0 := hcov.unique (covers_zero_of_match hl.1 (by omega))
  have h1 : u.length = 0 ∧ P.length = 0 := by omega
  rcases hne with h | h
  · exact h (List.length_eq_zero_iff.1 h1.1)
  · exact h (List.length_eq_zero_iff.1 h1.2)

open Classical in
/-- The answers to refutation and the inputs they stand for. Let `S` be the window from the origin
on and `P` the bytes between a gap and the origin. The answer `D` of a token that begins at the gap
is true exactly when some completely tokenizable input begins with `P S` and the token that contains
the last byte of `S` does not begin at the origin. The value `B(q, false)`, for a token that began
before the origin with `u` and is in `q` at the gap, is true exactly when `u P S v` is such an input
for some `v`, with a first token that ends after `u`. -/
theorem refT_sem {S : List α} (hS : S ≠ []) (P : List α) :
    ((A.refT P S).2 = true ↔
      ∃ v, A.Complete (P ++ S ++ v) ∧ ¬ A.Covers (P ++ S ++ v) P.length (P.length + S.length - 1)) ∧
    ∀ (u : List α) (q : σ), A.run A.init u = some q → (u ≠ [] ∨ P ≠ []) →
      ((A.refT P S).1 q false = true ↔
        ∃ v, A.Complete (u ++ (P ++ S ++ v)) ∧
          (∃ m t, A.LongestMatch (u ++ (P ++ S ++ v)) (u.length + m) t ∧ 0 < m) ∧
          ¬ A.Covers (u ++ (P ++ S ++ v)) (u.length + P.length)
            (u.length + P.length + S.length - 1)) := by
  induction hn : P.length using Nat.strongRecOn generalizing P with
  | ind n ih =>
    subst hn
    have hpos := List.length_pos_iff.2 hS
    have hTlen : (P ++ S).length = P.length + S.length := List.length_append
    have hD : ∀ m, 0 < m → m < (P ++ S).length →
        ((if m ≤ P.length then (A.refT (P.drop m) S).2 else (A.occT ((P ++ S).drop m)).2) = true ↔
          ∃ v, A.Complete ((P ++ S).drop m ++ v) ∧
            (m ≤ P.length →
              ¬ A.Covers ((P ++ S).drop m ++ v) (P.length - m) (P.length + S.length - 1 - m))) := by
      intro m hm hlt
      by_cases hmP : m ≤ P.length
      · simp only [hmP, ↓reduceIte]
        rw [(ih (P.drop m).length (by rw [List.length_drop]; omega) (P.drop m) rfl).1,
          List.drop_append_of_le_length hmP, List.length_drop,
          show P.length - m + S.length - 1 = P.length + S.length - 1 - m by omega]
        simp only [forall_true_left]
      · have hne : (P ++ S).drop m ≠ [] := by
          intro h0
          have := congrArg List.length h0
          rw [List.length_drop, List.length_nil] at this
          omega
        simp only [hmP, ↓reduceIte, false_imp_iff, and_true]
        exact occT_snd_iff hne
    have hmain : ∀ (u : List α) (q : σ), A.run A.init u = some q → (u ≠ [] ∨ P ≠ []) →
        ((A.refT P S).1 q false = true ↔
          ∃ v, A.Complete (u ++ (P ++ S ++ v)) ∧
            (∃ m t, A.LongestMatch (u ++ (P ++ S ++ v)) (u.length + m) t ∧ 0 < m) ∧
            ¬ A.Covers (u ++ (P ++ S ++ v)) (u.length + P.length)
              (u.length + P.length + S.length - 1)) := by
      intro u q hq hne
      have hupos : 0 < u.length + P.length := by
        rcases hne with h | h
        · have := List.length_pos_iff.2 h
          omega
        · have := List.length_pos_iff.2 h
          omega
      rw [refT_apply]
      constructor
      · intro h
        rw [Bool.or_eq_true] at h
        rcases h with h | h
        · cases hp : A.run q (P ++ S) with
          | none =>
            rw [hp] at h
            cases h
          | some p =>
            rw [hp, Option.elim_some, decide_eq_true_eq] at h
            obtain ⟨v, hv, -⟩ := h
            exact ⟨v, word_refutes hq hp hv hS hne⟩
        · cases hl : A.lastAcc q (P ++ S) with
          | none =>
            rw [hl] at h
            cases h
          | some m =>
            rw [hl, Option.elim_some] at h
            obtain ⟨hm, hle, -, -⟩ := lastAcc_some hl
            have hlt : m < (P ++ S).length := by
              by_contra hge
              have hmP : ¬ m ≤ P.length := by omega
              simp only [hmP, ↓reduceIte] at h
              rw [List.drop_eq_nil_of_le (by omega)] at h
              cases h
            obtain ⟨v, hc, hcov⟩ := (hD m hm hlt).1 h
            rcases extend_or_commit (u := u) hq hl hc with ⟨v', -, -, p, hp, hacc⟩ | ⟨t, hlm, hcomp⟩
            · exact ⟨v', word_refutes hq hp hacc hS hne⟩
            · refine ⟨v, hcomp, ⟨m, t, hlm, hm⟩, fun hcv ↦ ?_⟩
              by_cases hmP : m ≤ P.length
              · have h2 := ((covers_drop_iff hlm (by omega)).1 hcv).2
                rw [List.drop_length_add_append, List.drop_append_of_le_length hle,
                  show u.length + P.length - (u.length + m) = P.length - m by omega,
                  show u.length + P.length + S.length - 1 - (u.length + m) =
                    P.length + S.length - 1 - m by omega]
                  at h2
                exact hcov hmP h2
              · exact not_boundary_of_lt_longestMatch hlm (by omega) (by omega) hcv.boundary
      · rintro ⟨v, hc, ⟨m, t, hl, hm⟩, hncov⟩
        obtain ⟨q', hq', h1, h2⟩ := first_token_cases hc hl hm
        rw [hq] at hq'
        cases hq'
        rcases Nat.lt_or_ge m (P ++ S).length with hlt | hge
        · obtain ⟨hla, hcd⟩ := h1 hlt
          have hcov : m ≤ P.length →
              ¬ A.Covers ((P ++ S).drop m ++ v) (P.length - m) (P.length + S.length - 1 - m) := by
            intro hmP hcv
            refine hncov ((covers_drop_iff hl (by omega)).2 ⟨by omega, ?_⟩)
            rwa [List.drop_length_add_append, List.drop_append_of_le_length (by omega),
              show u.length + P.length - (u.length + m) = P.length - m by omega,
              show u.length + P.length + S.length - 1 - (u.length + m) =
                P.length + S.length - 1 - m by omega]
          have := (hD m hm hlt).2 ⟨v, hcd, hcov⟩
          rw [hla, Option.elim_some, this, Bool.or_true]
        · obtain ⟨p, hp, hacc⟩ := h2 hge
          rw [hp, Option.elim_some, Bool.or_eq_true, decide_eq_true_eq]
          exact Or.inl ⟨_, hacc, trivial⟩
    refine ⟨?_, hmain⟩
    cases P with
    | nil =>
      have h : (A.refT [] S).2 = A.amap (A.run A.init S) S A.init false := rfl
      rw [h, amap_origin_iff hS]
      simp only [List.nil_append, List.length_nil, Nat.zero_add]
    | cons a P =>
      have h : (A.refT (a :: P) S).2 = (A.refT (a :: P) S).1 A.init false := rfl
      rw [h, hmain [] A.init rfl (Or.inr (List.cons_ne_nil a P))]
      simp only [List.nil_append, List.length_nil, Nat.zero_add]
      constructor
      · rintro ⟨v, hc, -, hn⟩
        exact ⟨v, hc, hn⟩
      · rintro ⟨v, hc, hn⟩
        obtain ⟨m, t, hl⟩ := hc.exists_longestMatch (by simp)
        exact ⟨v, hc, ⟨m, t, hl, hl.1.pos⟩, hn⟩

/-! ### The windows that occur and the certified pairs -/

/-- An occurrence in a completely tokenizable input can be cut down so that the input begins with
the token that contains the first byte of the window, with the gaps of the occurrence boundaries
exactly where they were. -/
theorem exists_tight_first {a W c : List α} (hx : A.Complete (a ++ W ++ c)) (hW : W ≠ []) :
    ∃ u v : List α, A.Complete (u ++ W ++ v) ∧
      (∀ g, g ≤ W.length →
        (A.Boundary (u ++ W ++ v) (u.length + g) ↔ A.Boundary (a ++ W ++ c) (a.length + g))) ∧
      ∃ m t, A.LongestMatch (u ++ W ++ v) (u.length + m) t ∧ 0 < m := by
  obtain ⟨u, v, hc, hb, hno, -⟩ := exists_tight_occurrence hx
  obtain ⟨n, t, hl⟩ := hc.exists_longestMatch (by simp [hW])
  have hlt : u.length < n := by
    by_contra hge
    exact hno n hl.1.pos (by omega) hl.boundary
  exact ⟨u, v, hc, hb, n - u.length, t,
    by rwa [show u.length + (n - u.length) = n by omega], by omega⟩

/-- The first half of the semantic characterization: a non-empty window `W` occurs in a completely
tokenizable input exactly when `O₀` holds or `F₀(q, false)` does for a state `q` that a non-empty
word leads to from `q₀`. -/
theorem occurs_iff_occVerdict {W : List α} (hW : W ≠ []) : A.Occurs W ↔ A.OccVerdict W := by
  constructor
  · rintro ⟨a, c, hx⟩
    obtain ⟨u, v, hc, -, m, t, hl, hm⟩ := exists_tight_first hx hW
    rw [List.append_assoc] at hc hl
    by_cases hu : u = []
    · subst hu
      exact Or.inl ((occT_snd_iff hW).2 ⟨v, hc⟩)
    · obtain ⟨q, hq, -⟩ := first_token_cases hc hl hm
      exact Or.inr ⟨q, u, ⟨hu, hq⟩, (occT_fst_iff hW hq).2 ⟨v, hc, m, t, hl, hm⟩⟩
  · rintro (h | ⟨q, u, ⟨-, hq⟩, h⟩)
    · obtain ⟨v, hc⟩ := (occT_snd_iff hW).1 h
      exact ⟨[], v, hc⟩
    · obtain ⟨v, hc, -⟩ := (occT_fst_iff hW hq).1 h
      exact ⟨u, v, by rwa [List.append_assoc]⟩

/-- The second half of the semantic characterization: `(W, o)` is a certified split window exactly
when `o` is an offset of `W` and neither `R₀` holds nor `B₀(q, false)` for a state `q` that a
non-empty word leads to from `q₀`. -/
theorem certifiedWindow_iff_not_refVerdict {W : List α} {o : ℕ} :
    A.CertifiedWindow W o ↔ o < W.length ∧ ¬ A.RefVerdict W o := by
  refine and_congr_right fun ho ↦ ?_
  have hW : W ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hlenP : (W.take o).length = o := by rw [List.length_take]; omega
  have hlenS : (W.drop o).length = W.length - o := List.length_drop
  have hS : W.drop o ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hPS : W.take o ++ W.drop o = W := List.take_append_drop o W
  have he : ∀ l : ℕ, l + o + (W.length - o) - 1 = l + W.length - 1 := fun l ↦ by omega
  obtain ⟨hsnd, hfst⟩ := refT_sem (A := A) hS (W.take o)
  rw [hPS, hlenP, hlenS, show o + (W.length - o) - 1 = W.length - 1 by omega] at hsnd
  simp only [hPS, hlenP, hlenS, he] at hfst
  constructor
  · intro hall hv
    rcases hv with h | ⟨q, u, ⟨hu, hq⟩, h⟩
    · obtain ⟨v, hc, hn⟩ := hsnd.1 h
      have := hall [] v hc
      simp only [List.nil_append, List.length_nil, Nat.zero_add] at this
      exact hn this
    · obtain ⟨v, hc, -, hn⟩ := (hfst u q hq (Or.inl hu)).1 h
      rw [← List.append_assoc] at hc hn
      exact hn (hall u v hc)
  · intro hnv a c hx
    by_contra hncov
    apply hnv
    obtain ⟨u, v, hc, hb, m, t, hl, hm⟩ := exists_tight_first hx hW
    have hncov' : ¬ A.Covers (u ++ W ++ v) (u.length + o) (u.length + W.length - 1) := by
      rw [covers_occurrence_iff hc hW]
      rw [covers_occurrence_iff hx hW] at hncov
      rintro ⟨h1, h2, h3⟩
      exact hncov
        ⟨h1, (hb o (by omega)).1 h2, fun g hg1 hg2 hg ↦ h3 g hg1 hg2 ((hb g (by omega)).2 hg)⟩
    by_cases hu : u = []
    · subst hu
      simp only [List.nil_append, List.length_nil, Nat.zero_add] at hc hncov'
      exact Or.inl (hsnd.2 ⟨v, hc, hncov'⟩)
    · rw [List.append_assoc] at hc hl hncov'
      obtain ⟨q, hq, -⟩ := first_token_cases hc hl hm
      exact Or.inr ⟨q, u, ⟨hu, hq⟩, (hfst u q hq (Or.inl hu)).2 ⟨v, hc, ⟨m, t, hl, hm⟩, hncov'⟩⟩

/-! ### The label of a gap and the pumping lemma -/

variable (A)

/-- The label of a gap `c` of `W` between the origin `o` and the end: the three maps `F`, `G` and
`A` of every state, and the state that the run from the origin is in at `c`, or `⊥`. -/
noncomputable def rightLabel (W : List α) (o c : ℕ) :
    (σ → (Bool → Bool) × (Bool → Bool) × (Bool → Bool)) × Option σ :=
  (fun q ↦ ((A.occT (W.drop c)).1 q, (A.grdT (A.run A.init (W.drop o)) (W.drop c)).1 q,
    A.amap (A.run A.init (W.drop o)) (W.drop c) q), A.run A.init ((W.take c).drop o))

/-- The label of a gap `c` of `W` to the left of the origin `o`: the two maps `F` and `B` of every
state. -/
noncomputable def leftLabel (W : List α) (o c : ℕ) : σ → (Bool → Bool) × (Bool → Bool) :=
  fun q ↦ ((A.occT (W.drop c)).1 q, (A.refT ((W.take o).drop c) (W.drop o)).1 q)

variable {A}

/-- Before the end, the answer of a gap is a value of its map, so equal maps give equal answers. -/
theorem tower_eq_of_fst_eq (base : σ → Bool → Bool) (y₀ : Bool) {T₁ T₂ : List α} (h₁ : T₁ ≠ [])
    (h₂ : T₂ ≠ []) (h : (A.tower base y₀ T₁).1 = (A.tower base y₀ T₂).1) :
    A.tower base y₀ T₁ = A.tower base y₀ T₂ :=
  Prod.ext h (by rw [tower_snd_of_ne_nil _ _ h₁, tower_snd_of_ne_nil _ _ h₂, h])

/-- Removing the bytes `M` between two gaps to the right of the origin that have the same maps and
the same state of the run from the origin changes no answer of the recursion. -/
theorem verdicts_cut_right {X M Y : List α} {o : ℕ} (ho : o ≤ X.length) (hY : Y ≠ [])
    (hF : (A.occT (M ++ Y)).1 = (A.occT Y).1)
    (hG : (A.grdT (A.run A.init ((X ++ (M ++ Y)).drop o)) (M ++ Y)).1 =
      (A.grdT (A.run A.init ((X ++ (M ++ Y)).drop o)) Y).1)
    (hA : A.amap (A.run A.init ((X ++ (M ++ Y)).drop o)) (M ++ Y) =
      A.amap (A.run A.init ((X ++ (M ++ Y)).drop o)) Y)
    (hrun : A.run A.init (X.drop o ++ M) = A.run A.init (X.drop o)) :
    (A.OccVerdict (X ++ (M ++ Y)) ↔ A.OccVerdict (X ++ Y)) ∧
      (A.RefVerdict (X ++ (M ++ Y)) o ↔ A.RefVerdict (X ++ Y) o) := by
  have hMY : M ++ Y ≠ [] := by simp [hY]
  have hb : A.run A.init ((X ++ (M ++ Y)).drop o) = A.run A.init ((X ++ Y).drop o) := by
    rw [List.drop_append_of_le_length ho, List.drop_append_of_le_length ho,
      ← List.append_assoc, run_append, hrun,
      ← run_append]
  have hocc : ∀ X', A.occT (X' ++ (M ++ Y)) = A.occT (X' ++ Y) :=
    tower_append_congr _ _ (tower_eq_of_fst_eq _ _ hMY hY hF)
  have hgrd : ∀ X', A.grdT (A.run A.init ((X ++ (M ++ Y)).drop o)) (X' ++ (M ++ Y)) =
      A.grdT (A.run A.init ((X ++ (M ++ Y)).drop o)) (X' ++ Y) :=
    tower_append_congr _ _ (tower_eq_of_fst_eq _ _ hMY hY hG)
  have hamap : A.amap (A.run A.init ((X ++ (M ++ Y)).drop o)) (X.drop o ++ (M ++ Y)) =
      A.amap (A.run A.init ((X ++ (M ++ Y)).drop o)) (X.drop o ++ Y) :=
    maps_append_congr _ _ hA (fun X' ↦ congrArg Prod.snd (hgrd X')) _
  rw [List.drop_append_of_le_length ho] at hamap
  have href : A.refT ((X ++ (M ++ Y)).take o) ((X ++ (M ++ Y)).drop o) =
      A.refT ((X ++ Y).take o) ((X ++ Y).drop o) := by
    rw [refT, refT, ← hb, List.take_append_of_le_length ho, List.take_append_of_le_length ho,
      List.drop_append_of_le_length ho, List.drop_append_of_le_length ho, hocc, hamap]
  exact ⟨by rw [OccVerdict, OccVerdict, hocc], by rw [RefVerdict, RefVerdict, href]⟩

/-- Removing the bytes `M` between two gaps to the left of the origin that have the same maps
changes no answer of the recursion, the origin staying at its byte. -/
theorem verdicts_cut_left {X M Y : List α} {j : ℕ} (hj : 0 < j) (hjY : j ≤ Y.length)
    (hF : (A.occT (M ++ Y)).1 = (A.occT Y).1)
    (hB : (A.refT (M ++ Y.take j) (Y.drop j)).1 = (A.refT (Y.take j) (Y.drop j)).1) :
    (A.OccVerdict (X ++ (M ++ Y)) ↔ A.OccVerdict (X ++ Y)) ∧
      (A.RefVerdict (X ++ (M ++ Y)) (X.length + (M.length + j)) ↔
        A.RefVerdict (X ++ Y) (X.length + j)) := by
  have hY : Y ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hY1 : Y.take j ≠ [] := by
    apply List.ne_nil_of_length_pos
    rw [List.length_take]
    omega
  have hocc : ∀ X', A.occT (X' ++ (M ++ Y)) = A.occT (X' ++ Y) :=
    tower_append_congr _ _ (tower_eq_of_fst_eq _ _ (by simp [hY]) hY hF)
  have href : A.refT (X ++ (M ++ Y.take j)) (Y.drop j) = A.refT (X ++ Y.take j) (Y.drop j) :=
    tower_append_congr _ _ (tower_eq_of_fst_eq _ _ (by simp [hY1]) hY1 hB) X
  refine ⟨by rw [OccVerdict, OccVerdict, hocc], ?_⟩
  rw [RefVerdict, RefVerdict, List.take_length_add_append, List.take_length_add_append,
    List.take_length_add_append, List.drop_length_add_append, List.drop_length_add_append,
    List.drop_length_add_append, href]

/-- A window cut at two of its gaps. -/
theorem exists_eq_append_of_lt {W : List α} {c c' : ℕ} (hcc : c ≤ c') (hck : c' ≤ W.length) :
    ∃ X M Y, W = X ++ (M ++ Y) ∧ X.length = c ∧ c' = X.length + M.length ∧
      W.take c ++ W.drop c' = X ++ Y := by
  refine ⟨W.take c, (W.drop c).take (c' - c), W.drop c', ?_, ?_, ?_, rfl⟩
  · have h : W.drop c' = (W.drop c).drop (c' - c) := by
      rw [List.drop_drop, show c + (c' - c) = c' by omega]
    rw [h, List.take_append_drop, List.take_append_drop]
  · rw [List.length_take]
    omega
  · rw [List.length_take, List.length_take, List.length_drop]
    omega

/-- The pumping lemma between the origin and the end. If two gaps `c < c'` of `W`, both strictly
between the origin `o` and the end, have the same label, then `W` without the bytes between them,
with the same origin, occurs exactly when `W` does and is certified exactly when `W` is. -/
theorem pump_right {W : List α} {o c c' : ℕ} (hoc : o < c) (hcc : c < c') (hck : c' < W.length)
    (h : A.rightLabel W o c = A.rightLabel W o c') :
    (A.Occurs W ↔ A.Occurs (W.take c ++ W.drop c')) ∧
      (A.CertifiedWindow W o ↔ A.CertifiedWindow (W.take c ++ W.drop c') o) := by
  obtain ⟨X, M, Y, rfl, rfl, rfl, hcut⟩ :=
    exists_eq_append_of_lt (Nat.le_of_lt hcc) (Nat.le_of_lt hck)
  rw [hcut]
  have hlen : (X ++ (M ++ Y)).length = X.length + (M.length + Y.length) := by simp
  have hY : Y ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  simp only [rightLabel, List.drop_left, List.take_left, List.drop_length_add_append,
    List.take_length_add_append] at h1 h2
  have hF : (A.occT (M ++ Y)).1 = (A.occT Y).1 := funext fun q ↦ congrArg Prod.fst (congrFun h1 q)
  have hG := funext fun q ↦ congrArg (fun z ↦ z.2.1) (congrFun h1 q)
  have hA := funext fun q ↦ congrArg (fun z ↦ z.2.2) (congrFun h1 q)
  rw [List.drop_append_of_le_length (Nat.le_of_lt hoc)] at h2
  obtain ⟨hv1, hv2⟩ := verdicts_cut_right (X := X) (Nat.le_of_lt hoc) hY hF hG hA h2.symm
  rw [occurs_iff_occVerdict (by simp [hY]), occurs_iff_occVerdict (by simp [hY]), hv1,
    certifiedWindow_iff_not_refVerdict, certifiedWindow_iff_not_refVerdict,
      hv2, hlen, List.length_append]
  exact ⟨Iff.rfl, and_congr_left fun _ ↦ ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩⟩

/-- The pumping lemma to the left of the origin. If two gaps `c < c'` of `W`, both strictly to the
left of the origin `o`, have the same label, then `W` without the bytes between them, with its
origin at the byte where `W` has it, occurs exactly when `W` does and is certified exactly when `W`
is. -/
theorem pump_left {W : List α} {o c c' : ℕ} (hcc : c < c') (hco : c' < o) (ho : o < W.length)
    (h : A.leftLabel W o c = A.leftLabel W o c') :
    (A.Occurs W ↔ A.Occurs (W.take c ++ W.drop c')) ∧
      (A.CertifiedWindow W o ↔ A.CertifiedWindow (W.take c ++ W.drop c') (o - (c' - c))) := by
  obtain ⟨X, M, Y, rfl, rfl, rfl, hcut⟩ :=
    exists_eq_append_of_lt (Nat.le_of_lt hcc) (Nat.le_of_lt (Nat.lt_trans hco ho))
  rw [hcut]
  have hlen : (X ++ (M ++ Y)).length = X.length + (M.length + Y.length) := by simp
  obtain ⟨j, rfl⟩ : ∃ j, o = X.length + (M.length + j) := ⟨o - (X.length + M.length), by omega⟩
  have hj : 0 < j := by omega
  have hjY : j < Y.length := by omega
  have hY : Y ≠ [] := List.ne_nil_of_length_pos (by omega)
  have h := congrFun h
  simp only [leftLabel, List.drop_left, List.drop_length_add_append,
    List.take_length_add_append] at h
  have hF : (A.occT (M ++ Y)).1 = (A.occT Y).1 := funext fun q ↦ congrArg Prod.fst (h q)
  have hB := funext fun q ↦ congrArg Prod.snd (h q)
  obtain ⟨hv1, hv2⟩ := verdicts_cut_left (X := X) hj (Nat.le_of_lt hjY) hF hB
  rw [occurs_iff_occVerdict (by simp [hY]), occurs_iff_occVerdict (by simp [hY]), hv1,
    certifiedWindow_iff_not_refVerdict, certifiedWindow_iff_not_refVerdict,
      hv2, hlen, List.length_append,
    show X.length + (M.length + j) - (X.length + M.length - X.length) = X.length + j by omega]
  exact ⟨Iff.rfl, and_congr_left fun _ ↦ ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩⟩

end Automaton

end SplitPoints
