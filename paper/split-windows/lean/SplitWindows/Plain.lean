module

public import Mathlib.Data.Fintype.Sum
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.FinCases
public import SplitWindows.GivenWindow
public import SplitWindows.Profile
public import SplitWindows.Scan

/-!
# The token set of Appendix A

The token set of Appendix A (the proof of Theorem 15, Windows that need no witness), over its six
symbols. For a complete deterministic automaton `B = (Q, {a, b}, δ)`, states `s_1, …, s_m` of it and
a state `f`, the token automaton has the symbols `H`, `t`, `j`, `a`, `b`, `E` and the states root,
`h_0, …, h_m`, `g`, `c_1, …, c_m`, the states of `Q`, `T` and `Z`, which are `|Q| + 2m + 5`, with
one token kind. A word is bad when it is `H t^m j w E` for a word `w` of letters that leads every
`s_i` to `f`. The file proves that the root does not accept, that nothing enters it, that every
state is live when `B` is strongly connected with a state other than `f` and `m ≥ 1`, and the key
fact: a word over the six symbols occurs in a completely tokenizable input exactly when it has no
bad factor, and for a word `x` without a bad factor the input `H E x` is completely tokenizable.
With `z` a shortest word that leads every `s_i` to `f`, the word `H t^m j z E` of `m + |z| + 3`
symbols does not occur, and every shorter word occurs.
-/

@[expose] public section

namespace SplitWindows

namespace Plain

open SplitPoints SplitPoints.Automaton

/-! ### General aids on runs and matches -/

section General

variable {α : Type*} {σ : Type*} {τ : Type*} {A : Automaton α σ τ}

/-- A run all of whose states after the first do not accept. -/
def Quiet (A : Automaton α σ τ) : σ → List α → σ → Prop
  | q, [], q' => q = q'
  | q, a :: p, q' => ∃ r, A.step q a = some r ∧ A.accept r = none ∧ Quiet A r p q'

/-- Quiet runs compose: a quiet run from `q` over `p` to `q'` followed by one from `q'` over `p'` to
`q''` is a quiet run from `q` over `p ++ p'` to `q''`. -/
theorem Quiet.append {q q' q'' : σ} {p p' : List α} (h : Quiet A q p q') (h' : Quiet A q' p' q'') :
    Quiet A q (p ++ p') q'' := by
  induction p generalizing q with
  | nil =>
    obtain rfl : q = q' := h
    exact h'
  | cons a p ih =>
    obtain ⟨r, hr, ha, hq⟩ := h
    exact ⟨r, hr, ha, ih hq⟩

/-- A quiet run from `q` over `p` to `q'` is a run: `δ*(q, p) = q'`. -/
theorem Quiet.run {q q' : σ} {p : List α} (h : Quiet A q p q') : A.run q p = some q' := by
  induction p generalizing q with
  | nil =>
    obtain rfl : q = q' := h
    rfl
  | cons a p ih =>
    obtain ⟨r, hr, -, hq⟩ := h
    exact A.run_cons_eq_some.2 ⟨r, hr, ih hq⟩

/-- No accepted word ends inside a quiet run, nor after it when none begins at its last state. -/
theorem Quiet.noMatch {q q' : σ} {p r : List α} (h : Quiet A q p q')
    (hr : ∀ n t, ¬ A.MatchFrom q' r n t) :
    ∀ n t, ¬ A.MatchFrom q (p ++ r) n t := by
  induction p generalizing q with
  | nil =>
    obtain rfl : q = q' := h
    exact hr
  | cons a p ih =>
    obtain ⟨r', hr', ha, hq⟩ := h
    intro n t hm
    obtain ⟨q1, h1, h2⟩ := matchFrom_cons.1 hm
    rw [hr'] at h1
    obtain rfl := Option.some.inj h1
    rcases h2 with ⟨-, hacc⟩ | ⟨k, -, hk⟩
    · rw [ha] at hacc
      cases hacc
    · exact ih hq k t hk

/-- When `q` has no transition on `a`, no word that begins with `a` is accepted from `q`. -/
theorem noMatch_of_step {q : σ} {a : α} {r : List α} (h : A.step q a = none) (n : ℕ) (t : τ) :
    ¬ A.MatchFrom q (a :: r) n t := by
  intro hm
  obtain ⟨q1, h1, -⟩ := matchFrom_cons.1 hm
  rw [h] at h1
  cases h1

/-- When nothing is accepted from the state after the first byte on, every accepted prefix is that
byte. -/
theorem match_one {a : α} {r : List α} {q1 : σ} (h : A.step A.init a = some q1)
    (hr : ∀ n t, ¬ A.MatchFrom q1 r n t) {n : ℕ} {t : τ} (hm : A.Match (a :: r) n t) : n = 1 := by
  obtain ⟨q', h1, h2⟩ := matchFrom_cons.1 hm
  rw [h] at h1
  obtain rfl := Option.some.inj h1
  rcases h2 with ⟨hn, -⟩ | ⟨k, -, hk⟩
  · exact hn
  · exact absurd hk (hr k t)

/-- When `q₀` reads `a` to a state that accepts `t` and from which no prefix of `r` is accepted, the
longest match of `a :: r` is its first byte, with token `t`. -/
theorem longestMatch_one {a : α} {r : List α} {q1 : σ} {t : τ} (h : A.step A.init a = some q1)
    (ha : A.accept q1 = some t) (hr : ∀ n t, ¬ A.MatchFrom q1 r n t) :
    A.LongestMatch (a :: r) 1 t :=
  ⟨matchFrom_cons.2 ⟨q1, h, Or.inl ⟨rfl, ha⟩⟩, fun _ _ hm ↦ Nat.le_of_eq (match_one h hr hm)⟩

/-- An accepted word after which nothing more is accepted is the longest match. -/
theorem longestMatch_word {p r : List α} {q : σ} {t : τ} (hp : p ≠ []) (h : A.run A.init p = some q)
    (ha : A.accept q = some t) (hr : ∀ n t, ¬ A.MatchFrom q r n t) :
    A.LongestMatch (p ++ r) p.length t := by
  refine ⟨⟨List.length_pos_iff.2 hp, by simp, q, by simpa using h, ha⟩, fun n t' hm ↦ ?_⟩
  by_contra hlt
  obtain ⟨-, hle, qa, hrun, hacc⟩ := hm
  have e : (p ++ r).take n = p ++ r.take (n - p.length) := by
    rw [List.take_append, List.take_of_length_le (by omega)]
  rw [e, run_append, h] at hrun
  rw [List.length_append] at hle
  exact hr (n - p.length) t' ⟨by omega, by omega, qa, hrun, hacc⟩

/-- An input is completely tokenizable when the rest after its longest match is. -/
theorem complete_of_longestMatch {w : List α} {n : ℕ} {t : τ} (h : A.LongestMatch w n t)
    (hc : A.Complete (w.drop n)) : A.Complete w := by
  have hle := h.1.le_length
  rw [Complete] at hc ⊢
  rw [con_of_longestMatch h, hc, List.length_drop]
  omega

/-- At a boundary of a completely tokenizable input where every accepted prefix of the rest is one
byte, the next offset is a boundary. -/
theorem boundary_succ {p r : List α} {a : α} (hx : A.Complete (p ++ a :: r))
    (hb : A.Boundary (p ++ a :: r) p.length) (h1 : ∀ n t, A.Match (a :: r) n t → n = 1) :
    A.Boundary (p ++ a :: r) (p.length + 1) := by
  obtain ⟨n, t, hl, hn, -⟩ := hx.exists_longestMatch_of_boundary hb (by simp)
  rw [List.drop_left] at hl
  rwa [h1 n t hl.1] at hn

/-- A boundary of a completely tokenizable input is not followed by bytes that begin no accepted
word. -/
theorem not_boundary_of_no_match {p r : List α} {a : α} (hx : A.Complete (p ++ a :: r))
    (h0 : ∀ n t, ¬ A.Match (a :: r) n t) : ¬ A.Boundary (p ++ a :: r) p.length := by
  intro hb
  obtain ⟨n, t, hl, -, -⟩ := hx.exists_longestMatch_of_boundary hb (by simp)
  rw [List.drop_left] at hl
  exact h0 n t hl.1

end General

/-! ### The symbols, the states and the bad words -/

/-- The six symbols. -/
inductive Sym
  | H | t | j | a | b | E
  deriving DecidableEq

/-- The letters `a` and `b` of the automaton `B`, with `false` for `a` and `true` for `b`. -/
def letter : Bool → Sym
  | false => .a
  | true => .b

/-- The states: the root, `h_0, …, h_m`, `g`, `c_1, …, c_m` (numbered from `0`), the states of `Q`,
`T` and `Z`. -/
inductive St (Q : Type) (m : ℕ)
  | root
  | h (i : Fin (m + 1))
  | g
  | c (i : Fin m)
  | q (p : Q)
  | T
  | Z
  deriving DecidableEq

variable {Q : Type} {m : ℕ}

/-- The word `w` leads every `s_i` to `f`: in the paper's notation, `δ(S, w) = {f}`. -/
def Sends (δ : Q → Bool → Q) (s : Fin m → Q) (f : Q) (w : List Bool) : Prop :=
  ∀ i, w.foldl δ (s i) = f

/-- The word `H t^m j w E`. -/
def badWord (m : ℕ) (w : List Bool) : List Sym :=
  .H :: (List.replicate m .t ++ .j :: (w.map letter ++ [.E]))

/-- A bad word: `H t^m j w E` for a word `w` of letters that leads every `s_i` to `f`. -/
def Bad (δ : Q → Bool → Q) (s : Fin m → Q) (f : Q) (X : List Sym) : Prop :=
  ∃ w, Sends δ s f w ∧ X = badWord m w

/-- The word `x` has no bad factor. -/
def NoBad (δ : Q → Bool → Q) (s : Fin m → Q) (f : Q) (x : List Sym) : Prop :=
  ∀ u X v, x = u ++ X ++ v → ¬ Bad δ s f X

/-- The word `H t^m j w E` has `m + |w| + 3` symbols. -/
theorem length_badWord (m : ℕ) (w : List Bool) : (badWord m w).length = m + w.length + 3 := by
  simp only [badWord, List.length_cons, List.length_append, List.length_replicate,
    List.length_map, List.length_nil]
  omega

/-! ### The number of states -/

/-- The states sorted by kind. -/
def stEquiv : St Q m ≃ (Fin 4 ⊕ Fin (m + 1)) ⊕ (Fin m ⊕ Q) where
  toFun
    | .root => .inl (.inl 0)
    | .g => .inl (.inl 1)
    | .T => .inl (.inl 2)
    | .Z => .inl (.inl 3)
    | .h i => .inl (.inr i)
    | .c i => .inr (.inl i)
    | .q p => .inr (.inr p)
  invFun
    | .inl (.inl 0) => .root
    | .inl (.inl 1) => .g
    | .inl (.inl 2) => .T
    | .inl (.inl 3) => .Z
    | .inl (.inr i) => .h i
    | .inr (.inl i) => .c i
    | .inr (.inr p) => .q p
  left_inv := by rintro (_ | _ | _ | _ | _ | _ | _) <;> rfl
  right_inv := by
    rintro ((i | _) | (_ | _))
    · fin_cases i <;> rfl
    · rfl
    · rfl
    · rfl

/-- The states of the automaton form a finite type when `Q` does. -/
instance [Fintype Q] : Fintype (St Q m) := Fintype.ofEquiv _ stEquiv.symm

/-- The automaton has `|Q| + 2m + 5` states. -/
theorem card_st [Finite Q] : Nat.card (St Q m) = Nat.card Q + 2 * m + 5 := by
  rw [Nat.card_congr stEquiv, Nat.card_sum, Nat.card_sum, Nat.card_sum]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
  omega

/-! ### The token automaton -/

variable [DecidableEq Q]

/-- The token automaton of a transition function `δ` on `Q`, states `s_1, …, s_m` and a state `f`.
The root reads `H` to `h_0`, `t` to `c_1`, and `j`, `a`, `b` to `T`. A state `h_i` with `i < m`
reads `t` to `h_(i+1)`, the last reads `j` to `g`, and `g` keeps itself on `a` and `b`; every other
symbol but `H` leads these states to `Z`, except that `g` does not read `E`. A state `c_i` reads `j`
to `s_i` and, when it is not the last, `t` to `c_(i+1)`. The states of `Q` read `a` and `b` as `δ`
says, and each of them but `f` reads `E` to `Z`. The state `Z` keeps itself on every symbol but `H`.
The states `h_0`, `c_1`, `T` and `Z` accept, with the one token kind. -/
def aut (δ : Q → Bool → Q) (s : Fin m → Q) (f : Q) : Automaton Sym (St Q m) Unit where
  step
    | .root, .H => some (.h ⟨0, Nat.succ_pos m⟩)
    | .root, .t => if h : 0 < m then some (.c ⟨0, h⟩) else none
    | .root, .j => some .T
    | .root, .a => some .T
    | .root, .b => some .T
    | .h i, .t => if h : (i : ℕ) < m then some (.h ⟨i + 1, Nat.succ_lt_succ h⟩) else some .Z
    | .h i, .j => if (i : ℕ) < m then some .Z else some .g
    | .h _, .a => some .Z
    | .h _, .b => some .Z
    | .h _, .E => some .Z
    | .g, .a => some .g
    | .g, .b => some .g
    | .g, .t => some .Z
    | .g, .j => some .Z
    | .c i, .j => some (.q (s i))
    | .c i, .t => if h : (i : ℕ) + 1 < m then some (.c ⟨i + 1, h⟩) else none
    | .q p, .a => some (.q (δ p false))
    | .q p, .b => some (.q (δ p true))
    | .q p, .E => if p = f then none else some .Z
    | .Z, .H => none
    | .Z, _ => some .Z
    | _, _ => none
  init := .root
  accept
    | .h i => if (i : ℕ) = 0 then some () else none
    | .c i => if (i : ℕ) = 0 then some () else none
    | .T => some ()
    | .Z => some ()
    | _ => none

variable {δ : Q → Bool → Q} {s : Fin m → Q} {f : Q}

/-- The accepting states are `h_0`, `c_1`, `T` and `Z`. -/
theorem accepting_iff {st : St Q m} :
    (aut δ s f).Accepting st ↔
      st = .h ⟨0, Nat.succ_pos m⟩ ∨ (∃ h : 0 < m, st = .c ⟨0, h⟩) ∨ st = .T ∨ st = .Z := by
  cases st with
  | h i =>
    simp only [Accepting, aut, reduceCtorEq, or_false, St.h.injEq, Fin.ext_iff, exists_false]
    split <;> simp_all
  | c i =>
    simp only [Accepting, aut, reduceCtorEq, or_false, false_or, St.c.injEq, Fin.ext_iff]
    split
    · simpa using ⟨i.pos, by assumption⟩
    · simp_all
  | _ => simp [Accepting, aut]

/-- The root does not accept. -/
theorem not_accepting_root : ¬ (aut δ s f).Accepting (aut δ s f).init := by
  rintro ⟨t, ht⟩
  cases ht

/-- Nothing enters the root. -/
theorem step_ne_root {p p' : St Q m} {x : Sym} (h : (aut δ s f).step p x = some p') :
    p' ≠ .root := by
  rintro rfl
  cases p <;> cases x <;>
    simp only [aut, reduceCtorEq, Option.some.injEq] at h <;> split at h <;> cases h

/-- Only the root reads `H`. -/
theorem step_H {p : St Q m} (hp : p ≠ .root) : (aut δ s f).step p .H = none := by
  cases p <;> first | rfl | exact absurd rfl hp

/-- No run over a non-empty word ends at the root. -/
theorem run_ne_root {p p' : St Q m} {y : List Sym} (hy : y ≠ [])
    (h : (aut δ s f).run p y = some p') :
    p' ≠ .root := by
  rcases List.eq_nil_or_concat y with rfl | ⟨y', x, rfl⟩
  · exact absurd rfl hy
  · rw [List.concat_eq_append] at h
    obtain ⟨r, -, hr⟩ := (aut δ s f).run_append_eq_some.1 h
    obtain ⟨r', hr', hnil⟩ := (aut δ s f).run_cons_eq_some.1 hr
    obtain rfl := Option.some.inj hnil
    exact step_ne_root hr'

/-! ### Runs -/

/-- No letter is `E`. -/
theorem letter_ne_E (x : Bool) : letter x ≠ .E := by
  cases x <;> simp [letter]

/-- The state `T` reads no symbol. -/
theorem step_T (x : Sym) : (aut δ s f).step (.T : St Q m) x = none := by
  cases x <;> rfl

/-- No word is accepted from the state `T`. -/
theorem noMatch_T (r : List Sym) (n : ℕ) (t : Unit) :
    ¬ (aut δ s f).MatchFrom (.T : St Q m) r n t := by
  cases r with
  | nil => exact matchFrom_nil
  | cons x r => exact noMatch_of_step (step_T x) n t

/-- The end of a segment: the end of the input or an `H`. -/
def Edge (r : List Sym) : Prop := r = [] ∨ ∃ r', r = .H :: r'

/-- No accepted word continues past the end of a segment. -/
theorem noMatch_edge {p : St Q m} (hp : p ≠ .root) {r : List Sym} (hr : Edge r) (n : ℕ) (t : Unit) :
    ¬ (aut δ s f).MatchFrom p r n t := by
  rcases hr with rfl | ⟨r', rfl⟩
  · exact matchFrom_nil
  · exact noMatch_of_step (step_H hp) n t

/-- The state `Z` keeps itself on every word without `H`. -/
theorem run_Z {y : List Sym} (hy : Sym.H ∉ y) : (aut δ s f).run (.Z : St Q m) y = some .Z := by
  induction y with
  | nil => rfl
  | cons x y ih =>
    have hx : (aut δ s f).step (.Z : St Q m) x = some .Z := by
      cases x <;> first | rfl | exact absurd List.mem_cons_self hy
    exact (aut δ s f).run_cons_eq_some.2 ⟨_, hx, ih fun h ↦ hy (List.mem_cons_of_mem _ h)⟩

/-- For `i + k = l ≤ m`, the run from `h_i` over `t^k` reaches `h_l` without accepting. -/
theorem quiet_h (k : ℕ) : ∀ (i l : ℕ) (_ : i + k = l) (hl : l ≤ m),
    Quiet (aut δ s f) (.h ⟨i, by omega⟩) (List.replicate k .t) (.h ⟨l, by omega⟩) := by
  induction k with
  | zero =>
    rintro i l rfl hl
    rfl
  | succ k ih =>
    intro i l hil hl
    have hi : i < m := by omega
    refine ⟨.h ⟨i + 1, by omega⟩, ?_, ?_, ih (i + 1) l (by omega) hl⟩
    · simp only [aut, hi, ↓reduceDIte]
    · simp only [aut, Nat.add_eq_zero_iff, Nat.succ_ne_self, and_false, ↓reduceIte]

/-- The run from `g` over a word of letters stays at `g` without accepting. -/
theorem quiet_g (w : List Bool) : Quiet (aut δ s f) (.g : St Q m) (w.map letter) .g := by
  induction w with
  | nil => rfl
  | cons x w ih => cases x <;> exact ⟨.g, rfl, rfl, ih⟩

/-- From `h_0` the run over `t^m j w` passes through the states `h_i` and `g` without accepting. -/
theorem quiet_form (w : List Bool) :
    Quiet (aut δ s f) (.h ⟨0, Nat.succ_pos m⟩) (List.replicate m .t ++ .j :: w.map letter) .g := by
  refine (quiet_h m 0 m (Nat.zero_add m) (Nat.le_refl m)).append ⟨.g, ?_, rfl, quiet_g w⟩
  simp only [aut, Nat.lt_irrefl, ↓reduceIte]

/-- For `i + k = l < m`, the run from `c_(i+1)` over `t^k` reaches `c_(l+1)` without accepting. -/
theorem quiet_c (k : ℕ) : ∀ (i l : ℕ) (_ : i + k = l) (hl : l < m),
    Quiet (aut δ s f) (.c ⟨i, by omega⟩) (List.replicate k .t) (.c ⟨l, hl⟩) := by
  induction k with
  | zero =>
    rintro i l rfl hl
    rfl
  | succ k ih =>
    intro i l hil hl
    have hi : i + 1 < m := by omega
    refine ⟨.c ⟨i + 1, hi⟩, ?_, ?_, ih (i + 1) l (by omega) hl⟩
    · simp only [aut, hi, ↓reduceDIte]
    · simp only [aut, Nat.add_eq_zero_iff, Nat.succ_ne_self, and_false, ↓reduceIte]

/-- The run from a state `p` of `Q` over a word `w` of letters reaches `δ(p, w)` without
accepting. -/
theorem quiet_q (w : List Bool) (p : Q) :
    Quiet (aut δ s f) (.q p : St Q m) (w.map letter) (.q (w.foldl δ p)) := by
  induction w generalizing p with
  | nil => rfl
  | cons x w ih => cases x <;> exact ⟨_, rfl, rfl, ih _⟩

/-- From `c_1` the run over `t^k j w` passes through `c_(k+1)` to `δ(s_(k+1), w)` without accepting.
-/
theorem quiet_col {k : ℕ} (hk : k < m) (w : List Bool) :
    Quiet (aut δ s f) (.c ⟨0, by omega⟩) (List.replicate k .t ++ .j :: w.map letter)
      (.q (w.foldl δ (s ⟨k, hk⟩))) :=
  (quiet_c k 0 k (Nat.zero_add k) hk).append ⟨_, rfl, rfl, quiet_q w _⟩

/-- The root reads `t` to `c_1` when `m ≥ 1`. -/
theorem step_root_t (hm : 0 < m) : (aut δ s f).step .root .t = some (.c ⟨0, hm⟩) := by
  simp only [aut, hm, ↓reduceDIte]

/-- The state `c_1` accepts, with the one token kind. -/
theorem accept_c_zero (hm : 0 < m) : (aut δ s f).accept (.c ⟨0, hm⟩) = some () := rfl

/-- A state of `Q` other than `f` reads `E` to `Z`. -/
theorem step_q_E (p : Q) (hp : p ≠ f) : (aut δ s f).step (.q p : St Q m) .E = some .Z := by
  simp only [aut, hp, ↓reduceIte]

/-- The state `f` does not read `E`. -/
theorem step_f_E : (aut δ s f).step (.q f : St Q m) .E = none := by
  simp only [aut, ↓reduceIte]

/-! ### Every state is live -/

/-- Every state is live when every state of `B` is reached from every state, some state is not `f`,
and `m ≥ 1`. -/
theorem live_all (hm : 0 < m) (hsc : ∀ p p' : Q, ∃ w : List Bool, w.foldl δ p = p')
    (hf : ∃ p : Q, p ≠ f) (st : St Q m) :
    (aut δ s f).Live st := by
  have hZ : (aut δ s f).CoAcc (.Z : St Q m) := Accepting.coAcc ⟨(), rfl⟩
  have hq : ∀ p : Q, (aut δ s f).CoAcc (.q p : St Q m) := by
    intro p
    obtain ⟨p', hp'⟩ := hf
    obtain ⟨w, rfl⟩ := hsc p p'
    exact CoAcc.of_run (quiet_q w p).run (CoAcc.of_step (step_q_E _ hp') hZ)
  have hroot : (aut δ s f).Reachable (.root : St Q m) := (aut δ s f).reachable_init
  have hh0 : (aut δ s f).Reachable (.h ⟨0, Nat.succ_pos m⟩ : St Q m) := hroot.step (a := .H) rfl
  have hc0 : (aut δ s f).Reachable (.c ⟨0, hm⟩ : St Q m) := hroot.step (step_root_t hm)
  cases st with
  | root => exact ⟨hroot, CoAcc.of_step (a := .H) rfl (Accepting.coAcc ⟨(), rfl⟩)⟩
  | h i =>
    exact ⟨hh0.run (quiet_h i 0 i (Nat.zero_add _) (Nat.le_of_lt_succ i.2)).run,
      CoAcc.of_step (a := .E) rfl hZ⟩
  | g => exact ⟨hh0.run (quiet_form []).run, CoAcc.of_step (a := .t) rfl hZ⟩
  | c i => exact
    ⟨hc0.run (quiet_c i 0 i (Nat.zero_add _) i.2).run, CoAcc.of_step (a := .j) rfl (hq _)⟩
  | q p =>
    obtain ⟨w, hw⟩ := hsc (s ⟨0, hm⟩) p
    have := hc0.run (quiet_col (δ := δ) (s := s) (f := f) hm w).run
    rw [hw] at this
    exact ⟨this, hq p⟩
  | T => exact ⟨hroot.step (a := .j) rfl, Accepting.coAcc ⟨(), rfl⟩⟩
  | Z => exact ⟨hh0.step (a := .E) rfl, hZ⟩

/-! ### A completely tokenizable input has no bad factor -/

/-- Every `H` of a completely tokenizable input begins a token. -/
theorem boundary_H {u v : List Sym} (hx : (aut δ s f).Complete (u ++ .H :: v)) :
    (aut δ s f).Boundary (u ++ .H :: v) u.length := by
  obtain ⟨u₁, u₂, v₁, v₂, t, rfl, -, hb, -, -, hw⟩ := hx.exists_token_at
  obtain ⟨-, qa, hrun, -⟩ := hw
  obtain ⟨r, hr, hr'⟩ := (aut δ s f).run_append_eq_some.1 hrun
  obtain ⟨r', hH, -⟩ := (aut δ s f).run_cons_eq_some.1 hr'
  by_cases hu : u₂ = []
  · subst hu
    simpa using hb
  · rw [step_H (run_ne_root hu hr)] at hH
    cases hH

/-- In a completely tokenizable input the offset before an `E` is not a boundary. -/
theorem not_boundary_E {p v : List Sym} (hx : (aut δ s f).Complete (p ++ .E :: v)) :
    ¬ (aut δ s f).Boundary (p ++ .E :: v) p.length :=
  not_boundary_of_no_match hx fun n t ↦ noMatch_of_step (q := (aut δ s f).init) rfl n t

/-- In a completely tokenizable input the offset before a word of letters followed by `E` is not a
boundary. -/
theorem not_boundary_letters (w : List Bool) : ∀ {p v : List Sym},
    (aut δ s f).Complete (p ++ (w.map letter ++ .E :: v)) →
      ¬ (aut δ s f).Boundary (p ++ (w.map letter ++ .E :: v)) p.length := by
  induction w with
  | nil => exact fun hx ↦ not_boundary_E hx
  | cons x w ih =>
    intro p v hx hb
    have hstep : (aut δ s f).step (aut δ s f).init (letter x) = some .T := by cases x <;> rfl
    have h1 := boundary_succ (by simpa using hx) (by simpa using hb)
      fun n t ↦ match_one hstep (noMatch_T _)
    have e : p ++ (List.map letter (x :: w) ++ Sym.E :: v) =
      (p ++ [letter x]) ++ (w.map letter ++ .E :: v) := by
      simp
    rw [e] at hx
    refine ih hx ?_
    simpa using h1

/-- For `k ≤ m` and a word `w` of letters that leads each of `s_1, …, s_k` to `f`, in a completely
tokenizable input the offset before `t^k j w E` is not a boundary. -/
theorem not_boundary_col {w : List Bool} (k : ℕ) (hk : k ≤ m)
    (hw : ∀ i : Fin m, (i : ℕ) < k → w.foldl δ (s i) = f) : ∀ {p v : List Sym},
    (aut δ s f).Complete (p ++ (List.replicate k .t ++ .j :: (w.map letter ++ .E :: v))) →
      ¬ (aut δ s f).Boundary
        (p ++ (List.replicate k .t ++ .j :: (w.map letter ++ .E :: v))) p.length := by
  induction k with
  | zero =>
    intro p v hx hb
    have h1 := boundary_succ (by simpa using hx) (by simpa using hb)
      fun n t ↦ match_one (q1 := St.T) rfl (noMatch_T _)
    have e : p ++ (List.replicate 0 Sym.t ++ .j :: (w.map letter ++ .E :: v)) =
        (p ++ [.j]) ++ (w.map letter ++ .E :: v) := by simp
    rw [e] at hx
    exact not_boundary_letters w hx (by simpa using h1)
  | succ k ih =>
    intro p v hx hb
    have hm : 0 < m := by omega
    have hno : ∀ n t, ¬ (aut δ s f).MatchFrom (.c ⟨0, hm⟩)
        (List.replicate k .t ++ .j :: (w.map letter ++ .E :: v)) n t := by
      have hq := quiet_col (δ := δ) (s := s) (f := f) (show k < m by omega) w
      rw [hw ⟨k, by omega⟩ (Nat.lt_succ_self k)] at hq
      have := hq.noMatch (r := .E :: v) fun n t ↦ noMatch_of_step step_f_E n t
      simpa using this
    have e : p ++ (List.replicate (k + 1) Sym.t ++ .j :: (w.map letter ++ .E :: v)) =
        p ++ .t :: (List.replicate k Sym.t ++ .j :: (w.map letter ++ .E :: v)) := by
      simp [List.replicate_succ]
    rw [e] at hx hb
    have h1 := boundary_succ hx hb fun n t ↦ match_one (step_root_t hm) hno
    have e' : p ++ .t :: (List.replicate k Sym.t ++ .j :: (w.map letter ++ .E :: v)) =
        (p ++ [.t]) ++ (List.replicate k Sym.t ++ .j :: (w.map letter ++ .E :: v)) := by simp
    rw [e'] at hx h1
    exact ih (by omega) (fun i hi ↦ hw i (Nat.lt_succ_of_lt hi)) hx (by simpa using h1)

/-- A completely tokenizable input has no bad factor. -/
theorem not_complete_bad {u X v : List Sym} (hX : Bad δ s f X) :
    ¬ (aut δ s f).Complete (u ++ X ++ v) := by
  obtain ⟨w, hw, rfl⟩ := hX
  intro hx
  have e : u ++ badWord m w ++ v =
    u ++ .H :: (List.replicate m .t ++ .j :: (w.map letter ++ .E :: v)) := by
    simp [badWord]
  rw [e] at hx
  have hb := boundary_H hx
  have hno : ∀ n t, ¬ (aut δ s f).MatchFrom (.h ⟨0, Nat.succ_pos m⟩)
      (List.replicate m .t ++ .j :: (w.map letter ++ .E :: v)) n t := by
    have := (quiet_form (δ := δ) (s := s) (f := f) w).noMatch (r := .E :: v)
      fun n t ↦ noMatch_of_step rfl n t
    simpa using this
  have h1 := boundary_succ hx hb fun n t ↦ match_one (q1 := .h ⟨0, Nat.succ_pos m⟩) rfl hno
  have e' : u ++ .H :: (List.replicate m .t ++ .j :: (w.map letter ++ .E :: v)) =
      (u ++ [.H]) ++ (List.replicate m Sym.t ++ .j :: (w.map letter ++ .E :: v)) := by simp
  rw [e'] at hx h1
  exact not_boundary_col m (Nat.le_refl m) (fun i _ ↦ hw i) hx (by simpa using h1)

/-! ### An input without a bad factor that begins with `H` is completely tokenizable -/

/-- The states `c_i` and the states of `Q`. -/
def Mid : St Q m → Prop
  | .c _ => True
  | .q _ => True
  | _ => False

/-- A state `c_i` or a state of `Q` reads a symbol other than `E` only to a state `c_i` or a state
of `Q`, which does not accept. -/
theorem mid_step {st st' : St Q m} {x : Sym} (hst : Mid st) (hx : x ≠ .E)
    (h : (aut δ s f).step st x = some st') : Mid st' ∧ (aut δ s f).accept st' = none := by
  cases st <;> try exact absurd hst id
  · cases x <;> simp only [aut, reduceCtorEq, Option.some.injEq] at h
    · split at h
      · obtain rfl := Option.some.inj h
        exact ⟨trivial, by simp [aut]⟩
      · cases h
    · subst h
      exact ⟨trivial, rfl⟩
  · cases x <;> simp only [aut, reduceCtorEq, Option.some.injEq] at h
    · subst h
      exact ⟨trivial, rfl⟩
    · subst h
      exact ⟨trivial, rfl⟩
    · exact absurd rfl hx

omit [DecidableEq Q] in
/-- A state `c_i` or a state of `Q` is not the root. -/
theorem mid_ne_root {st : St Q m} (hst : Mid st) : st ≠ .root := by
  rintro rfl
  exact hst

/-- From a state `c_i` or a state of `Q`, no accepted word ends in a segment without `E`. -/
theorem noMatch_mid {y r : List Sym} (hH : Sym.H ∉ y) (hE : Sym.E ∉ y) (hr : Edge r) :
    ∀ {st : St Q m}, Mid st → ∀ n t, ¬ (aut δ s f).MatchFrom st (y ++ r) n t := by
  induction y with
  | nil => exact fun hst n t ↦ noMatch_edge (mid_ne_root hst) hr n t
  | cons x y ih =>
    intro st hst n t hm
    obtain ⟨st', h1, h2⟩ := matchFrom_cons.1 hm
    obtain ⟨hmid, hacc⟩ := mid_step hst (fun e ↦ hE (e ▸ List.mem_cons_self)) h1
    rcases h2 with ⟨-, ha⟩ | ⟨k, -, hk⟩
    · rw [hacc] at ha
      cases ha
    · exact ih (fun h ↦ hH (List.mem_cons_of_mem _ h))
        (fun h ↦ hE (List.mem_cons_of_mem _ h)) hmid k t hk

/-- A word without `H` and `E` before the end of a segment is scanned symbol by symbol. -/
theorem complete_free (hm : 0 < m) {y r : List Sym} (hH : Sym.H ∉ y) (hE : Sym.E ∉ y) (hr : Edge r)
    (hc : (aut δ s f).Complete r) : (aut δ s f).Complete (y ++ r) := by
  induction y with
  | nil => exact hc
  | cons x y ih =>
    have hH' : Sym.H ∉ y := fun h ↦ hH (List.mem_cons_of_mem _ h)
    have hE' : Sym.E ∉ y := fun h ↦ hE (List.mem_cons_of_mem _ h)
    have hT : (aut δ s f).LongestMatch (x :: (y ++ r)) 1 () ∨ x = .t ∨ x = .H ∨ x = .E := by
      cases x
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (longestMatch_one (q1 := .T) rfl rfl (noMatch_T _))
      · exact Or.inl (longestMatch_one (q1 := .T) rfl rfl (noMatch_T _))
      · exact Or.inl (longestMatch_one (q1 := .T) rfl rfl (noMatch_T _))
      · exact Or.inr (Or.inr (Or.inr rfl))
    rcases hT with hl | rfl | rfl | rfl
    · exact complete_of_longestMatch hl (ih hH' hE')
    · exact complete_of_longestMatch
        (longestMatch_one (step_root_t hm) (accept_c_zero hm)
          (noMatch_mid hH' hE' hr trivial)) (ih hH' hE')
    · exact absurd List.mem_cons_self hH
    · exact absurd List.mem_cons_self hE

/-- The rest of a segment `t^k j w E v` in which some `s_i` with `i ≤ k` is not led to `f` by `w` is
scanned: the symbols `t` singly down to the first such `i`, and the rest as one token. -/
theorem complete_col {w : List Bool} {v r : List Sym} (hv : Sym.H ∉ v) (hr : Edge r)
    (hc : (aut δ s f).Complete r) (k : ℕ) (hk : k ≤ m)
    (hex : ∃ i : Fin m, (i : ℕ) < k ∧ w.foldl δ (s i) ≠ f) :
    (aut δ s f).Complete (List.replicate k .t ++ .j :: (w.map letter ++ .E :: (v ++ r))) := by
  induction k with
  | zero =>
    obtain ⟨i, hi, -⟩ := hex
    exact absurd hi (Nat.not_lt_zero _)
  | succ k ih =>
    have hm : 0 < m := by omega
    have hkm : k < m := by omega
    have hq := quiet_col (δ := δ) (s := s) (f := f) hkm w
    rw [List.replicate_succ, List.cons_append]
    by_cases hf : w.foldl δ (s ⟨k, hkm⟩) = f
    · rw [hf] at hq
      have hno := hq.noMatch (r := .E :: (v ++ r)) fun n t ↦ noMatch_of_step step_f_E n t
      rw [List.append_assoc, List.cons_append] at hno
      refine complete_of_longestMatch (longestMatch_one (step_root_t hm) (accept_c_zero hm) hno) ?_
      refine ih (by omega) ?_
      obtain ⟨i, hi, hif⟩ := hex
      refine ⟨i, ?_, hif⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
      · exact h
      · exact absurd (by rw [← hf]; congr 2; exact Fin.ext h) hif
    · have hrun : (aut δ s f).run (aut δ s f).init
          (.t :: (List.replicate k .t ++ .j :: (w.map letter ++ .E :: v))) = some .Z := by
        refine (aut δ s f).run_cons_eq_some.2 ⟨_, step_root_t hm, ?_⟩
        have e : List.replicate k Sym.t ++ .j :: (w.map letter ++ .E :: v) =
            (List.replicate k Sym.t ++ .j :: w.map letter) ++ .E :: v := by simp
        rw [e]
        refine (aut δ s f).run_append_eq_some.2 ⟨_, hq.run, ?_⟩
        exact (aut δ s f).run_cons_eq_some.2 ⟨_, step_q_E _ hf, run_Z hv⟩
      have hl := longestMatch_word (r := r) (List.cons_ne_nil _ _) hrun rfl
        (noMatch_edge (by simp) hr)
      have e : (Sym.t :: (List.replicate k Sym.t ++ .j :: (w.map letter ++ .E :: v))) ++ r =
          .t :: (List.replicate k Sym.t ++ .j :: (w.map letter ++ .E :: (v ++ r))) := by simp
      rw [e] at hl
      refine complete_of_longestMatch hl ?_
      rw [← e, List.drop_left]
      exact hc

/-- The run from `g` over a word without `H`: it enters `Z`, or the word consists of letters, or it
consists of letters up to an `E`. -/
theorem form_g {y : List Sym} (hy : Sym.H ∉ y) :
    (aut δ s f).run (.g : St Q m) y = some .Z ∨ (∃ w : List Bool, y = w.map letter) ∨
      ∃ (w : List Bool) (v : List Sym), y = w.map letter ++ .E :: v := by
  induction y with
  | nil => exact Or.inr (Or.inl ⟨[], rfl⟩)
  | cons x y ih =>
    have hy' : Sym.H ∉ y := fun h ↦ hy (List.mem_cons_of_mem _ h)
    have hZ : ∀ {x : Sym}, (aut δ s f).step (.g : St Q m) x = some .Z →
        (aut δ s f).run (.g : St Q m) (x :: y) = some .Z := fun hx ↦
      (aut δ s f).run_cons_eq_some.2 ⟨_, hx, run_Z hy'⟩
    have hg : ∀ b : Bool, (aut δ s f).run (.g : St Q m) (letter b :: y) = some .Z ∨
        (∃ w : List Bool, letter b :: y = w.map letter) ∨
        ∃ (w : List Bool) (v : List Sym), letter b :: y = w.map letter ++ .E :: v := by
      intro b
      have hstep : (aut δ s f).step (.g : St Q m) (letter b) = some .g := by cases b <;> rfl
      rcases ih hy' with h | ⟨w, rfl⟩ | ⟨w, v, rfl⟩
      · exact Or.inl ((aut δ s f).run_cons_eq_some.2 ⟨_, hstep, h⟩)
      · exact Or.inr (Or.inl ⟨b :: w, rfl⟩)
      · exact Or.inr (Or.inr ⟨b :: w, v, rfl⟩)
    cases x
    · exact absurd List.mem_cons_self hy
    · exact Or.inl (hZ rfl)
    · exact Or.inl (hZ rfl)
    · exact hg false
    · exact hg true
    · exact Or.inr (Or.inr ⟨[], y, rfl⟩)

/-- The run from `h_i` over a word without `H`: it enters `Z`, or the word is a prefix of a word of
the form `t^(m-i) j w`, or it begins with a word of the form `t^(m-i) j w E`. -/
theorem form_h {y : List Sym} (hy : Sym.H ∉ y) : ∀ (i : ℕ) (hi : i ≤ m),
    (aut δ s f).run (.h ⟨i, Nat.lt_succ_of_le hi⟩ : St Q m) y = some .Z ∨
      (∃ k, i + k ≤ m ∧ y = List.replicate k .t) ∨
      (∃ w : List Bool, y = List.replicate (m - i) .t ++ .j :: w.map letter) ∨
      ∃ (w : List Bool) (v : List Sym), y =
        List.replicate (m - i) .t ++ .j :: (w.map letter ++ .E :: v) := by
  induction y with
  | nil => exact fun i hi ↦ Or.inr (Or.inl ⟨0, hi, rfl⟩)
  | cons x y ih =>
    intro i hi
    have hy' : Sym.H ∉ y := fun h ↦ hy (List.mem_cons_of_mem _ h)
    have hZ : ∀ {x : Sym}, (aut δ s f).step (.h ⟨i, Nat.lt_succ_of_le hi⟩ : St Q m) x = some .Z →
        (aut δ s f).run (.h ⟨i, Nat.lt_succ_of_le hi⟩ : St Q m) (x :: y) = some .Z := fun hx ↦
      (aut δ s f).run_cons_eq_some.2 ⟨_, hx, run_Z hy'⟩
    cases x
    · exact absurd List.mem_cons_self hy
    · by_cases him : i < m
      · have hstep : (aut δ s f).step (.h ⟨i, Nat.lt_succ_of_le hi⟩ : St Q m) .t =
            some (.h ⟨i + 1, Nat.lt_succ_of_le him⟩) := by
          simp only [aut, him, ↓reduceDIte]
        have e : m - i = (m - (i + 1)) + 1 := by omega
        rcases ih hy' (i + 1) him with h | ⟨k, hk, rfl⟩ | ⟨w, rfl⟩ | ⟨w, v, rfl⟩
        · exact Or.inl ((aut δ s f).run_cons_eq_some.2 ⟨_, hstep, h⟩)
        · exact Or.inr (Or.inl ⟨k + 1, by omega, rfl⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨w, by rw [e, List.replicate_succ, List.cons_append]⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨w, v, by rw [e, List.replicate_succ, List.cons_append]⟩))
      · exact Or.inl (hZ (by simp only [aut, him, ↓reduceDIte]))
    · by_cases him : i < m
      · exact Or.inl (hZ (by simp only [aut, him, ↓reduceIte]))
      · have hstep : (aut δ s f).step (.h ⟨i, Nat.lt_succ_of_le hi⟩ : St Q m) .j = some .g := by
          simp only [aut, him, ↓reduceIte]
        have e : m - i = 0 := by omega
        rcases form_g (δ := δ) (s := s) (f := f) hy' with h | ⟨w, rfl⟩ | ⟨w, v, rfl⟩
        · exact Or.inl ((aut δ s f).run_cons_eq_some.2 ⟨_, hstep, h⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨w, by rw [e]; rfl⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨w, v, by rw [e]; rfl⟩))
    · exact Or.inl (hZ rfl)
    · exact Or.inl (hZ rfl)
    · exact Or.inl (hZ rfl)

/-- A segment that does not begin with a bad word, followed by a completely tokenizable rest, is
completely tokenizable. -/
theorem complete_segment (hm : 0 < m) {y r : List Sym} (hy : Sym.H ∉ y) (hr : Edge r)
    (hc : (aut δ s f).Complete r)
    (hgood : ∀ (w : List Bool) (v : List Sym), y =
    List.replicate m .t ++ .j :: (w.map letter ++ .E :: v) →
      ¬ Sends δ s f w) :
    (aut δ s f).Complete (.H :: (y ++ r)) := by
  have hstep : (aut δ s f).step (aut δ s f).init .H = some (.h ⟨0, Nat.succ_pos m⟩) := rfl
  have hacc : (aut δ s f).accept (.h ⟨0, Nat.succ_pos m⟩ : St Q m) = some () := rfl
  rcases form_h (δ := δ) (s := s) (f := f) hy 0 (Nat.zero_le m) with h |
    ⟨k, hk, rfl⟩ | ⟨w, rfl⟩ | ⟨w, v, rfl⟩
  · have hl := longestMatch_word (A := aut δ s f) (p := .H :: y) (r := r) (List.cons_ne_nil _ _)
      ((aut δ s f).run_cons_eq_some.2 ⟨_, hstep, h⟩) rfl (noMatch_edge (by simp) hr)
    have hl' : (aut δ s f).Complete ((.H :: y) ++ r) :=
      complete_of_longestMatch hl (by rw [List.drop_left]; exact hc)
    exact hl'
  · have hno :=
      (quiet_h (δ := δ) (s := s) (f := f) k 0 k (Nat.zero_add k) (by omega)).noMatch (r := r)
      (noMatch_edge (by simp) hr)
    exact complete_of_longestMatch (longestMatch_one hstep hacc hno)
      (complete_free hm hy (by simp) hr hc)
  · have hno :=
      (quiet_form (δ := δ) (s := s) (f := f) w).noMatch (r := r) (noMatch_edge (by simp) hr)
    exact complete_of_longestMatch (longestMatch_one hstep hacc hno)
      (complete_free hm hy (by simp [letter_ne_E]) hr hc)
  · have hno := (quiet_form (δ := δ) (s := s) (f := f) w).noMatch (r := .E :: (v ++ r))
      fun n t ↦ noMatch_of_step rfl n t
    have e : List.replicate m Sym.t ++ .j :: w.map letter ++ .E :: (v ++ r) =
        List.replicate m Sym.t ++ .j :: (w.map letter ++ .E :: v) ++ r := by simp
    rw [e] at hno
    refine complete_of_longestMatch (longestMatch_one hstep hacc hno) ?_
    have hv : Sym.H ∉ v := fun h ↦ hy (by simp [h])
    have hex : ∃ i : Fin m, (i : ℕ) < m ∧ w.foldl δ (s i) ≠ f := by
      by_contra hne
      exact hgood w v rfl fun i ↦ by
        by_contra hi
        exact hne ⟨i, i.2, hi⟩
    have := complete_col (δ := δ) (s := s) (f := f) (w := w) hv hr hc m (Nat.le_refl m) hex
    simpa using this

/-- Every word is a part without `H` followed by nothing or by a word that begins with `H`. -/
theorem exists_segment (x : List Sym) : ∃ y r, x = y ++ r ∧ Sym.H ∉ y ∧ Edge r := by
  induction x with
  | nil => exact ⟨[], [], rfl, by simp, Or.inl rfl⟩
  | cons x₀ x ih =>
    by_cases ha : x₀ = .H
    · exact ⟨[], x₀ :: x, rfl, by simp, Or.inr ⟨x, by rw [ha]⟩⟩
    · obtain ⟨y, r, rfl, hy, hr⟩ := ih
      exact ⟨x₀ :: y, r, rfl, by simpa using ⟨fun h ↦ ha h.symm, hy⟩, hr⟩

omit [DecidableEq Q] in
/-- A factor of a word without a bad factor has no bad factor. -/
theorem NoBad.of_append {u x v : List Sym} (h : NoBad δ s f (u ++ x ++ v)) : NoBad δ s f x := by
  rintro u' X v' rfl
  exact h (u ++ u') X (v' ++ v) (by simp)

/-- An input that is empty or begins with `H` and has no bad factor is completely tokenizable. -/
theorem complete_of_noBad (hm : 0 < m) :
    ∀ {x : List Sym}, Edge x → NoBad δ s f x → (aut δ s f).Complete x := by
  intro x
  induction hn : x.length using Nat.strongRecOn generalizing x with
  | ind n ih =>
    rintro (rfl | ⟨x', rfl⟩) hx
    · rfl
    · obtain ⟨y, r, rfl, hy, hr⟩ := exists_segment x'
      have hc : (aut δ s f).Complete r :=
        ih r.length (by rw [← hn]; simp) rfl hr
          (NoBad.of_append (u := .H :: y) (v := []) (by simpa using hx))
      refine complete_segment hm hy hr hc ?_
      rintro w v rfl hw
      exact hx [] (badWord m w) (v ++ r) (by simp [badWord]) ⟨w, hw, rfl⟩

/-! ### The words that occur -/

/-- For a word `x` without a bad factor the input `H E x` is completely tokenizable. -/
theorem complete_HE (hm : 0 < m) {x : List Sym} (hx : NoBad δ s f x) :
    (aut δ s f).Complete (.H :: .E :: x) := by
  have hE : (aut δ s f).Complete (.H :: ([.E] ++ ([] : List Sym))) :=
    complete_segment hm (by simp) (Or.inl rfl) rfl fun w v h ↦ by
      cases m with
      | zero => exact absurd hm (Nat.lt_irrefl 0)
      | succ m => simp [List.replicate_succ] at h
  obtain ⟨y, r, rfl, hy, hr⟩ := exists_segment x
  have hc : (aut δ s f).Complete r :=
    complete_of_noBad hm hr (NoBad.of_append (u := y) (v := []) (by simpa using hx))
  refine complete_segment (y := .E :: y) hm (by simpa using hy) hr hc ?_
  intro w v h
  cases m with
  | zero => exact absurd hm (Nat.lt_irrefl 0)
  | succ m => simp [List.replicate_succ] at h

/-- A word over the six symbols occurs in a completely tokenizable input exactly when it has no bad
factor. -/
theorem occurs_iff (hm : 0 < m) {x : List Sym} : (aut δ s f).Occurs x ↔ NoBad δ s f x := by
  constructor
  · rintro ⟨u, v, hc⟩ u' X v' rfl hX
    exact not_complete_bad (u := u ++ u') (v := v' ++ v) hX (by simpa using hc)
  · intro hx
    exact ⟨[.H, .E], [], by simpa using complete_HE hm hx⟩

omit [DecidableEq Q] in
/-- A word shorter than every bad word has no bad factor. -/
theorem noBad_of_length_lt {x : List Sym} {d : ℕ} (hd : ∀ w, Sends δ s f w → d ≤ w.length)
    (hx : x.length < m + d + 3) : NoBad δ s f x := by
  rintro u X v rfl ⟨w, hw, rfl⟩
  have := hd w hw
  simp only [List.length_append, length_badWord] at hx
  omega

/-- When no word leads every `s_i` to `f`, every word occurs. -/
theorem occurs_of_not_sends (hm : 0 < m) (hno : ∀ w, ¬ Sends δ s f w) (x : List Sym) :
    (aut δ s f).Occurs x :=
  (occurs_iff hm).2 fun _ _ _ _ ⟨w, hw, _⟩ ↦ hno w hw

/-- With `z` a shortest word that leads every `s_i` to `f`: the word `H t^m j z E` is bad and has
`m + |z| + 3` symbols, it does not occur, and every word of fewer symbols occurs. -/
theorem shortest_bad (hm : 0 < m) {z : List Bool} (hz : Sends δ s f z)
    (hmin : ∀ w, Sends δ s f w → z.length ≤ w.length) :
    Bad δ s f (badWord m z) ∧ (badWord m z).length = m + z.length + 3 ∧
      ¬ (aut δ s f).Occurs (badWord m z) ∧
      ∀ x : List Sym, x.length < m + z.length + 3 → (aut δ s f).Occurs x :=
  ⟨⟨z, hz, rfl⟩, length_badWord m z,
    fun h ↦ (occurs_iff hm).1 h [] (badWord m z) [] (by simp) ⟨z, hz, rfl⟩,
    fun _ hx ↦ (occurs_iff hm).2 (noBad_of_length_lt hmin hx)⟩

end Plain

end SplitWindows
