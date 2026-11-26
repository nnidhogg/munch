module

public import Mathlib.Data.List.TakeWhile
public import Mathlib.Data.ZMod.Basic
public import SplitPoints.Exponential

/-!
# Proposition 6, the bound over five symbols

Proposition 6 of Section 5: a larger lower bound over five symbols.

The proof in the paper follows the paths of the emitted tokens. Here that bookkeeping is one
deterministic machine, defined for every token automaton: after a word `x` it holds the states in
which the paths from the token starts of `x` and from its committed offset stand at `|x|`, in order,
and whether `x` is completely tokenizable. Reading a symbol extends the first path that reaches an
accepting state and drops the later ones, which is the first fact of the paper's proof. The facts
about the five-symbol automaton are then statements about this machine.
-/

@[expose] public section

namespace SplitPoints

universe u v w

/-! ### The paths of a scan, for every token automaton -/

namespace Automaton

variable {α : Type u} {σ : Type v} {τ : Type w} (A : Automaton α σ τ)

/-- One symbol read by the paths `Q`, listed in the order of their starts: the first path that
reaches an accepting state becomes the last token and a path from the new committed offset is
opened; paths without a transition end. The flag tells whether some path reached an accepting state.
-/
def upd (c : α) : List σ → List σ × Bool
  | [] => ([], false)
  | q :: Q =>
    match A.step q c with
    | none => upd c Q
    | some q' => if (A.accept q').isSome then ([q', A.init], true) else
      (q' :: (upd c Q).1, (upd c Q).2)

/-- One symbol read by a list of paths with its flag. -/
def ustep (P : List σ × Bool) (c : α) : List σ × Bool := A.upd c P.1

/-- A word read by a list of paths with its flag. -/
def urun (P : List σ × Bool) (z : List α) : List σ × Bool := z.foldl A.ustep P

/-- The paths of the scan of `x` at `|x|`, computed symbol by symbol, and whether the last symbol
ended a token. -/
def prof (x : List α) : List σ × Bool := A.urun ([A.init], true) x

/-- The states at `|x|` of the paths from the token starts of `x` and from the offset its scan halts
or ends at, read off the scan. -/
def pathsAux : List α → List ℕ → List σ
  | x, [] => (A.run A.init x).toList
  | x, n :: ns => (A.run A.init x).toList ++ pathsAux (x.drop n) ns

/-- The states at `|x|` of the paths of the scan of `x`. -/
def paths (x : List α) : List σ := A.pathsAux x ((A.tok x).map Prod.snd)

variable {A}

/-- A first path without a transition on `c` ends: reading `c` from `q :: Q` is reading it from
`Q`. -/
theorem upd_cons_none {c : α} {q : σ} (Q : List σ) (h : A.step q c = none) :
    A.upd c (q :: Q) = A.upd c Q := by
  simp [upd, h]

/-- A first path that `c` leads to an accepting state `q'` becomes the last token: reading `c` from
`q :: Q` gives the paths `q'` and `q₀` with the flag set. -/
theorem upd_cons_accept {c : α} {q q' : σ} {t : τ} (Q : List σ) (h : A.step q c = some q')
    (ha : A.accept q' = some t) : A.upd c (q :: Q) = ([q', A.init], true) := by
  simp [upd, h, ha]

/-- A first path that `c` leads to a state `q'` that does not accept is led on to `q'`, ahead of the
paths and the flag that reading `c` from `Q` gives. -/
theorem upd_cons_reject {c : α} {q q' : σ} (Q : List σ) (h : A.step q c = some q')
    (ha : A.accept q' = none) :
    A.upd c (q :: Q) = (q' :: (A.upd c Q).1, (A.upd c Q).2) := by
  simp [upd, h, ha]

/-- Every path after a symbol continues a path before it or is the newly opened one. -/
theorem mem_upd {c : α} {Q : List σ} {e : σ} (h : e ∈ (A.upd c Q).1) :
    (∃ q ∈ Q, A.step q c = some e) ∨ e = A.init := by
  induction Q with
  | nil => simp [upd] at h
  | cons q Q ih =>
    cases hs : A.step q c with
    | none =>
      rw [upd_cons_none Q hs] at h
      rcases ih h with ⟨q₁, hq₁, h₁⟩ | h₁
      · exact Or.inl ⟨q₁, List.mem_cons_of_mem _ hq₁, h₁⟩
      · exact Or.inr h₁
    | some q' =>
      cases ha : A.accept q' with
      | none =>
        rw [upd_cons_reject Q hs ha] at h
        rcases List.mem_cons.1 h with rfl | h
        · exact Or.inl ⟨q, List.mem_cons_self, hs⟩
        · rcases ih h with ⟨q₁, hq₁, h₁⟩ | h₁
          · exact Or.inl ⟨q₁, List.mem_cons_of_mem _ hq₁, h₁⟩
          · exact Or.inr h₁
      | some t =>
        rw [upd_cons_accept Q hs ha] at h
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl
        · exact Or.inl ⟨q, List.mem_cons_self, hs⟩
        · exact Or.inr rfl

/-- When the flag is set, a path stands in an accepting state. -/
theorem exists_accept_of_upd {c : α} {Q : List σ} (h : (A.upd c Q).2 = true) :
    ∃ e ∈ (A.upd c Q).1, ∃ t, A.accept e = some t := by
  induction Q with
  | nil => simp [upd] at h
  | cons q Q ih =>
    cases hs : A.step q c with
    | none =>
      rw [upd_cons_none Q hs] at h ⊢
      exact ih h
    | some q' =>
      cases ha : A.accept q' with
      | none =>
        rw [upd_cons_reject Q hs ha] at h ⊢
        obtain ⟨e, he, t, ht⟩ := ih h
        exact ⟨e, List.mem_cons_of_mem _ he, t, ht⟩
      | some t =>
        rw [upd_cons_accept Q hs ha]
        exact ⟨q', List.mem_cons_self, t, ha⟩

/-- The empty word leaves a list of paths and its flag as they are. -/
theorem urun_nil (P : List σ × Bool) : A.urun P [] = P := rfl

/-- Reading `c :: z` reads `c` and then `z`. -/
theorem urun_cons (P : List σ × Bool) (c : α) (z : List α) :
    A.urun P (c :: z) = A.urun (A.ustep P c) z := rfl

/-- Reading `y ++ z` reads `y` and then `z`. -/
theorem urun_append (P : List σ × Bool) (y z : List α) :
    A.urun P (y ++ z) = A.urun (A.urun P y) z :=
  List.foldl_append

/-- Reading `z ++ [c]` reads `z` and then `c`. -/
theorem urun_concat (P : List σ × Bool) (z : List α) (c : α) :
    A.urun P (z ++ [c]) = A.ustep (A.urun P z) c := by
  rw [urun_append]
  rfl

/-- The machine run on `x ++ z` is the machine run on `x` continued on `z`. -/
theorem prof_append (x z : List α) : A.prof (x ++ z) = A.urun (A.prof x) z := urun_append _ x z

/-- After a nonempty word, a set flag comes with a path in an accepting state. -/
theorem exists_accept_of_urun {P : List σ × Bool} {z : List α} (hz : z ≠ [])
    (h : (A.urun P z).2 = true) :
    ∃ e ∈ (A.urun P z).1, ∃ t, A.accept e = some t := by
  rcases List.eq_nil_or_concat z with rfl | ⟨z', c, rfl⟩
  · exact absurd rfl hz
  · rw [List.concat_eq_append, urun_concat] at h ⊢
    exact exists_accept_of_upd h

/-- The first path is never dropped. -/
theorem urun_head {z : List α} {q e : σ} (h : A.run q z = some e) (Q : List σ) (f : Bool) :
    ∃ Q' f', A.urun (q :: Q, f) z = (e :: Q', f') := by
  induction z generalizing q Q f with
  | nil =>
    cases h
    exact ⟨Q, f, rfl⟩
  | cons c z ih =>
    obtain ⟨q₁, hs, hr⟩ := A.run_cons_eq_some.1 h
    rw [urun_cons]
    cases ha : A.accept q₁ with
    | none =>
      rw [ustep, upd_cons_reject Q hs ha]
      exact ih hr _ _
    | some t =>
      rw [ustep, upd_cons_accept Q hs ha]
      exact ih hr _ _

/-- If a nonempty word leads the first path to an accepting state, the flag is set after it. -/
theorem urun_of_head_accept {z : List α} {q e : σ} {t : τ} (hz : z ≠ []) (h : A.run q z = some e)
    (ha : A.accept e = some t) (Q : List σ) (f : Bool) :
    A.urun (q :: Q, f) z = ([e, A.init], true) := by
  rcases List.eq_nil_or_concat z with rfl | ⟨z', c, rfl⟩
  · exact absurd rfl hz
  · rw [List.concat_eq_append] at h ⊢
    obtain ⟨q₁, hz', hc⟩ := A.run_append_eq_some.1 h
    obtain ⟨r, hs, hr⟩ := A.run_cons_eq_some.1 hc
    cases hr
    obtain ⟨Q', f', hu⟩ := urun_head hz' Q f
    rw [urun_concat, hu, ustep, upd_cons_accept Q' hs ha]

/-- The run on `x ++ [c]` is the run on `x` followed by the transition on `c`. -/
theorem run_concat (q : σ) (x : List α) (c : α) :
    A.run q (x ++ [c]) = (A.run q x).bind fun r ↦ A.step r c := by
  rw [run_append]
  congr 1
  funext r
  rw [run_cons]
  cases A.step r c <;> rfl

/-- When the scan of `x` emits no token, its only path is the run from `q₀` on `x`, if that is
defined. -/
theorem paths_of_tok_nil {x : List α} (h : A.tok x = []) : A.paths x = (A.run A.init x).toList := by
  simp [paths, h, pathsAux]

/-- When the longest match at the start of `x` has length `n`, the paths of the scan of `x` are the
run from `q₀` on `x`, if defined, followed by the paths of the scan of `x` with its first `n`
symbols dropped. -/
theorem paths_of_longestMatch {x : List α} {n : ℕ} {t : τ} (hl : A.LongestMatch x n t) :
    A.paths x = (A.run A.init x).toList ++ A.paths (x.drop n) := by
  simp [paths, tok_of_longestMatch hl, pathsAux]

/-- The scan of the empty word has the single path in `q₀`. -/
theorem paths_nil : A.paths ([] : List α) = [A.init] := by
  rw [paths_of_tok_nil tok_nil]
  rfl

/-- A symbol that leads the path from the start to an accepting state makes the whole word one
token. -/
theorem longestMatch_concat_of_accept {x : List α} {c : α} {q' : σ} {t : τ}
    (h : A.run A.init (x ++ [c]) = some q') (ha : A.accept q' = some t) :
    A.LongestMatch (x ++ [c]) (x.length + 1) t :=
  ⟨⟨Nat.succ_pos _, by simp, q',
    by rw [show x.length + 1 = (x ++ [c]).length by simp, List.take_length]; exact h, ha⟩,
    fun m _ hm ↦ by simpa using hm.le_length⟩

/-- The matches of `x c` are those of `x` unless `c` leads the path from the start to an accepting
state. -/
theorem match_of_concat {x : List α} {c : α}
    (hna : ∀ q', A.run A.init (x ++ [c]) = some q' → A.accept q' = none) {n : ℕ} {t : τ}
    (hm : A.Match (x ++ [c]) n t) :
    A.Match x n t := by
  have hle := hm.le_length
  rw [List.length_append, List.length_singleton] at hle
  rcases Nat.lt_or_ge x.length n with hlt | hge
  · obtain ⟨_, _, qa, hr, hacc⟩ := hm
    have hn : n = (x ++ [c]).length := by simp; omega
    rw [hn, List.take_length] at hr
    rw [hna qa hr] at hacc
    cases hacc
  · exact hm.to_prefix (List.prefix_append x [c]) hge

/-- The paths of the scan of `x` begin with the run from `q₀` on `x`, if that is defined. -/
theorem paths_head (x : List α) : ∃ rest, A.paths x = (A.run A.init x).toList ++ rest := by
  rcases A.tok_cases x with ⟨htok, _⟩ | ⟨n, t, hl, _⟩
  · exact ⟨[], by rw [paths_of_tok_nil htok, List.append_nil]⟩
  · exact ⟨_, paths_of_longestMatch hl⟩

/-- When the run from `q₀` on `x c` ends in an accepting state, reading `c` from the paths of `x`
gives the paths of `x c`, with the flag set exactly when `x c` is completely tokenizable. -/
theorem upd_paths_of_accept {x : List α} {c : α} {q' : σ} {t : τ}
    (hr : A.run A.init (x ++ [c]) = some q') (ha : A.accept q' = some t) :
    (A.upd c (A.paths x)).1 = A.paths (x ++ [c]) ∧
      ((A.upd c (A.paths x)).2 = true ↔ A.Complete (x ++ [c])) := by
  have hl := longestMatch_concat_of_accept hr ha
  have hlen : x.length + 1 = (x ++ [c]).length := by simp
  have hp : A.paths (x ++ [c]) = [q', A.init] := by
    rw [paths_of_longestMatch hl, hr, hlen, List.drop_length, paths_nil]
    rfl
  have hc : A.Complete (x ++ [c]) := by
    rw [Complete, con_of_longestMatch hl, hlen, List.drop_length]
    simp [con]
  rw [run_concat] at hr
  obtain ⟨q, hq, hs⟩ := Option.bind_eq_some_iff.1 hr
  obtain ⟨rest, hrest⟩ := paths_head (A := A) x
  rw [hrest, hq, Option.toList_some, List.singleton_append, upd_cons_accept rest hs ha, hp]
  exact ⟨rfl, iff_of_true rfl hc⟩

/-- When the run from `q₀` on `x c` does not end in an accepting state, reading `c` from that run on
`x`, if defined, followed by `rest` gives the run on `x c`, if defined, ahead of the paths and the
flag that reading `c` from `rest` gives. -/
theorem upd_toList_of_reject {x : List α} {c : α}
    (hna : ∀ q', A.run A.init (x ++ [c]) = some q' → A.accept q' = none) (rest : List σ) :
    A.upd c ((A.run A.init x).toList ++ rest) =
      ((A.run A.init (x ++ [c])).toList ++ (A.upd c rest).1, (A.upd c rest).2) := by
  have hrc := run_concat (A := A) A.init x c
  cases hq : A.run A.init x with
  | none =>
    rw [hq] at hrc
    rw [hrc]
    rfl
  | some q =>
    rw [hq] at hrc
    cases hs : A.step q c with
    | none =>
      rw [hrc]
      simp [upd_cons_none _ hs, hs]
    | some q' =>
      have hr : A.run A.init (x ++ [c]) = some q' := by rw [hrc]; simpa using hs
      rw [hr]
      simp [upd_cons_reject _ hs (hna q' hr)]

/-- The machine computes the paths: reading `c` from the paths of `x` gives the paths of `x c`, and
the flag tells whether `x c` is completely tokenizable. -/
theorem upd_paths (x : List α) (c : α) :
    (A.upd c (A.paths x)).1 = A.paths (x ++ [c]) ∧
      ((A.upd c (A.paths x)).2 = true ↔ A.Complete (x ++ [c])) := by
  induction x using tok_induction (A := A) with
  | halt x hno htok =>
    by_cases hacc : ∃ q' t, A.run A.init (x ++ [c]) = some q' ∧ A.accept q' = some t
    · obtain ⟨q', t, hr, ha⟩ := hacc
      exact upd_paths_of_accept hr ha
    · have hna : ∀ q', A.run A.init (x ++ [c]) = some q' → A.accept q' = none := by
        intro q' hq'
        cases ha : A.accept q' with
        | none => rfl
        | some t => exact absurd ⟨q', t, hq', ha⟩ hacc
      have htok' : A.tok (x ++ [c]) = [] := tok_of_no_match fun n t hm ↦
        hno n t (match_of_concat hna hm)
      have h := upd_toList_of_reject hna []
      rw [List.append_nil] at h
      rw [paths_of_tok_nil htok, paths_of_tok_nil htok', h]
      refine ⟨by simp [upd], iff_of_false (by simp [upd]) ?_⟩
      rw [Complete, con_of_tok_nil htok']
      simp
  | emit x n t hl _ ih =>
    by_cases hacc : ∃ q' t, A.run A.init (x ++ [c]) = some q' ∧ A.accept q' = some t
    · obtain ⟨q', t, hr, ha⟩ := hacc
      exact upd_paths_of_accept hr ha
    · have hna : ∀ q', A.run A.init (x ++ [c]) = some q' → A.accept q' = none := by
        intro q' hq'
        cases ha : A.accept q' with
        | none => rfl
        | some t => exact absurd ⟨q', t, hq', ha⟩ hacc
      have hn := hl.1.le_length
      have hl' : A.LongestMatch (x ++ [c]) n t :=
        ⟨hl.1.of_prefix (List.prefix_append x [c]), fun m' t' hm' ↦
          hl.2 m' t' (match_of_concat hna hm')⟩
      have hdrop : (x ++ [c]).drop n = x.drop n ++ [c] := List.drop_append_of_le_length hn
      rw [paths_of_longestMatch hl, paths_of_longestMatch hl',
        upd_toList_of_reject hna, hdrop, ih.1]
      refine ⟨rfl, ih.2.trans ?_⟩
      rw [Complete, Complete, con_of_longestMatch hl', hdrop,
        List.length_append, List.length_append,
        List.length_drop]
      omega

/-- The machine run on `x` holds the paths of the scan of `x` and tells whether `x` is completely
tokenizable. -/
theorem prof_spec (x : List α) :
    (A.prof x).1 = A.paths x ∧ ((A.prof x).2 = true ↔ A.Complete x) := by
  induction x using List.reverseRecOn with
  | nil => exact ⟨paths_nil.symm, iff_of_true rfl (by simp [Complete, con])⟩
  | append_singleton x c ih =>
    rw [prof, urun_concat, ← prof, ustep, ih.1]
    exact upd_paths x c

/-- A word is completely tokenizable exactly when the machine ends with its flag set. -/
theorem complete_iff_prof (x : List α) : A.Complete x ↔ (A.prof x).2 = true := (prof_spec x).2.symm

end Automaton

/-! ### The token automata -/

namespace Five

open Automaton

/-- The five symbols `r`, `c`, `d`, `m` and `!`. -/
inductive Sym5
  | r | c | d | m | bang
  deriving DecidableEq

/-- The five symbols form a finite type. -/
instance : Fintype Sym5 := ⟨{.r, .c, .d, .m, .bang}, fun x ↦ by cases x <;> simp⟩

/-- There are five symbols. -/
theorem card_sym5 : Fintype.card Sym5 = 5 := rfl

/-- The states `g` and `p₀, …, p_{N-1}` for `N = k + 2`, the indices read modulo `N`. -/
inductive St (k : ℕ)
  | g
  | p (j : ZMod (k + 2))
  deriving DecidableEq

/-- The states are one more than the indices. -/
def stEquiv (k : ℕ) : St k ≃ Option (ZMod (k + 2)) where
  toFun
    | .p j => some j
    | .g => none
  invFun
    | some j => .p j
    | none => .g
  left_inv q := by cases q <;> rfl
  right_inv o := by cases o <;> rfl

/-- The states of the token automaton form a finite type. -/
instance (k : ℕ) : Fintype (St k) := Fintype.ofEquiv _ (stEquiv k).symm

/-- The token automaton has `n = k + 3` states. -/
theorem card_st (k : ℕ) : Fintype.card (St k) = k + 3 := by
  rw [Fintype.card_congr (stEquiv k)]
  simp [ZMod.card]

/-- The token automaton of Proposition 6, with `n = k + 3` states. The symbol `r` rotates the `p_j`
and fixes `g`; `c` leads `p₀` to `g`, `g` to `p₁` and `p₁` to `p₀`, and `d` leads each of the three
back; `m` leads `p₀` and `g` to `g`; `!` leads `g` to `p₀` and has no transition from `p₀`; each of
`c`, `d`, `m` and `!` fixes the other states. The initial state is `p₀` and `g` is the only
accepting state. -/
def wheel (k : ℕ) : Automaton Sym5 (St k) Unit where
  init := .p 0
  step
    | .g, .r => some .g
    | .p a, .r => some (.p (a + 1))
    | .g, .c => some (.p 1)
    | .p a, .c => some (if a = 0 then .g else if a = 1 then .p 0 else .p a)
    | .g, .d => some (.p 0)
    | .p a, .d => some (if a = 0 then .p 1 else if a = 1 then .g else .p a)
    | .g, .m => some .g
    | .p a, .m => some (if a = 0 then .g else .p a)
    | .g, .bang => some (.p 0)
    | .p a, .bang => if a = 0 then none else some (.p a)
  accept
    | .g => some ()
    | .p _ => none

variable {k : ℕ}

/-- The indices `1` and `0` modulo `k + 2` differ. -/
theorem one_ne_zero' : (1 : ZMod (k + 2)) ≠ 0 := by
  have : Fact (1 < k + 2) := ⟨by omega⟩
  exact one_ne_zero

/-- Where `c` leads the index of a state `p_j` other than `p₀`. -/
def cmap (a : ZMod (k + 2)) : ZMod (k + 2) := if a = 1 then 0 else a

/-- Where `d` leads the index of a state `p_j` other than `p₁`. -/
def dmap (a : ZMod (k + 2)) : ZMod (k + 2) := if a = 0 then 1 else a

/-- For `a ≠ 0`, `dmap (cmap a) = a`. -/
theorem dmap_cmap {a : ZMod (k + 2)} (h : a ≠ 0) : dmap (cmap a) = a := by
  unfold dmap cmap
  by_cases h1 : a = 1
  · simp [h1]
  · simp [h1, h]

/-- The index `cmap a` is never `1`. -/
theorem cmap_ne_one (a : ZMod (k + 2)) : cmap a ≠ 1 := by
  unfold cmap
  by_cases h1 : a = 1
  · simpa [h1] using (one_ne_zero' (k := k)).symm
  · simp [h1]

/-- The symbol `c` leads `p₀` to `g`. -/
theorem step_p_c_zero : (wheel k).step (.p 0) .c = some .g := by simp [wheel]

/-- For `a ≠ 0` the symbol `c` leads `p_a` to `p_{cmap a}`. -/
theorem step_p_c_ne {a : ZMod (k + 2)} (h : a ≠ 0) :
    (wheel k).step (.p a) .c = some (.p (cmap a)) := by
  unfold cmap
  by_cases h1 : a = 1
  · simp [wheel, h1, one_ne_zero']
  · simp [wheel, h, h1]

/-- The symbol `d` leads `p₁` to `g`. -/
theorem step_p_d_one : (wheel k).step (.p 1) .d = some .g := by simp [wheel, one_ne_zero']

/-- For `a ≠ 1` the symbol `d` leads `p_a` to `p_{dmap a}`. -/
theorem step_p_d_ne {a : ZMod (k + 2)} (h : a ≠ 1) :
    (wheel k).step (.p a) .d = some (.p (dmap a)) := by
  unfold dmap
  by_cases h0 : a = 0 <;> simp [wheel, h, h0]

/-- The symbol `m` leads `p₀` to `g`. -/
theorem step_p_m_zero : (wheel k).step (.p 0) .m = some .g := by simp [wheel]

/-- For `a ≠ 0` the symbol `m` fixes `p_a`. -/
theorem step_p_m_ne {a : ZMod (k + 2)} (h : a ≠ 0) : (wheel k).step (.p a) .m = some (.p a) := by
  simp [wheel, h]

/-- The symbol `!` has no transition from `p₀`. -/
theorem step_p_bang_zero : (wheel k).step (.p 0) .bang = none := by simp [wheel]

/-- For `a ≠ 0` the symbol `!` fixes `p_a`. -/
theorem step_p_bang_ne {a : ZMod (k + 2)} (h : a ≠ 0) :
    (wheel k).step (.p a) .bang = some (.p a) := by
  simp [wheel, h]

/-- The word `r^n` leads `p_a` to `p_{a + n}`. -/
theorem run_p_rs (a : ZMod (k + 2)) (n : ℕ) :
    (wheel k).run (.p a) (List.replicate n .r) = some (.p (a + n)) := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, run_cons,
      show (wheel k).step (.p a) .r = some (.p (a + 1)) from rfl, Option.bind_some,
      ih]
    congr 2
    push_cast
    rw [add_assoc, add_comm (1 : ZMod (k + 2))]

/-- All `n` states are live. -/
theorem live_wheel (q : St k) : (wheel k).Live q := by
  have hg : (wheel k).CoAcc .g := Accepting.coAcc ⟨(), rfl⟩
  have h0 : (wheel k).CoAcc (.p 0) := CoAcc.of_step step_p_c_zero hg
  cases q with
  | g => exact ⟨⟨[.c], by simp [run_cons, wheel]⟩, hg⟩
  | p a =>
    refine ⟨⟨List.replicate a.val .r, ?_⟩, CoAcc.of_run (run_p_rs a (-a).val) ?_⟩
    · rw [show (wheel k).init = .p 0 from rfl, run_p_rs, ZMod.natCast_zmod_val, zero_add]
    · rw [ZMod.natCast_zmod_val, add_neg_cancel]
      exact h0

/-! ### The machine on the five-symbol automaton -/

/-- The paths after a completely tokenizable word that is not empty: the obligations `ℓ` in the
order of their tokens, the path of the last token in `g`, and the path opened at the end. -/
def S (ℓ : List (ZMod (k + 2))) : List (St k) × Bool := (ℓ.map .p ++ [.g, .p 0], true)

/-- The paths after a word whose scan halts before its end: the pending states `ℓ`, none of them
`g`. -/
def U (ℓ : List (ZMod (k + 2))) : List (St k) × Bool := (ℓ.map .p, false)

/-- A first path that `s` leads from `p_a` to `p_b` is led on to `p_b`, ahead of the paths and the
flag that reading `s` from `Q` gives. -/
theorem upd_p_reject {s : Sym5} {a b : ZMod (k + 2)} (h : (wheel k).step (.p a) s = some (.p b))
    (Q : List (St k)) :
    (wheel k).upd s (.p a :: Q) = (.p b :: ((wheel k).upd s Q).1, ((wheel k).upd s Q).2) :=
  upd_cons_reject Q h rfl

/-- A first path that `s` leads to `g` becomes the last token: reading `s` from `q :: Q` gives the
paths `g` and `p₀` with the flag set. -/
theorem upd_hit {s : Sym5} {q : St k} (h : (wheel k).step q s = some .g) (Q : List (St k)) :
    (wheel k).upd s (q :: Q) = ([.g, .p 0], true) :=
  upd_cons_accept (t := ()) Q h rfl

/-- Paths that the symbol leads on within the `p_j` are led on, and the rest of the list decides. -/
theorem upd_map (s : Sym5) (f : ZMod (k + 2) → ZMod (k + 2)) (ℓ : List (ZMod (k + 2)))
    (hf : ∀ a ∈ ℓ, (wheel k).step (.p a) s = some (.p (f a))) (Q : List (St k)) :
    (wheel k).upd s (ℓ.map .p ++ Q) =
      ((ℓ.map f).map .p ++ ((wheel k).upd s Q).1, ((wheel k).upd s Q).2) := by
  induction ℓ with
  | nil => rfl
  | cons a ℓ ih =>
    rw [List.map_cons, List.cons_append, upd_p_reject (hf a List.mem_cons_self),
      ih fun b hb ↦ hf b (List.mem_cons_of_mem _ hb)]
    rfl

/-- When `s` leads each `p_a` with `a` in `ℓ` to `p_{f a}` and leads `q` to `g`, reading `s` from
those paths followed by `q :: Q` gives `S` of `ℓ` mapped by `f`. -/
theorem upd_map_hit (s : Sym5) (f : ZMod (k + 2) → ZMod (k + 2)) (ℓ : List (ZMod (k + 2)))
    (hf : ∀ a ∈ ℓ, (wheel k).step (.p a) s = some (.p (f a))) {q : St k}
    (hq : (wheel k).step q s = some .g) (Q : List (St k)) :
    (wheel k).upd s (ℓ.map .p ++ q :: Q) = S (ℓ.map f) := by
  rw [upd_map s f ℓ hf, upd_hit hq]
  rfl

/-- Reading `c` from the paths `g` and `p₀` gives the paths `p₁`, `g` and `p₀` with the flag set. -/
theorem upd_tail_c : (wheel k).upd .c [.g, .p 0] = ([.p 1, .g, .p 0], true) := by
  rw [upd_cons_reject (q' := .p 1) _ rfl rfl, upd_hit step_p_c_zero]

/-- Reading `!` from the paths `g` and `p₀` gives the single path `p₀` with the flag cleared. -/
theorem upd_tail_bang : (wheel k).upd .bang [.g, .p 0] = ([.p 0], false) := by
  rw [upd_cons_reject (q' := .p 0) _ rfl rfl, upd_cons_none _ step_p_bang_zero]
  rfl

/-- Reading `r` from `S ℓ` gives `S` of `ℓ` with `1` added to each index. -/
theorem ustep_S_r (ℓ : List (ZMod (k + 2))) : (wheel k).ustep (S ℓ) .r = S (ℓ.map (· + 1)) :=
  upd_map_hit .r (· + 1) ℓ (fun _ _ ↦ rfl) rfl _

/-- Reading `r` from `U ℓ` gives `U` of `ℓ` with `1` added to each index. -/
theorem ustep_U_r (ℓ : List (ZMod (k + 2))) : (wheel k).ustep (U ℓ) .r = U (ℓ.map (· + 1)) := by
  have h := upd_map (k := k) .r (· + 1) ℓ (fun _ _ ↦ rfl) []
  rw [List.append_nil] at h
  rw [ustep, U, h]
  simp [upd, U]

/-- Reading `r^n` from `S ℓ` gives `S` of `ℓ` with `n` added to each index. -/
theorem urun_S_rs (ℓ : List (ZMod (k + 2))) (n : ℕ) :
    (wheel k).urun (S ℓ) (List.replicate n .r) = S (ℓ.map (· + (n : ZMod (k + 2)))) := by
  induction n generalizing ℓ with
  | zero => simp [urun_nil]
  | succ n ih =>
    rw [List.replicate_succ, urun_cons, ustep_S_r, ih, List.map_map]
    congr 2
    funext a
    simp only [Function.comp_apply]
    push_cast
    rw [add_assoc, add_comm (1 : ZMod (k + 2))]

/-- Reading `r^n` from `U ℓ` gives `U` of `ℓ` with `n` added to each index. -/
theorem urun_U_rs (ℓ : List (ZMod (k + 2))) (n : ℕ) :
    (wheel k).urun (U ℓ) (List.replicate n .r) = U (ℓ.map (· + (n : ZMod (k + 2)))) := by
  induction n generalizing ℓ with
  | zero => simp [urun_nil]
  | succ n ih =>
    rw [List.replicate_succ, urun_cons, ustep_U_r, ih, List.map_map]
    congr 2
    funext a
    simp only [Function.comp_apply]
    push_cast
    rw [add_assoc, add_comm (1 : ZMod (k + 2))]

/-- The symbol `m` cuts the obligations at the first one in `p₀`, whose token it extends. -/
theorem ustep_S_m (ℓ : List (ZMod (k + 2))) :
    (wheel k).ustep (S ℓ) .m = S (ℓ.takeWhile (· ≠ 0)) := by
  induction ℓ with
  | nil => exact upd_hit rfl _
  | cons a ℓ ih =>
    by_cases h : a = 0
    · subst h
      simpa [S, ustep] using upd_hit (k := k) step_p_m_zero (ℓ.map .p ++ [.g, .p 0])
    · rw [ustep, S] at ih ⊢
      rw [List.map_cons, List.cons_append, upd_p_reject (step_p_m_ne h), ih]
      simp [S, h]

/-- When no pending state is `p₀`, reading `m` leaves `U ℓ` unchanged. -/
theorem ustep_U_m_miss {ℓ : List (ZMod (k + 2))} (h : 0 ∉ ℓ) : (wheel k).ustep (U ℓ) .m = U ℓ := by
  have h' := upd_map (k := k) .m id ℓ (fun a ha ↦ step_p_m_ne (ne_of_mem_of_not_mem ha h)) []
  rw [List.append_nil] at h'
  rw [ustep, U, h']
  simp [upd]

/-- From pending states, `m` extends the token of the first one in `p₀`. -/
theorem ustep_U_m_hit {ℓ₁ ℓ₂ : List (ZMod (k + 2))} (h : 0 ∉ ℓ₁) :
    (wheel k).ustep (U (ℓ₁ ++ 0 :: ℓ₂)) .m = S ℓ₁ := by
  have h' := upd_map_hit (k := k) .m id ℓ₁
    (fun a ha ↦ step_p_m_ne (ne_of_mem_of_not_mem ha h)) step_p_m_zero
    (ℓ₂.map .p)
  rw [List.map_id] at h'
  rw [ustep, U, ← h']
  simp

/-- When no obligation stands in `p₀`, reading `c` from `S ℓ` gives `S` of `ℓ` mapped by `cmap`,
followed by `1`. -/
theorem ustep_S_c_miss {ℓ : List (ZMod (k + 2))} (h : 0 ∉ ℓ) :
    (wheel k).ustep (S ℓ) .c = S (ℓ.map cmap ++ [1]) := by
  rw [ustep, S, upd_map .c cmap ℓ (fun a ha ↦ step_p_c_ne (ne_of_mem_of_not_mem ha h)), upd_tail_c]
  simp [S]

/-- When the first obligation in `p₀` comes after those of `ℓ₁`, reading `c` from
`S (ℓ₁ ++ 0 :: ℓ₂)` gives `S` of `ℓ₁` mapped by `cmap`. -/
theorem ustep_S_c_hit {ℓ₁ ℓ₂ : List (ZMod (k + 2))} (h : 0 ∉ ℓ₁) :
    (wheel k).ustep (S (ℓ₁ ++ 0 :: ℓ₂)) .c = S (ℓ₁.map cmap) := by
  have h' := upd_map_hit (k := k) .c cmap ℓ₁
    (fun a ha ↦ step_p_c_ne (ne_of_mem_of_not_mem ha h)) step_p_c_zero
    (ℓ₂.map .p ++ [.g, .p 0])
  rw [ustep, S, ← h']
  simp

/-- When the first obligation in `p₁` comes after those of `ℓ₁`, reading `d` from
`S (ℓ₁ ++ 1 :: ℓ₂)` gives `S` of `ℓ₁` mapped by `dmap`. -/
theorem ustep_S_d_hit {ℓ₁ ℓ₂ : List (ZMod (k + 2))} (h : 1 ∉ ℓ₁) :
    (wheel k).ustep (S (ℓ₁ ++ 1 :: ℓ₂)) .d = S (ℓ₁.map dmap) := by
  have h' := upd_map_hit (k := k) .d dmap ℓ₁
    (fun a ha ↦ step_p_d_ne (ne_of_mem_of_not_mem ha h)) step_p_d_one
    (ℓ₂.map .p ++ [.g, .p 0])
  rw [ustep, S, ← h']
  simp

/-- The word `cd` changes nothing when no obligation stands in `p₀`. -/
theorem urun_S_cd {ℓ : List (ZMod (k + 2))} (h : 0 ∉ ℓ) : (wheel k).urun (S ℓ) [.c, .d] = S ℓ := by
  rw [urun_cons, ustep_S_c_miss h, urun_cons, urun_nil,
    ustep_S_d_hit (ℓ₂ := []) (by simpa using fun a _ ↦ cmap_ne_one a), List.map_map]
  congr 1
  conv => rhs; rw [← List.map_id ℓ]
  exact List.map_congr_left fun a ha ↦ dmap_cmap (ne_of_mem_of_not_mem ha h)

/-- Reading `!` from the paths `p_a` for `a` in `ℓ`, followed by `Q`, ends the paths in `p₀` and
keeps the others in place, ahead of the paths and the flag that reading `!` from `Q` gives. -/
theorem upd_bang_filter (ℓ : List (ZMod (k + 2))) (Q : List (St k)) :
    (wheel k).upd .bang (ℓ.map .p ++ Q) =
      ((ℓ.filter (· ≠ 0)).map .p ++ ((wheel k).upd .bang Q).1, ((wheel k).upd .bang Q).2) := by
  induction ℓ with
  | nil => rfl
  | cons a ℓ ih =>
    by_cases h : a = 0
    · subst h
      rw [List.map_cons, List.cons_append, upd_cons_none _ step_p_bang_zero, ih]
      simp
    · rw [List.map_cons, List.cons_append, upd_p_reject (step_p_bang_ne h), ih]
      simp [h]

/-- The symbol `!` ends the paths in `p₀`, leads the path of the last token to `p₀` and halts the
scan. -/
theorem ustep_S_bang (ℓ : List (ZMod (k + 2))) :
    (wheel k).ustep (S ℓ) .bang = U (ℓ.filter (· ≠ 0) ++ [0]) := by
  rw [ustep, S, upd_bang_filter, upd_tail_bang]
  simp [U]

/-! ### Returning words -/

/-- The symbols `r`, `c` and `d` permute the states. -/
theorem step_injective {s : Sym5} (hs : s = .r ∨ s = .c ∨ s = .d) {q γ e : St k}
    (h₁ : (wheel k).step q s = some e) (h₂ : (wheel k).step γ s = some e) : q = γ := by
  have h01 := one_ne_zero' (k := k)
  rw [← h₂] at h₁
  rcases hs with rfl | rfl | rfl <;> cases q <;> cases γ <;>
    simp only [wheel, Option.some.injEq] at h₁ <;>
    (try split_ifs at h₁) <;> simp_all

/-- The run from `γ` on `z` reads only `r`, `c` and `d` and stands in `p₀` after no nonempty prefix.
-/
def Avoid : St k → List Sym5 → Prop
  | _, [] => True
  | γ, s :: z =>
    (s = .r ∨ s = .c ∨ s = .d) ∧ ∃ γ', (wheel k).step γ s = some γ' ∧ γ' ≠ .p 0 ∧ Avoid γ' z

/-- A run from `γ` on `z₁` to `γ₁` that avoids `p₀`, followed by a run from `γ₁` on `z₂` that avoids
`p₀`, gives a run from `γ` on `z₁ ++ z₂` that avoids `p₀`. -/
theorem Avoid.append {γ γ₁ : St k} {z₁ z₂ : List Sym5} (h₁ : Avoid γ z₁)
    (hr : (wheel k).run γ z₁ = some γ₁) (h₂ : Avoid γ₁ z₂) :
    Avoid γ (z₁ ++ z₂) := by
  induction z₁ generalizing γ with
  | nil =>
    cases hr
    exact h₂
  | cons s z₁ ih =>
    obtain ⟨hs, γ', hstep, hne, ha⟩ := h₁
    obtain ⟨r, hr₁, hr₂⟩ := (wheel k).run_cons_eq_some.1 hr
    rw [hstep] at hr₁
    cases hr₁
    exact ⟨hs, γ', hstep, hne, ih ha hr₂⟩

/-- A run that avoids `p₀` and starts outside the paths ends outside the paths: no path joins it. -/
theorem not_mem_urun_of_avoid {γ γ' : St k} {z : List Sym5} (ha : Avoid γ z)
    (hr : (wheel k).run γ z = some γ') {P : List (St k) × Bool} (hP : γ ∉ P.1) :
    γ' ∉ ((wheel k).urun P z).1 := by
  induction z generalizing γ P with
  | nil =>
    cases hr
    exact hP
  | cons s z ih =>
    obtain ⟨hs, γ₁, hstep, hne, ha'⟩ := ha
    obtain ⟨r, hr₁, hr₂⟩ := (wheel k).run_cons_eq_some.1 hr
    rw [hstep] at hr₁
    cases hr₁
    rw [urun_cons]
    refine ih ha' hr₂ fun hmem ↦ ?_
    rcases mem_upd hmem with ⟨q, hq, hqs⟩ | hinit
    · exact hP (step_injective hs hqs hstep ▸ hq)
    · exact hne hinit

/-- The second fact: if a nonempty word leads a state outside the paths to `g` by a run that avoids
`p₀`, then no path stands in `g` after it, and the scan is not complete. -/
theorem not_fresh_of_avoid {γ : St k} {z : List Sym5} (ha : Avoid γ z)
    (hr : (wheel k).run γ z = some .g) (hz : z ≠ []) {P : List (St k) × Bool} (hP : γ ∉ P.1) :
    ((wheel k).urun P z).2 = false := by
  by_contra h
  obtain ⟨e, he, t, ht⟩ := exists_accept_of_urun hz (Bool.not_eq_false _ ▸ h)
  cases e with
  | p a => cases ht
  | g => exact not_mem_urun_of_avoid ha hr hP he

/-! ### Words with given obligations -/

/-- For `a ≠ 1`, `cmap (dmap a) = a`. -/
theorem cmap_dmap {a : ZMod (k + 2)} (h : a ≠ 1) : cmap (dmap a) = a := by
  unfold dmap cmap
  by_cases h0 : a = 0
  · simp [h0]
  · simp [h0, h]

/-- The index `dmap a` is never `0`. -/
theorem dmap_ne_zero (a : ZMod (k + 2)) : dmap a ≠ 0 := by
  unfold dmap
  by_cases h0 : a = 0
  · simpa [h0] using one_ne_zero' (k := k)
  · simp [h0]

/-- With a test that is always true, `takeWhile` takes the whole list. -/
theorem takeWhile_true {β : Type u} (l : List β) : l.takeWhile (fun _ ↦ true) = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.takeWhile, ih]

/-- The machine run on the word `c` ends at `S []`. -/
theorem prof_c : (wheel k).prof [.c] = S [] := upd_hit step_p_c_zero []

/-- For every list of distinct states `p_j` there is a completely tokenizable word, not empty, whose
obligations are the states of the list in the order of their tokens. -/
theorem exists_word (ℓ : List (ZMod (k + 2))) (hℓ : ℓ.Nodup) : ∃ x, (wheel k).prof x = S ℓ := by
  induction hn : ℓ.length generalizing ℓ with
  | zero =>
    have h := List.eq_nil_of_length_eq_zero hn
    subst h
    exact ⟨[.c], prof_c⟩
  | succ n ih =>
    rcases List.eq_nil_or_concat ℓ with rfl | ⟨ℓ', b, rfl⟩
    · simp at hn
    · rw [List.concat_eq_append] at hℓ hn ⊢
      obtain ⟨hb, hℓ'⟩ := List.nodup_cons.1 (List.nodup_append_comm.1 hℓ)
      have hne : ∀ a ∈ ℓ', a - (b - 1) ≠ 1 := by
        intro a ha h
        rw [sub_eq_iff_eq_add, add_sub_cancel] at h
        exact hb (h ▸ ha)
      have hnd : (ℓ'.map fun a ↦ dmap (a - (b - 1))).Nodup := by
        refine List.Nodup.map_on (fun x hx y hy hxy ↦ ?_) hℓ'
        have := congrArg cmap hxy
        rw [cmap_dmap (hne x hx), cmap_dmap (hne y hy)] at this
        exact sub_left_injective this
      obtain ⟨x₁, hx₁⟩ := ih _ hnd (by simpa using hn)
      refine ⟨x₁ ++ [.c] ++ List.replicate (b - 1).val .r, ?_⟩
      have h0 : (0 : ZMod (k + 2)) ∉ ℓ'.map fun a ↦ dmap (a - (b - 1)) := by
        intro h
        obtain ⟨a, _, ha⟩ := List.mem_map.1 h
        exact dmap_ne_zero _ ha
      rw [prof_append, prof_append, hx₁, urun_cons, urun_nil, ustep_S_c_miss h0,
        urun_S_rs, ZMod.natCast_zmod_val,
        List.map_append, List.map_map, List.map_map]
      congr 2
      · conv => rhs; rw [← List.map_id ℓ']
        refine List.map_congr_left fun a ha ↦ ?_
        simp only [Function.comp_apply, id]
        rw [cmap_dmap (hne a ha), sub_add_cancel]
      · simp

/-! ### The words `y_Y` and `v_Y` -/

/-- The turns of `y_Y` from the current one on: `cd` if `p₀` is in the set as seen from the current
turn, then `r`. -/
def yrec (Y : ZMod (k + 2) → Bool) : ℕ → List Sym5
  | 0 => []
  | n + 1 => (if Y 0 = true then [.c, .d] else []) ++ .r :: yrec (fun a ↦ Y (a - 1)) n

/-- The word `y_Y`: for `j = 0, …, N - 1` in turn, `cd` if `p_{-j} ∈ Y`, and then `r`. -/
def yw (Y : ZMod (k + 2) → Bool) : List Sym5 := yrec Y (k + 2)

/-- The turns of `v_Y`: as those of `y_Y`, with `m` in place of `cd`. -/
def vrec (Y : ZMod (k + 2) → Bool) : ℕ → List Sym5
  | 0 => []
  | n + 1 => (if Y 0 = true then [.m] else []) ++ .r :: vrec (fun a ↦ Y (a - 1)) n

/-- The word `v_Y`: for `j = 0, …, N - 1` in turn, `m` if `p_{-j} ∈ Y`, and then `r`. -/
def vw (Y : ZMod (k + 2) → Bool) : List Sym5 := vrec Y (k + 2)

/-- The state `p_a` stands in `p₀` before one of the next `n` turns. -/
def Hit (n : ℕ) (a : ZMod (k + 2)) : Prop := ∃ j < n, a + (j : ZMod (k + 2)) = 0

/-- Whether `p_a` stands in `p₀` before one of the next `n` turns is decidable. -/
instance (n : ℕ) : DecidablePred (Hit (k := k) n) := fun a ↦ by
  unfold Hit
  infer_instance

/-- The state `p_a` stands in `p₀` before one of the next `n + 1` turns exactly when `a = 0` or
`p_{a + 1}` stands in `p₀` before one of the next `n` turns. -/
theorem hit_succ (n : ℕ) (a : ZMod (k + 2)) : Hit (n + 1) a ↔ a = 0 ∨ Hit n (a + 1) := by
  constructor
  · rintro ⟨j, hj, h⟩
    cases j with
    | zero => exact Or.inl (by simpa using h)
    | succ j =>
      refine Or.inr ⟨j, by omega, ?_⟩
      rw [← h]
      push_cast
      rw [add_assoc, add_comm (1 : ZMod (k + 2))]
  · rintro (rfl | ⟨j, hj, h⟩)
    · exact ⟨0, by omega, by simp⟩
    · refine ⟨j + 1, by omega, ?_⟩
      rw [← h]
      push_cast
      rw [add_assoc, add_comm (1 : ZMod (k + 2))]

/-- Within `N` turns every state `p_a` stands in `p₀` once. -/
theorem hit_full (a : ZMod (k + 2)) : Hit (k + 2) a :=
  ⟨(-a).val, ZMod.val_lt _, by rw [ZMod.natCast_zmod_val, add_neg_cancel]⟩

/-- Adding `N = k + 2` to each index leaves a list unchanged. -/
theorem map_add_full (ℓ : List (ZMod (k + 2))) : ℓ.map (· + ((k + 2 : ℕ) : ZMod (k + 2))) = ℓ := by
  rw [ZMod.natCast_self]
  simp

/-- The run from `g` on the turns of `y_Y` ends in `g` and never stands in `p₀`: the word is
returning. -/
theorem avoid_yrec (Y : ZMod (k + 2) → Bool) (n : ℕ) :
    Avoid (k := k) .g (yrec Y n) ∧ (wheel k).run .g (yrec Y n) = some .g := by
  induction n generalizing Y with
  | zero => exact ⟨trivial, rfl⟩
  | succ n ih =>
    obtain ⟨ha, hr⟩ := ih fun a ↦ Y (a - 1)
    have har : Avoid (k := k) .g (.r :: yrec (fun a ↦ Y (a - 1)) n) :=
      ⟨Or.inl rfl, .g, rfl, (fun h ↦ nomatch h), ha⟩
    have hrr : (wheel k).run .g (.r :: yrec (fun a ↦ Y (a - 1)) n) = some .g := hr
    rw [yrec]
    by_cases hY : Y 0 = true
    · rw [ite_eq_left hY]
      refine ⟨⟨Or.inr (Or.inl rfl), .p 1, rfl, fun h ↦ one_ne_zero' (St.p.inj h),
        Or.inr (Or.inr rfl), .g, step_p_d_one, (fun h ↦ nomatch h), har⟩, ?_⟩
      rw [List.cons_append, List.cons_append, List.nil_append, run_cons,
        show (wheel k).step .g .c = some (.p 1) from rfl, Option.bind_some, run_cons, step_p_d_one]
      exact hrr
    · rw [ite_eq_right hY]
      exact ⟨har, hrr⟩

/-- When `Y 0` implies `0 ∉ ℓ`, the word `cd` if `Y 0` holds, and the empty word otherwise, leaves
`S ℓ` unchanged. -/
theorem urun_S_ite_cd {Y : ZMod (k + 2) → Bool} {ℓ : List (ZMod (k + 2))} (h : Y 0 = true → 0 ∉ ℓ) :
    (wheel k).urun (S ℓ) (if Y 0 = true then [.c, .d] else []) = S ℓ := by
  by_cases hY : Y 0 = true
  · rw [ite_eq_left hY, urun_S_cd (h hY)]
  · rw [ite_eq_right hY, urun_nil]

/-- If no obligation is in `Y`, the turns of `y_Y` leave a complete scan complete and rotate its
obligations. -/
theorem urun_S_yrec (Y : ZMod (k + 2) → Bool) (n : ℕ) (ℓ : List (ZMod (k + 2)))
    (h : ∀ a ∈ ℓ, Y a = false) :
    (wheel k).urun (S ℓ) (yrec Y n) = S (ℓ.map (· + (n : ZMod (k + 2)))) := by
  induction n generalizing Y ℓ with
  | zero => simp [yrec, urun_nil]
  | succ n ih =>
    rw [yrec, urun_append, urun_S_ite_cd fun hY h0 ↦ by simp [h 0 h0] at hY, urun_cons, ustep_S_r,
      ih _ _ (by simpa using h), List.map_map]
    congr 2
    funext a
    simp only [Function.comp_apply]
    push_cast
    rw [add_assoc, add_comm (1 : ZMod (k + 2))]

/-- If an obligation in `Y` stands in `p₀` before one of the turns, the scan is not complete after
them. -/
theorem not_fresh_yrec (Y : ZMod (k + 2) → Bool) (n : ℕ) (ℓ : List (ZMod (k + 2)))
    (h : ∃ a ∈ ℓ, Y a = true ∧ Hit n a) : ((wheel k).urun (S ℓ) (yrec Y n)).2 = false := by
  induction n generalizing Y ℓ with
  | zero =>
    obtain ⟨_, _, _, j, hj, _⟩ := h
    omega
  | succ n ih =>
    obtain ⟨a, ha, hYa, hhit⟩ := h
    by_cases h0 : Y 0 = true ∧ 0 ∈ ℓ
    · obtain ⟨ℓ₁, ℓ₂, rfl, hℓ₁⟩ := List.eq_append_cons_of_mem h0.2
      obtain ⟨hav, hrun⟩ := avoid_yrec (k := k) (fun a ↦ Y (a - 1)) n
      rw [yrec, ite_eq_left h0.1, List.cons_append, urun_cons, ustep_S_c_hit hℓ₁]
      refine not_fresh_of_avoid (γ := .p 1) (z := .d :: .r :: yrec (fun a ↦ Y (a - 1)) n)
        ⟨Or.inr (Or.inr rfl), .g, step_p_d_one, (fun h ↦ nomatch h), Or.inl rfl, .g,
          rfl, (fun h ↦ nomatch h), hav⟩
        ?_ (by simp) ?_
      · rw [run_cons, step_p_d_one]
        exact hrun
      · simp [S, cmap_ne_one, one_ne_zero']
    · rw [yrec, urun_append, urun_S_ite_cd fun hY h0' ↦ h0 ⟨hY, h0'⟩, urun_cons, ustep_S_r]
      refine ih _ _ ⟨a + 1, List.mem_map.2 ⟨a, ha, rfl⟩, by simpa using hYa, ?_⟩
      rcases (hit_succ n a).1 hhit with rfl | h'
      · exact absurd ⟨hYa, ha⟩ h0
      · exact h'

/-- After a word whose paths do not stand in `g`, no word `y_Y` completes the scan. -/
theorem not_fresh_yw {P : List (St k) × Bool} (hP : St.g ∉ P.1) (Y : ZMod (k + 2) → Bool) :
    ((wheel k).urun P (yw Y)).2 = false :=
  not_fresh_of_avoid (avoid_yrec Y _).1 (avoid_yrec Y _).2 (by simp [yrec]) hP

/-- The third fact for the words `y_Y`: after a completely tokenizable word with obligations `ℓ`,
the word `y_Y` keeps the scan complete exactly when no obligation is in `Y`, and then the
obligations are unchanged. -/
theorem urun_S_yw (Y : ZMod (k + 2) → Bool) (ℓ : List (ZMod (k + 2))) :
    (((wheel k).urun (S ℓ) (yw Y)).2 = true ↔ ∀ a ∈ ℓ, Y a = false) ∧
      ((∀ a ∈ ℓ, Y a = false) → (wheel k).urun (S ℓ) (yw Y) = S ℓ) := by
  have hpos : (∀ a ∈ ℓ, Y a = false) → (wheel k).urun (S ℓ) (yw Y) = S ℓ := by
    intro h
    rw [yw, urun_S_yrec Y _ ℓ h, map_add_full]
  refine ⟨⟨fun hf a ha ↦ ?_, fun h ↦ by rw [hpos h]; rfl⟩, hpos⟩
  by_contra hY
  rw [yw, not_fresh_yrec Y _ ℓ ⟨a, ha, by simpa using hY, hit_full a⟩] at hf
  cases hf

/-- The word `m` if `Y 0` holds, and the empty word otherwise, leads `S ℓ` to `S` of the obligations
of `ℓ` before the first one in `p₀` when `Y 0` holds, and of all of `ℓ` otherwise. -/
theorem urun_S_ite_m (Y : ZMod (k + 2) → Bool) (ℓ : List (ZMod (k + 2))) :
    (wheel k).urun (S ℓ) (if Y 0 = true then [.m] else []) =
      S (ℓ.takeWhile fun a ↦ decide ¬(Y 0 = true ∧ a = 0)) := by
  by_cases hY : Y 0 = true
  · rw [ite_eq_left hY, urun_cons, urun_nil, ustep_S_m]
    simp [hY]
  · rw [ite_eq_right hY, urun_nil]
    simp [hY, takeWhile_true]

/-- The turns of `v_Y` cut the obligations at the first one that is in `Y` and stands in `p₀` before
one of the turns, and rotate the rest. -/
theorem urun_S_vrec (Y : ZMod (k + 2) → Bool) (n : ℕ) (ℓ : List (ZMod (k + 2))) :
    (wheel k).urun (S ℓ) (vrec Y n) =
      S ((ℓ.takeWhile fun a ↦ decide ¬(Y a = true ∧ Hit n a)).map (· + (n : ZMod (k + 2)))) := by
  induction n generalizing Y ℓ with
  | zero =>
    have h : ∀ a : ZMod (k + 2), ¬ Hit 0 a := fun a ⟨j, hj, _⟩ ↦ by omega
    simp [vrec, urun_nil, h, takeWhile_true]
  | succ n ih =>
    rw [vrec, urun_append, urun_S_ite_m, urun_cons, ustep_S_r, ih,
      List.takeWhile_map, List.takeWhile_takeWhile,
      List.map_map]
    congr 2
    · funext a
      simp only [Function.comp_apply]
      push_cast
      rw [add_assoc, add_comm (1 : ZMod (k + 2))]
    · congr 1
      funext a
      simp only [Function.comp_apply, add_sub_cancel_right, hit_succ n a]
      by_cases ha : a = 0
      · subst ha
        by_cases hY : Y 0 = true <;> simp [hY]
      · simp [ha]

/-- The word `v_Y` cuts the obligations of a complete scan at the first one in `Y` and keeps the
scan complete. -/
theorem urun_S_vw (Y : ZMod (k + 2) → Bool) (ℓ : List (ZMod (k + 2))) :
    (wheel k).urun (S ℓ) (vw Y) = S (ℓ.takeWhile fun a ↦ !Y a) := by
  rw [vw, urun_S_vrec, map_add_full]
  congr 2
  funext a
  simp [hit_full a]

/-- When `Y 0` implies `0 ∉ ℓ`, the word `m` if `Y 0` holds, and the empty word otherwise, leaves
`U ℓ` unchanged. -/
theorem urun_U_ite_m {Y : ZMod (k + 2) → Bool} {ℓ : List (ZMod (k + 2))} (h : Y 0 = true → 0 ∉ ℓ) :
    (wheel k).urun (U ℓ) (if Y 0 = true then [.m] else []) = U ℓ := by
  by_cases hY : Y 0 = true
  · rw [ite_eq_left hY, urun_cons, urun_nil, ustep_U_m_miss (h hY)]
  · rw [ite_eq_right hY, urun_nil]

/-- If no pending state is in `Y`, the turns of `v_Y` rotate the pending states and the scan stays
halted. -/
theorem urun_U_vrec (Y : ZMod (k + 2) → Bool) (n : ℕ) (ℓ : List (ZMod (k + 2)))
    (h : ∀ a ∈ ℓ, Y a = false) :
    (wheel k).urun (U ℓ) (vrec Y n) = U (ℓ.map (· + (n : ZMod (k + 2)))) := by
  induction n generalizing Y ℓ with
  | zero => simp [vrec, urun_nil]
  | succ n ih =>
    rw [vrec, urun_append, urun_U_ite_m fun hY h0 ↦ by simp [h 0 h0] at hY, urun_cons, ustep_U_r,
      ih _ _ (by simpa using h), List.map_map]
    congr 2
    funext a
    simp only [Function.comp_apply]
    push_cast
    rw [add_assoc, add_comm (1 : ZMod (k + 2))]

/-- If a pending state in `Y` stands in `p₀` before one of the turns of `v_Y`, the scan is complete
after them. -/
theorem fresh_U_vrec (Y : ZMod (k + 2) → Bool) (n : ℕ) (ℓ : List (ZMod (k + 2)))
    (h : ∃ a ∈ ℓ, Y a = true ∧ Hit n a) : ((wheel k).urun (U ℓ) (vrec Y n)).2 = true := by
  induction n generalizing Y ℓ with
  | zero =>
    obtain ⟨_, _, _, j, hj, _⟩ := h
    omega
  | succ n ih =>
    obtain ⟨a, ha, hYa, hhit⟩ := h
    by_cases h0 : Y 0 = true ∧ 0 ∈ ℓ
    · obtain ⟨ℓ₁, ℓ₂, rfl, hℓ₁⟩ := List.eq_append_cons_of_mem h0.2
      rw [vrec, ite_eq_left h0.1, List.cons_append, List.nil_append, urun_cons,
        ustep_U_m_hit hℓ₁, urun_cons, ustep_S_r,
        urun_S_vrec]
      rfl
    · rw [vrec, urun_append, urun_U_ite_m fun hY h0' ↦ h0 ⟨hY, h0'⟩, urun_cons, ustep_U_r]
      refine ih _ _ ⟨a + 1, List.mem_map.2 ⟨a, ha, rfl⟩, by simpa using hYa, ?_⟩
      rcases (hit_succ n a).1 hhit with rfl | h'
      · exact absurd ⟨hYa, ha⟩ h0
      · exact h'

/-- The fourth fact for the words `v_Y`: after a word whose scan halts with pending states `ℓ`, the
word `v_Y` completes the scan exactly when a pending state is in `Y`. -/
theorem urun_U_vw (Y : ZMod (k + 2) → Bool) (ℓ : List (ZMod (k + 2))) :
    ((wheel k).urun (U ℓ) (vw Y)).2 = true ↔ ∃ a ∈ ℓ, Y a = true := by
  constructor
  · intro hf
    by_contra hne
    have h : ∀ a ∈ ℓ, Y a = false := fun a ha ↦ by
      by_contra hY
      exact hne ⟨a, ha, by simpa using hY⟩
    rw [vw, urun_U_vrec Y _ ℓ h] at hf
    cases hf
  · rintro ⟨a, ha, hYa⟩
    exact fresh_U_vrec Y _ ℓ ⟨a, ha, hYa, hit_full a⟩

/-! ### The words `x_O` and `u_P` -/

/-- The word `x ++ z` is completely tokenizable exactly when the machine run on `x` continued on `z`
ends with its flag set. -/
theorem complete_append_iff (x z : List Sym5) :
    (wheel k).Complete (x ++ z) ↔ ((wheel k).urun ((wheel k).prof x) z).2 = true := by
  rw [complete_iff_prof, prof_append]

/-- A completely tokenizable word whose obligations are the states of the list, when these are
distinct. -/
noncomputable def xw (ℓ : List (ZMod (k + 2))) : List Sym5 :=
  if h : ℓ.Nodup then Classical.choose (exists_word ℓ h) else []

/-- For a list `ℓ` of distinct indices, the machine run on `xw ℓ` ends at `S ℓ`. -/
theorem prof_xw {ℓ : List (ZMod (k + 2))} (h : ℓ.Nodup) : (wheel k).prof (xw ℓ) = S ℓ := by
  rw [xw, dite_eq_left h]
  exact Classical.choose_spec (exists_word ℓ h)

/-- The word `x_O`: a completely tokenizable word whose obligations are the members of `O`. -/
noncomputable def xO (O : Finset (ZMod (k + 2))) : List Sym5 := xw O.toList

/-- The machine run on `x_O` ends at `S` of the members of `O` in the order of `O.toList`. -/
theorem prof_xO (O : Finset (ZMod (k + 2))) : (wheel k).prof (xO O) = S O.toList :=
  prof_xw O.nodup_toList

/-- A nonempty set has a member of largest index. -/
theorem exists_top (P : Finset (ZMod (k + 2))) (hP : P.Nonempty) :
    ∃ j ∈ P, ∀ a ∈ P, a.val ≤ j.val :=
  Finset.exists_max_image P ZMod.val hP

/-- The member of largest index of a nonempty set. -/
noncomputable def top (P : Finset (ZMod (k + 2))) : ZMod (k + 2) :=
  if h : P.Nonempty then Classical.choose (exists_top P h) else 0

/-- The member `top P` of largest index of a nonempty set `P` lies in `P`. -/
theorem top_mem {P : Finset (ZMod (k + 2))} (hP : P.Nonempty) : top P ∈ P := by
  rw [top, dite_eq_left hP]
  exact (Classical.choose_spec (exists_top P hP)).1

/-- Every member of `P` has an index at most that of `top P`. -/
theorem val_le_top {P : Finset (ZMod (k + 2))} {a : ZMod (k + 2)} (ha : a ∈ P) :
    a.val ≤ (top P).val := by
  have hP : P.Nonempty := ⟨a, ha⟩
  rw [top, dite_eq_left hP]
  exact (Classical.choose_spec (exists_top P hP)).2 a ha

/-- The set `P°` that `r^j` leads onto `P` without its member `p_j` of largest index. -/
noncomputable def circ (P : Finset (ZMod (k + 2))) : Finset (ZMod (k + 2)) :=
  (P.erase (top P)).image (· - top P)

/-- The index `a` lies in `P°` exactly when `a + top P ∈ P` and `a ≠ 0`. -/
theorem mem_circ {P : Finset (ZMod (k + 2))} {a : ZMod (k + 2)} :
    a ∈ circ P ↔ a + top P ∈ P ∧ a ≠ 0 := by
  simp only [circ, Finset.mem_image, Finset.mem_erase]
  constructor
  · rintro ⟨b, ⟨hb, hbP⟩, rfl⟩
    exact ⟨by rwa [sub_add_cancel], sub_ne_zero.2 hb⟩
  · rintro ⟨h, h0⟩
    exact ⟨a + top P, ⟨fun h' ↦ h0 (by simpa using h'), h⟩, add_sub_cancel_right _ _⟩

/-- For nonempty `P`, `a ∈ P` exactly when `a = top P` or `a - top P ∈ P°`. -/
theorem mem_iff_top_or_circ {P : Finset (ZMod (k + 2))} (hP : P.Nonempty) (a : ZMod (k + 2)) :
    a ∈ P ↔ a = top P ∨ a - top P ∈ circ P := by
  rw [mem_circ, sub_add_cancel, sub_ne_zero]
  constructor
  · intro ha
    by_cases h : a = top P
    · exact Or.inl h
    · exact Or.inr ⟨ha, h⟩
  · rintro (rfl | ⟨ha, _⟩)
    · exact top_mem hP
    · exact ha

/-- A nonempty set is determined by its member of largest index and the set `P°`. -/
theorem eq_of_top_circ {P P' : Finset (ZMod (k + 2))} (hP : P.Nonempty) (hP' : P'.Nonempty)
    (ht : top P = top P') (hc : circ P = circ P') :
    P = P' := by
  ext a
  rw [mem_iff_top_or_circ hP, mem_iff_top_or_circ hP', ht, hc]

/-- The word `u_P`, whose scan halts with the pending states `P`: the symbol `!` for the empty set,
and otherwise `x_{P°} ! r^j` for the member `p_j` of largest index. -/
noncomputable def uw (P : Finset (ZMod (k + 2))) : List Sym5 :=
  if P.Nonempty then xO (circ P) ++ [.bang] ++ List.replicate (top P).val .r else [.bang]

/-- The pending states of `u_P` in the order of their paths. -/
noncomputable def uL (P : Finset (ZMod (k + 2))) : List (ZMod (k + 2)) :=
  if P.Nonempty then ((circ P).toList ++ [0]).map (· + top P) else []

/-- The index `0` does not lie in `P°`. -/
theorem zero_not_mem_circ (P : Finset (ZMod (k + 2))) : (0 : ZMod (k + 2)) ∉ (circ P).toList :=
  fun h ↦
  (mem_circ.1 (Finset.mem_toList.1 h)).2 rfl

/-- The machine run on `u_P` ends at `U` of the pending states of `u_P`. -/
theorem prof_uw (P : Finset (ZMod (k + 2))) : (wheel k).prof (uw P) = U (uL P) := by
  by_cases hP : P.Nonempty
  · rw [uw, uL, ite_eq_left hP, ite_eq_left hP, prof_append,
      prof_append, prof_xO, urun_cons, urun_nil,
      ustep_S_bang, urun_U_rs, ZMod.natCast_zmod_val,
      List.filter_eq_self.2 fun a ha ↦ by simpa using ne_of_mem_of_not_mem ha (zero_not_mem_circ P)]
  · rw [uw, uL, ite_eq_right hP, ite_eq_right hP]
    exact upd_cons_none [] step_p_bang_zero

/-- The pending states of `u_P` are the members of `P`. -/
theorem mem_uL {P : Finset (ZMod (k + 2))} {a : ZMod (k + 2)} : a ∈ uL P ↔ a ∈ P := by
  by_cases hP : P.Nonempty
  · rw [uL, ite_eq_left hP, mem_iff_top_or_circ hP]
    simp only [List.mem_map, List.mem_append, Finset.mem_toList, List.mem_singleton]
    constructor
    · rintro ⟨b, hb | rfl, rfl⟩
      · exact Or.inr (by simpa using hb)
      · exact Or.inl (by simp)
    · rintro (rfl | h)
      · exact ⟨0, Or.inr rfl, by simp⟩
      · exact ⟨a - top P, Or.inl h, sub_add_cancel _ _⟩
  · rw [uL, ite_eq_right hP]
    simpa using fun ha ↦ hP ⟨a, ha⟩

/-- The natural number `N - j.val`, read modulo `N = k + 2`, is `-j`. -/
theorem cast_sub_val (j : ZMod (k + 2)) : ((k + 2 - j.val : ℕ) : ZMod (k + 2)) = -j := by
  rw [Nat.cast_sub (ZMod.val_lt j).le, ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub]

/-! ### Complete scans -/

/-- The criterion for `x_O y_Y`: completely tokenizable exactly when no member of `O` is in `Y`. -/
theorem complete_xO_yw (O : Finset (ZMod (k + 2))) (Y : ZMod (k + 2) → Bool) :
    (wheel k).Complete (xO O ++ yw Y) ↔ ∀ a ∈ O, Y a = false := by
  rw [complete_append_iff, prof_xO, (urun_S_yw Y _).1]
  simp [Finset.mem_toList]

/-- For the member `p_j` of largest index of `P`, the word `u_P r^{N-j} m` is completely tokenizable
with the obligations `P°`, so `u_P r^{N-j} m y_Y` is completely tokenizable exactly when no member
of `P°` is in `Y`. -/
theorem complete_uw_turn {P : Finset (ZMod (k + 2))} (hP : P.Nonempty) (Y : ZMod (k + 2) → Bool) :
    (wheel k).Complete (uw P ++ (List.replicate (k + 2 - (top P).val) .r ++ [.m] ++ yw Y)) ↔
      ∀ a ∈ circ P, Y a = false := by
  have hl : List.map ((· + -top P) ∘ (· + top P))
    ((circ P).toList ++ [0]) = (circ P).toList ++ [0] := by
    conv => rhs; rw [← List.map_id ((circ P).toList ++ [0])]
    exact List.map_congr_left fun a _ ↦ by simp
  rw [complete_append_iff, prof_uw, uL, ite_eq_left hP, urun_append,
    urun_append, urun_U_rs, List.map_map,
    cast_sub_val, hl, urun_cons, urun_nil, ustep_U_m_hit (zero_not_mem_circ P), (urun_S_yw Y _).1]
  simp [Finset.mem_toList]

/-- For an index `j` above every index of `P`, no word `u_P r^{N-j} m y_Y` is completely
tokenizable. -/
theorem not_complete_uw_turn (P : Finset (ZMod (k + 2))) {j : ZMod (k + 2)}
    (hj : (top P).val < j.val) (Y : ZMod (k + 2) → Bool) :
    ¬ (wheel k).Complete (uw P ++ (List.replicate (k + 2 - j.val) .r ++ [.m] ++ yw Y)) := by
  have h0 : (0 : ZMod (k + 2)) ∉ (uL P).map (· + -j) := by
    intro h
    obtain ⟨a, ha, haj⟩ := List.mem_map.1 h
    rw [add_neg_eq_zero] at haj
    subst haj
    have := val_le_top (mem_uL.1 ha)
    omega
  rw [complete_append_iff, prof_uw, urun_append, urun_append, urun_U_rs,
    cast_sub_val, urun_cons, urun_nil,
    ustep_U_m_miss h0, not_fresh_yw (by simp [U])]
  simp

/-- No word `u_P y_Y` is completely tokenizable. -/
theorem not_complete_uw_yw (P : Finset (ZMod (k + 2))) (Y : ZMod (k + 2) → Bool) :
    ¬ (wheel k).Complete (uw P ++ yw Y) := by
  rw [complete_append_iff, prof_uw, not_fresh_yw (by simp [U])]
  simp

/-- No word `y_Y` is completely tokenizable. -/
theorem not_complete_yw (Y : ZMod (k + 2) → Bool) : ¬ (wheel k).Complete (yw Y) := by
  have h := complete_append_iff (k := k) [] (yw Y)
  rw [List.nil_append] at h
  rw [h, not_fresh_yw (P := (wheel k).prof []) (show St.g ∉ [St.p 0] by simp)]
  simp

/-- No word `u_P` is completely tokenizable. -/
theorem not_complete_uw (P : Finset (ZMod (k + 2))) : ¬ (wheel k).Complete (uw P) := by
  rw [complete_iff_prof, prof_uw]
  simp [U]

/-- The first components of the pairs for the complete scans: `x_O` for `O ⊆ R`, and `u_P` for the
nonempty `P ⊆ R`, the empty word taking the place of `u_∅`. -/
noncomputable def completeLeft : Finset (ZMod (k + 2)) ⊕ Finset (ZMod (k + 2)) → List Sym5
  | .inl O => xO O
  | .inr P => if P.Nonempty then uw P else []

/-- The second components: `y_{R ∖ O}` beside `x_O`, and `r^{N-j} m y_{R ∖ P°}` beside `u_P`, the
empty word beside the empty word. -/
noncomputable def completeRight : Finset (ZMod (k + 2)) ⊕ Finset (ZMod (k + 2)) → List Sym5
  | .inl O => yw fun a ↦ decide (a ∉ O)
  | .inr P =>
    if P.Nonempty then
      List.replicate (k + 2 - (top P).val) .r ++ [.m] ++ yw fun a ↦ decide (a ∉ circ P) else []

/-- Of two distinct sets, one has a member outside the other. -/
theorem exists_mem_not_mem {O O' : Finset (ZMod (k + 2))} (h : O ≠ O') :
    (∃ a ∈ O, a ∉ O') ∨ ∃ a ∈ O', a ∉ O := by
  by_contra hc
  rw [not_or] at hc
  exact h (Finset.ext fun a ↦ ⟨fun ha ↦ by_contra fun h' ↦ hc.1 ⟨a, ha, h'⟩,
    fun ha ↦ by_contra fun h' ↦ hc.2 ⟨a, ha, h'⟩⟩)

/-- Every nondeterministic automaton accepting the completely tokenizable words has at least `2 ^ n`
states, where `n = k + 3`. -/
theorem card_ge_of_accepts_complete {σ : Type v} [Fintype σ] (N : NFA Sym5 σ)
    (hN : N.accepts = {w | (wheel k).Complete w}) : 2 ^ (k + 3) ≤ Fintype.card σ := by
  have hcard : Fintype.card (Finset (ZMod (k + 2)) ⊕ Finset (ZMod (k + 2))) = 2 ^ (k + 3) := by
    rw [Fintype.card_sum, Fintype.card_finset, ZMod.card, pow_succ 2 (k + 2)]
    omega
  rw [← hcard]
  refine card_le_of_fooling N hN completeLeft completeRight (fun i ↦ ?_) fun i j hne ↦ ?_
  · change (wheel k).Complete _
    cases i with
    | inl O => exact (complete_xO_yw O _).2 fun a ha ↦ by simpa using ha
    | inr P =>
      by_cases hP : P.Nonempty
      · simp only [completeLeft, completeRight, ite_eq_left hP]
        exact (complete_uw_turn hP _).2 fun a ha ↦ by simpa using ha
      · simp only [completeLeft, completeRight, ite_eq_right hP]
        simp [Complete, con]
  · change ¬ (wheel k).Complete _ ∨ ¬ (wheel k).Complete _
    cases i with
    | inl O =>
      cases j with
      | inl O' =>
        rcases exists_mem_not_mem
          (fun h ↦ hne (congrArg Sum.inl h)) with ⟨a, ha, ha'⟩ | ⟨a, ha', ha⟩
        · exact Or.inl fun hc ↦ by simpa [ha'] using (complete_xO_yw O _).1 hc a ha
        · exact Or.inr fun hc ↦ by simpa [ha] using (complete_xO_yw O' _).1 hc a ha'
      | inr P =>
        refine Or.inr ?_
        by_cases hP : P.Nonempty
        · simp only [completeLeft, completeRight, ite_eq_left hP]
          exact not_complete_uw_yw P _
        · simp only [completeLeft, completeRight, ite_eq_right hP, List.nil_append]
          exact not_complete_yw _
    | inr P =>
      cases j with
      | inl O' =>
        refine Or.inl ?_
        by_cases hP : P.Nonempty
        · simp only [completeLeft, completeRight, ite_eq_left hP]
          exact not_complete_uw_yw P _
        · simp only [completeLeft, completeRight, ite_eq_right hP, List.nil_append]
          exact not_complete_yw _
      | inr P' =>
        by_cases hP : P.Nonempty <;> by_cases hP' : P'.Nonempty
        · simp only [completeLeft, completeRight, ite_eq_left hP, ite_eq_left hP']
          rcases Nat.lt_trichotomy (top P).val (top P').val with h | h | h
          · exact Or.inl (not_complete_uw_turn P h _)
          · have ht : top P = top P' := ZMod.val_injective _ h
            have hc : circ P ≠ circ P' := fun hc ↦
              hne (congrArg Sum.inr (eq_of_top_circ hP hP' ht hc))
            rcases exists_mem_not_mem hc with ⟨a, ha, ha'⟩ | ⟨a, ha', ha⟩
            · refine Or.inl fun hcomp ↦ ?_
              rw [← ht] at hcomp
              simpa [ha'] using (complete_uw_turn hP _).1 hcomp a ha
            · refine Or.inr fun hcomp ↦ ?_
              rw [ht] at hcomp
              simpa [ha] using (complete_uw_turn hP' _).1 hcomp a ha'
          · exact Or.inr (not_complete_uw_turn P' h _)
        · simp only [completeLeft, completeRight, ite_eq_left hP, ite_eq_right hP', List.append_nil]
          exact Or.inl (not_complete_uw P)
        · simp only [completeLeft, completeRight, ite_eq_left hP', ite_eq_right hP, List.append_nil]
          exact Or.inr (not_complete_uw P')
        · rw [Finset.not_nonempty_iff_eq_empty] at hP hP'
          exact absurd (by rw [hP, hP']) hne

/-! ### Failed scans: the words `z_O` -/

/-- The criterion for `u_P v_Y`: completely tokenizable exactly when `P` and `Y` have a common
member. -/
theorem complete_uw_vw (P : Finset (ZMod (k + 2))) (Y : ZMod (k + 2) → Bool) :
    (wheel k).Complete (uw P ++ vw Y) ↔ ∃ a ∈ P, Y a = true := by
  rw [complete_append_iff, prof_uw, urun_U_vw]
  simp only [mem_uL]

/-- A completely tokenizable word that is not empty stays completely tokenizable before every word
`v_Y`. -/
theorem complete_append_vw {x : List Sym5} {ℓ : List (ZMod (k + 2))} (hx : (wheel k).prof x = S ℓ)
    (Y : ZMod (k + 2) → Bool) : (wheel k).Complete (x ++ vw Y) := by
  rw [complete_append_iff, hx, urun_S_vw]
  rfl

/-- The criterion for `x v_Y y_{Y'}`: the word `v_Y` extends the token of the first obligation in
`Y`, and the obligations before it decide. -/
theorem complete_append_vw_yw {x : List Sym5} {ℓ : List (ZMod (k + 2))}
    (hx : (wheel k).prof x = S ℓ) (Y Y' : ZMod (k + 2) → Bool) :
    (wheel k).Complete (x ++ (vw Y ++ yw Y')) ↔ ∀ a ∈ ℓ.takeWhile fun a ↦ !Y a, Y' a = false := by
  rw [complete_append_iff, hx, urun_append, urun_S_vw, (urun_S_yw Y' _).1]

/-- The word `z_O`: `r^{N-i} ! r^i v_{R ∖ O}` for a member `p_i` of a nonempty `O`, and
`c m d r^{N-1} ! v_{R ∖ {p₀}}` for the empty set. -/
noncomputable def zw (O : Finset (ZMod (k + 2))) : List Sym5 :=
  if h : O.Nonempty then
    List.replicate (k + 2 - (Classical.choose h).val) .r ++ [.bang] ++
      List.replicate (Classical.choose h).val .r ++
      vw fun a ↦ decide (a ∉ O)
  else [.c, .m, .d] ++ List.replicate (k + 1) .r ++ [.bang] ++
    vw fun a : ZMod (k + 2) ↦ decide (a ≠ 0)

/-- For `i ∈ O`, the word `r^{N-i} ! r^i v_{R ∖ O}` read from `S ℓ` ends with the flag set exactly
when some obligation of `ℓ` lies outside `O`. -/
theorem fresh_turn_bang (ℓ : List (ZMod (k + 2))) {i : ZMod (k + 2)} {O : Finset (ZMod (k + 2))}
    (hi : i ∈ O) :
    ((wheel k).urun (S ℓ)
      (List.replicate (k + 2 - i.val) .r ++ [.bang] ++ List.replicate i.val .r ++
        vw fun a ↦ decide (a ∉ O))).2 =
        true ↔ ∃ a ∈ ℓ, a ∉ O := by
  rw [urun_append, urun_append, urun_append, urun_S_rs, cast_sub_val, urun_cons,
    urun_nil, ustep_S_bang, urun_U_rs,
    ZMod.natCast_zmod_val, urun_U_vw]
  constructor
  · rintro ⟨a, ha, haO⟩
    have haO' : a ∉ O := by simpa using haO
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ha
    rcases List.mem_append.1 hc with hc | hc
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hc).1
      exact ⟨b, hb, by simpa using haO'⟩
    · rw [List.mem_singleton.1 hc, zero_add] at haO'
      exact absurd hi haO'
  · rintro ⟨b, hb, hbO⟩
    have hne : b + -i ≠ 0 := fun h ↦ hbO (by rw [add_neg_eq_zero] at h; exact h ▸ hi)
    exact ⟨b, List.mem_map.2 ⟨b + -i,
      List.mem_append_left _
        (List.mem_filter.2 ⟨List.mem_map.2 ⟨b, hb, rfl⟩, by simpa using hne⟩), by simp⟩,
      by simpa using hbO⟩

/-- The index `cmap 0` is `0`. -/
theorem cmap_zero : cmap (0 : ZMod (k + 2)) = 0 := by
  simp [cmap]

/-- The word `cmd` leads `p_a` to `p_{cmap a}`. -/
theorem run_p_cmd (a : ZMod (k + 2)) : (wheel k).run (.p a) [.c, .m, .d] = some (.p (cmap a)) := by
  by_cases h0 : a = 0
  · subst h0
    rw [run_cons, step_p_c_zero, cmap_zero]
    rfl
  · rw [run_cons, step_p_c_ne h0, Option.bind_some]
    by_cases h1 : a = 1
    · subst h1
      have hc : cmap (1 : ZMod (k + 2)) = 0 := by simp [cmap]
      rw [hc, run_cons, step_p_m_zero]
      rfl
    · have hc : cmap a = a := by simp [cmap, h1]
      have hd : dmap a = a := by simp [dmap, h0]
      rw [hc, run_cons, step_p_m_ne h0, Option.bind_some, run_cons, step_p_d_ne h1, hd]
      rfl

/-- The word `vrec Y n`, of `n` turns formed as those of `v_Y`, leads `g` back to `g`. -/
theorem run_g_vrec (Y : ZMod (k + 2) → Bool) (n : ℕ) : (wheel k).run .g (vrec Y n) = some .g := by
  induction n generalizing Y with
  | zero => rfl
  | succ n ih =>
    rw [vrec]
    by_cases hY : Y 0 = true
    · rw [ite_eq_left hY]
      exact ih _
    · rw [ite_eq_right hY]
      exact ih _

/-- The turns of `v_Y` lead a state in `Y` to `g` once it stands in `p₀` before one of them. -/
theorem run_p_vrec (Y : ZMod (k + 2) → Bool) (n : ℕ) (b : ZMod (k + 2)) (hY : Y b = true)
    (hh : Hit n b) :
    (wheel k).run (.p b) (vrec Y n) = some .g := by
  induction n generalizing Y b with
  | zero =>
    obtain ⟨j, hj, _⟩ := hh
    omega
  | succ n ih =>
    rw [vrec]
    by_cases hb : b = 0
    · subst hb
      rw [ite_eq_left hY, List.cons_append, List.nil_append, run_cons, step_p_m_zero]
      exact run_g_vrec _ n
    · have ih' :=
        ih (fun a ↦ Y (a - 1)) (b + 1) (by simpa using hY) (((hit_succ n b).1 hh).resolve_left hb)
      by_cases hY0 : Y 0 = true
      · rw [ite_eq_left hY0, List.cons_append, List.nil_append, run_cons, step_p_m_ne hb]
        exact ih'
      · rw [ite_eq_right hY0]
        exact ih'

/-- The word `z_∅` leads every state `p_a` to `g`. -/
theorem run_p_zw_empty (a : ZMod (k + 2)) :
    (wheel k).run (.p a)
      ([.c, .m, .d] ++ List.replicate (k + 1) .r ++ [.bang] ++
        vw fun a : ZMod (k + 2) ↦ decide (a ≠ 0)) =
        some .g := by
  have hN : ((k + 1 : ℕ) : ZMod (k + 2)) + 1 = 0 := by
    have h : (((k + 1 : ℕ) + 1 : ℕ) : ZMod (k + 2)) = 0 := ZMod.natCast_self (k + 2)
    rwa [Nat.cast_add_one] at h
  have hb : cmap a + ((k + 1 : ℕ) : ZMod (k + 2)) ≠ 0 := by
    intro h
    have h1 : cmap a + ((k + 1 : ℕ) : ZMod (k + 2)) + 1 = 1 := by rw [h, zero_add]
    rw [add_assoc, hN, add_zero] at h1
    exact cmap_ne_one a h1
  rw [run_append, run_append, run_append, run_p_cmd, Option.bind_some,
    run_p_rs, Option.bind_some, run_cons,
    step_p_bang_ne hb]
  exact run_p_vrec _ _ _ (by simpa using hb) (hit_full _)

/-- The criterion for `x z_O`: completely tokenizable exactly when some obligation of `x` is outside
`O`. -/
theorem complete_append_zw {x : List Sym5} {ℓ : List (ZMod (k + 2))} (hx : (wheel k).prof x = S ℓ)
    (O : Finset (ZMod (k + 2))) : (wheel k).Complete (x ++ zw O) ↔ ∃ a ∈ ℓ, a ∉ O := by
  by_cases hO : O.Nonempty
  · rw [complete_append_iff, hx, zw, dite_eq_left hO]
    exact fresh_turn_bang ℓ (Classical.choose_spec hO)
  · rw [complete_append_iff, hx, zw, dite_eq_right hO]
    rw [Finset.not_nonempty_iff_eq_empty] at hO
    cases ℓ with
    | nil =>
      refine iff_of_false ?_ (by simp)
      have ht : List.takeWhile (fun a ↦ decide (a ≠ 0)) (List.map cmap [] ++ [(1 : ZMod (k + 2))]) =
          [] ++ 1 :: [] := by simp [one_ne_zero']
      have h1 : (wheel k).urun (S []) [.c, .m, .d] = S [] := by
        rw [urun_cons, ustep_S_c_miss List.not_mem_nil, urun_cons,
          ustep_S_m, ht, urun_cons, urun_nil,
          ustep_S_d_hit List.not_mem_nil]
        rfl
      rw [urun_append, urun_append, urun_append, h1, urun_S_rs, urun_cons,
        urun_nil, ustep_S_bang, List.map_nil,
        List.filter_nil, List.nil_append, urun_U_vw]
      simp
    | cons a ℓ' =>
      refine iff_of_true ?_ ⟨a, List.mem_cons_self, by simp [hO]⟩
      rw [S, List.map_cons, List.cons_append,
        urun_of_head_accept (t := ()) (by simp) (run_p_zw_empty a) rfl]

/-! ### Failed scans: the words `x^J` -/

/-- A nonempty set `J ≠ R` has a member `i` with `i - 1 ∉ J`. -/
theorem exists_pred_not_mem {J : Finset (ZMod (k + 2))} (hne : J.Nonempty)
    (huniv : J ≠ Finset.univ) :
    ∃ i ∈ J, i - 1 ∉ J := by
  by_contra h
  have hall : ∀ i ∈ J, i - 1 ∈ J := fun i hi ↦ by_contra fun h' ↦ h ⟨i, hi, h'⟩
  obtain ⟨j, hj⟩ := hne
  have hn : ∀ n : ℕ, j - (n : ZMod (k + 2)) ∈ J := by
    intro n
    induction n with
    | zero => simpa using hj
    | succ n ih =>
      have := hall _ ih
      rwa [sub_sub, ← Nat.cast_add_one] at this
  refine huniv (Finset.eq_univ_iff_forall.2 fun a ↦ ?_)
  have := hn (j - a).val
  rwa [ZMod.natCast_zmod_val, sub_sub_cancel] at this

/-- A nonempty set `J ≠ R` has a member `b` with `b - 1 ∉ J` whose index is least among the members
`i` of `J` with `i - 1 ∉ J`. -/
theorem exists_bJ (J : Finset (ZMod (k + 2))) (hne : J.Nonempty) (huniv : J ≠ Finset.univ) :
    ∃ b ∈ J, b - 1 ∉ J ∧ ∀ i ∈ J, i - 1 ∉ J → b.val ≤ i.val := by
  obtain ⟨i, hi, hi'⟩ := exists_pred_not_mem hne huniv
  obtain ⟨b, hb, hmin⟩ := Finset.exists_min_image (J.filter fun i ↦ i - 1 ∉ J) ZMod.val
    ⟨i, Finset.mem_filter.2 ⟨hi, hi'⟩⟩
  rw [Finset.mem_filter] at hb
  exact ⟨b, hb.1, hb.2, fun i hi hi' ↦ hmin i (Finset.mem_filter.2 ⟨hi, hi'⟩)⟩

/-- The state `b_J`: the member `p_i` of `J` of least index for which `p_{i-1}` is outside `J`. -/
noncomputable def bJ (J : Finset (ZMod (k + 2))) : ZMod (k + 2) :=
  if h : J.Nonempty ∧ J ≠ Finset.univ then Classical.choose (exists_bJ J h.1 h.2) else 0

/-- For a nonempty set `J ≠ R`, `b_J ∈ J`, `b_J - 1 ∉ J`, and `b_J` has the least index among the
members `i` of `J` with `i - 1 ∉ J`. -/
theorem bJ_spec {J : Finset (ZMod (k + 2))} (hJ : J.Nonempty ∧ J ≠ Finset.univ) :
    bJ J ∈ J ∧ bJ J - 1 ∉ J ∧ ∀ i ∈ J, i - 1 ∉ J → (bJ J).val ≤ i.val := by
  rw [bJ, dite_eq_left hJ]
  exact Classical.choose_spec (exists_bJ J hJ.1 hJ.2)

/-- For `x ≠ 0`, the index of `x - 1` is one less than the index of `x`. -/
theorem val_sub_one {x : ZMod (k + 2)} (h : x ≠ 0) : (x - 1).val + 1 = x.val := by
  have : Fact (1 < k + 2) := ⟨by omega⟩
  have h1 := ZMod.val_add (x - 1) 1
  rw [sub_add_cancel, ZMod.val_one] at h1
  have hlt := ZMod.val_lt (x - 1)
  have hx : x.val ≠ 0 := fun h0 ↦ h ((ZMod.val_eq_zero x).1 h0)
  rcases Nat.lt_or_ge ((x - 1).val + 1) (k + 2) with hl | hl
  · rw [Nat.mod_eq_of_lt hl] at h1
    exact h1.symm
  · have h2 : (x - 1).val + 1 = k + 2 := by omega
    rw [h2, Nat.mod_self] at h1
    exact absurd h1 hx

/-- For `x ≠ b`, the index of `x - b` lies between `1` and `k + 1`. -/
theorem val_sub_pos {x b : ZMod (k + 2)} (h : x ≠ b) : 1 ≤ (x - b).val ∧ (x - b).val ≤ k + 1 := by
  have := ZMod.val_lt (x - b)
  have : (x - b).val ≠ 0 := fun h0 ↦ h (sub_eq_zero.1 ((ZMod.val_eq_zero _).1 h0))
  omega

/-- The states other than `p_i` as they occur in `p_{i+1}, p_{i+2}, …, p_{i-1}`. -/
def seq (b : ZMod (k + 2)) : List (ZMod (k + 2)) :=
  (List.range (k + 1)).map fun t ↦ b + ((t + 1 : ℕ) : ZMod (k + 2))

/-- For `t < k + 1`, the natural number `t + 1` read modulo `k + 2` has index `t + 1`. -/
theorem val_cast_succ {t : ℕ} (ht : t < k + 1) : ((t + 1 : ℕ) : ZMod (k + 2)).val = t + 1 := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

/-- The index `x` occurs in `seq b` exactly when `x ≠ b`. -/
theorem mem_seq {b x : ZMod (k + 2)} : x ∈ seq b ↔ x ≠ b := by
  constructor
  · intro h heq
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h
    rw [List.mem_range] at ht
    have h0 : ((t + 1 : ℕ) : ZMod (k + 2)) = 0 := by simpa using heq
    have := val_cast_succ (k := k) ht
    rw [h0, ZMod.val_zero] at this
    omega
  · intro h
    obtain ⟨h1, h2⟩ := val_sub_pos h
    refine List.mem_map.2 ⟨(x - b).val - 1, List.mem_range.2 (by omega), ?_⟩
    rw [show (x - b).val - 1 + 1 = (x - b).val by omega, ZMod.natCast_zmod_val, add_sub_cancel]

/-- The list `seq b` is strictly increasing in the index of `x - b`. -/
theorem pairwise_seq (b : ZMod (k + 2)) : (seq b).Pairwise fun x y ↦ (x - b).val < (y - b).val := by
  rw [seq, List.pairwise_map]
  refine List.Pairwise.imp_of_mem (fun {s t} hs ht hst ↦ ?_) List.pairwise_lt_range
  rw [List.mem_range] at hs ht
  rw [add_sub_cancel_left, add_sub_cancel_left, val_cast_succ hs, val_cast_succ ht]
  omega

/-- The place of a state among the obligations of `x^J`: the members of `J` other than `b_J`, then
`b_J`, then the states outside `J`, each part in the order of `p_{i+1}, …, p_{i-1}` for `b_J = p_i`.
-/
noncomputable def rank (J : Finset (ZMod (k + 2))) (x : ZMod (k + 2)) : ℕ :=
  (if x ∈ J ∧ x ≠ bJ J then 0 else k + 2) + (x - bJ J).val

/-- The place of `b_J` is `k + 2`. -/
theorem rank_bJ (J : Finset (ZMod (k + 2))) : rank J (bJ J) = k + 2 := by simp [rank]

/-- The place of a member `x` of `J` other than `b_J` is the index of `x - b_J`. -/
theorem rank_of_mem {J : Finset (ZMod (k + 2))} {x : ZMod (k + 2)} (hx : x ∈ J) (hxb : x ≠ bJ J) :
    rank J x = (x - bJ J).val := by
  simp [rank, hx, hxb]

/-- The place of a state `x` outside `J` is `k + 2` plus the index of `x - b_J`. -/
theorem rank_of_not_mem {J : Finset (ZMod (k + 2))} {x : ZMod (k + 2)} (hx : x ∉ J) :
    rank J x = k + 2 + (x - bJ J).val := by
  simp [rank, hx]

/-- The obligations of `x^J` in the order of their tokens. -/
noncomputable def jList (J : Finset (ZMod (k + 2))) : List (ZMod (k + 2)) :=
  (seq (bJ J)).filter (· ∈ J) ++ bJ J :: (seq (bJ J)).filter (· ∉ J)

/-- For a nonempty set `J ≠ R`, the obligations of `x^J` are listed in strictly increasing place. -/
theorem pairwise_jList {J : Finset (ZMod (k + 2))} (hJ : J.Nonempty ∧ J ≠ Finset.univ) :
    (jList J).Pairwise fun x y ↦ rank J x < rank J y := by
  have hb := (bJ_spec hJ).1
  have hA : ∀ x ∈ (seq (bJ J)).filter (· ∈ J), rank J x =
    (x - bJ J).val ∧ (x - bJ J).val ≤ k + 1 := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := List.mem_filter.1 hx
    have hxb := mem_seq.1 hx1
    exact ⟨rank_of_mem (by simpa using hx2) hxb, (val_sub_pos hxb).2⟩
  have hB : ∀ x ∈ (seq (bJ J)).filter (· ∉ J), rank J x =
    k + 2 + (x - bJ J).val ∧ 1 ≤ (x - bJ J).val := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := List.mem_filter.1 hx
    exact ⟨rank_of_not_mem (by simpa using hx2), (val_sub_pos (mem_seq.1 hx1)).1⟩
  rw [jList, List.pairwise_append]
  refine ⟨?_, List.pairwise_cons.2 ⟨fun y hy ↦ ?_, ?_⟩, fun x hx y hy ↦ ?_⟩
  · refine List.Pairwise.imp_of_mem (fun {x y} hx hy h ↦ ?_) ((pairwise_seq (bJ J)).filter _)
    rw [(hA x hx).1, (hA y hy).1]
    exact h
  · rw [rank_bJ, (hB y hy).1]
    have := (hB y hy).2
    omega
  · refine List.Pairwise.imp_of_mem (fun {x y} hx hy h ↦ ?_) ((pairwise_seq (bJ J)).filter _)
    rw [(hB x hx).1, (hB y hy).1]
    omega
  · have h1 := hA x hx
    rcases List.mem_cons.1 hy with rfl | hy
    · rw [h1.1, rank_bJ]
      omega
    · rw [h1.1, (hB y hy).1]
      omega

/-- Every state `p_j` is an obligation of `x^J`. -/
theorem mem_jList (J : Finset (ZMod (k + 2))) (x : ZMod (k + 2)) : x ∈ jList J := by
  by_cases hxb : x = bJ J
  · simp [jList, hxb]
  · by_cases hx : x ∈ J
    · exact List.mem_append_left _ (List.mem_filter.2 ⟨mem_seq.2 hxb, by simpa using hx⟩)
    · exact List.mem_append_right _
        (List.mem_cons_of_mem _ (List.mem_filter.2 ⟨mem_seq.2 hxb, by simpa using hx⟩))

/-- For a nonempty set `J ≠ R`, the obligations of `x^J` are distinct. -/
theorem nodup_jList {J : Finset (ZMod (k + 2))} (hJ : J.Nonempty ∧ J ≠ Finset.univ) :
    (jList J).Nodup :=
  (pairwise_jList hJ).imp fun {x y} h hxy ↦ by
    rw [hxy] at h
    exact lt_irrefl _ h

/-- The word `x^J`. -/
noncomputable def xJ (J : Finset (ZMod (k + 2))) : List Sym5 := xw (jList J)

/-- For a nonempty set `J ≠ R`, the machine run on `x^J` ends at `S` of the obligations of `x^J` in
the order of their tokens. -/
theorem prof_xJ {J : Finset (ZMod (k + 2))} (hJ : J.Nonempty ∧ J ≠ Finset.univ) :
    (wheel k).prof (xJ J) = S (jList J) :=
  prof_xw (nodup_jList hJ)

/-- In a list in the order of a rank, the part before the first state that fails a test holds no
state of larger rank than a state that fails it. -/
theorem not_mem_takeWhile_of_rank {β : Type u} (ρ : β → ℕ) (P : β → Bool) {l : List β}
    (hl : l.Pairwise fun x y ↦ ρ x < ρ y) {a b : β} (ha : a ∈ l) (hPa : P a = false)
    (hab : ρ a < ρ b) :
    b ∉ l.takeWhile P := by
  induction l with
  | nil => simp
  | cons h tl ih =>
    obtain ⟨hh, htl⟩ := List.pairwise_cons.1 hl
    by_cases hP : P h = true
    · rw [List.takeWhile_cons_of_pos hP]
      have hah : a ≠ h := fun he ↦ by simp [he, hP] at hPa
      have ha' : a ∈ tl := (List.mem_cons.1 ha).resolve_left hah
      intro hb
      rcases List.mem_cons.1 hb with rfl | hb
      · have := hh a ha'
        omega
      · exact ih htl ha' hb
    · rw [List.takeWhile_cons_of_neg hP]
      simp

/-- The state `b_J` precedes every state outside `J` among the obligations of `x^J`. -/
theorem bJ_mem_takeWhile {J : Finset (ZMod (k + 2))} (hJ : J.Nonempty ∧ J ≠ Finset.univ) :
    bJ J ∈ (jList J).takeWhile fun a ↦ !decide (a ∉ J) := by
  have hb := (bJ_spec hJ).1
  rw [jList, List.takeWhile_append_of_pos fun a ha ↦ by simpa using (List.mem_filter.1 ha).2,
    List.takeWhile_cons_of_pos (by simpa using hb)]
  exact List.mem_append_right _ List.mem_cons_self

/-- The cases in which a state outside `J` precedes `b_J` among the obligations of `x^{J'}`. -/
theorem bJ_not_mem_takeWhile {J J' : Finset (ZMod (k + 2))} (hJ : J.Nonempty ∧ J ≠ Finset.univ)
    (hJ' : J'.Nonempty ∧ J' ≠ Finset.univ)
    (hC : (bJ J = bJ J' ∧ ∃ a ∈ J', a ∉ J) ∨ bJ J ∉ J' ∨
      (bJ J ∈ J' ∧ bJ J' ∈ J ∧ (bJ J).val < (bJ J').val)) :
    bJ J ∉ (jList J').takeWhile fun a ↦ !decide (a ∉ J) := by
  obtain ⟨hb, hb1, -⟩ := bJ_spec hJ
  obtain ⟨hb', -, hmin'⟩ := bJ_spec hJ'
  have key : ∀ a, a ∉ J → rank J' a < rank J' (bJ J) →
      bJ J ∉ (jList J').takeWhile fun a ↦ !decide (a ∉ J) := fun a ha hr ↦
    not_mem_takeWhile_of_rank (rank J') _ (pairwise_jList hJ')
      (mem_jList J' a) (by simpa using ha) hr
  rcases hC with ⟨hbb, a, haJ', haJ⟩ | hbJ' | ⟨hbJ', hb'J, hlt⟩
  · refine key a haJ ?_
    have hab : a ≠ bJ J' := fun h ↦ haJ (h ▸ hbb ▸ hb)
    rw [hbb, rank_bJ, rank_of_mem haJ' hab]
    have := (val_sub_pos hab).2
    omega
  · have hbne : bJ J ≠ bJ J' := fun h ↦ hbJ' (h ▸ hb')
    by_cases hsub : ∃ a ∈ J', a ∉ J
    · obtain ⟨a, haJ', haJ⟩ := hsub
      refine key a haJ ?_
      rw [rank_of_not_mem hbJ']
      have h1 := (val_sub_pos hbne).1
      by_cases hab : a = bJ J'
      · rw [hab, rank_bJ]
        omega
      · rw [rank_of_mem haJ' hab]
        have := (val_sub_pos hab).2
        omega
    · have ha' : bJ J - 1 ∉ J' := fun h ↦ hsub ⟨_, h, hb1⟩
      refine key (bJ J - 1) hb1 ?_
      rw [rank_of_not_mem hbJ', rank_of_not_mem ha', sub_right_comm]
      have := val_sub_one (sub_ne_zero.2 hbne)
      omega
  · have hbne : bJ J ≠ bJ J' := fun h ↦ by
      rw [h] at hlt
      omega
    have haJ' : bJ J - 1 ∈ J' := by_contra fun h ↦ by
      have := hmin' _ hbJ' h
      omega
    have hne : bJ J - 1 ≠ bJ J' := fun h ↦ hb1 (h ▸ hb'J)
    refine key (bJ J - 1) hb1 ?_
    rw [rank_of_mem haJ' hne, rank_of_mem hbJ' hbne, sub_right_comm]
    have := val_sub_one (sub_ne_zero.2 hbne)
    omega

/-! ### Failed scans: the lower bound -/

/-- The indices of the pairs for the failed scans: the sets `P ⊆ R`, the sets `O ⊊ R`, and the sets
`J ⊆ R` that are neither empty nor `R`. -/
abbrev FailedIndex (k : ℕ) : Type :=
  Finset (ZMod (k + 2)) ⊕ {O : Finset (ZMod (k + 2)) // O ≠ Finset.univ} ⊕
    {J : Finset (ZMod (k + 2)) // J.Nonempty ∧ J ≠ Finset.univ}

/-- There are `2 ^ (k + 2) - 1` sets `O ⊊ R`. -/
theorem card_ne_univ (k : ℕ) :
    Fintype.card {O : Finset (ZMod (k + 2)) // O ≠ Finset.univ} = 2 ^ (k + 2) - 1 := by
  have h : (Finset.univ.filter fun O : Finset (ZMod (k + 2)) ↦ O ≠ Finset.univ) =
      Finset.univ.erase Finset.univ := by
    ext O
    simp
  rw [Fintype.card_subtype, h, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_finset,
    ZMod.card]

/-- There are `2 ^ (k + 2) - 2` sets `J ⊆ R` that are neither empty nor `R`. -/
theorem card_proper (k : ℕ) :
    Fintype.card {J : Finset (ZMod (k + 2)) // J.Nonempty ∧ J ≠ Finset.univ} = 2 ^ (k + 2) - 2 := by
  have h : (Finset.univ.filter fun J : Finset (ZMod (k + 2)) ↦ J.Nonempty ∧ J ≠ Finset.univ) =
      (Finset.univ.erase ∅).erase Finset.univ := by
    ext J
    simp [Finset.nonempty_iff_ne_empty, and_comm]
  rw [Fintype.card_subtype, h,
    Finset.card_erase_of_mem
      (Finset.mem_erase.2 ⟨Finset.univ_nonempty.ne_empty, Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_finset, ZMod.card]
  rfl

/-- There are `3 · 2^{n-1} - 3` pairs for the failed scans. -/
theorem card_failedIndex (k : ℕ) : Fintype.card (FailedIndex k) = 3 * 2 ^ (k + 2) - 3 := by
  have h4 : 4 ≤ 2 ^ (k + 2) := by
    have := Nat.one_le_two_pow (n := k)
    rw [pow_add]
    omega
  rw [Fintype.card_sum, Fintype.card_sum, card_ne_univ, card_proper, Fintype.card_finset, ZMod.card]
  omega

/-- The first components of the pairs for the failed scans: `u_P`, `x_O` and `x^J`. -/
noncomputable def failedLeft : FailedIndex k → List Sym5
  | .inl P => uw P
  | .inr (.inl O) => xO O.1
  | .inr (.inr J) => xJ J.1

/-- The second components: `v_{R ∖ P}` beside `u_P`, `z_O` beside `x_O`, and `v_{R ∖ J} y_{{b_J}}`
beside `x^J`. -/
noncomputable def failedRight : FailedIndex k → List Sym5
  | .inl P => vw fun a ↦ decide (a ∉ P)
  | .inr (.inl O) => zw O.1
  | .inr (.inr J) => (vw fun a ↦ decide (a ∉ J.1)) ++ yw fun a ↦ decide (a = bJ J.1)

/-- The word `x^J v_{R ∖ J'} y_{{b_{J'}}}` is completely tokenizable when a state outside `J'`
precedes `b_{J'}` among the obligations of `x^J`. -/
theorem complete_xJ_cross {J J' : Finset (ZMod (k + 2))} (hJ : J.Nonempty ∧ J ≠ Finset.univ)
    (h : bJ J' ∉ (jList J).takeWhile fun a ↦ !decide (a ∉ J')) :
    (wheel k).Complete (xJ J ++ ((vw fun a ↦ decide (a ∉ J')) ++ yw fun a ↦ decide (a = bJ J'))) :=
  (complete_append_vw_yw (prof_xJ hJ) _ _).2 fun a ha ↦ by
    simpa using fun hab : a = bJ J' ↦ h (hab ▸ ha)

/-- Every nondeterministic automaton accepting the words that are not completely tokenizable has at
least `3 · 2^{n-1} - 3` states, where `n = k + 3`. -/
theorem card_ge_of_accepts_failed {σ : Type v} [Fintype σ] (N : NFA Sym5 σ)
    (hN : N.accepts = {w | ¬ (wheel k).Complete w}) : 3 * 2 ^ (k + 2) - 3 ≤ Fintype.card σ := by
  rw [← card_failedIndex k]
  refine card_le_of_fooling N hN failedLeft failedRight (fun i ↦ ?_) fun i j hne ↦ ?_
  · change ¬ (wheel k).Complete _
    rcases i with P | ⟨O, hO⟩ | ⟨J, hJ⟩
    · rw [failedLeft, failedRight, complete_uw_vw]
      rintro ⟨a, ha, h⟩
      simp [ha] at h
    · rw [failedLeft, failedRight, complete_append_zw (prof_xO O)]
      rintro ⟨a, ha, h⟩
      exact h (Finset.mem_toList.1 ha)
    · rw [failedLeft, failedRight, complete_append_vw_yw (prof_xJ hJ)]
      intro h
      simpa using h _ (bJ_mem_takeWhile hJ)
  · change ¬ ¬ (wheel k).Complete _ ∨ ¬ ¬ (wheel k).Complete _
    rw [not_not, not_not]
    rcases i with P | ⟨O, hO⟩ | ⟨J, hJ⟩ <;> rcases j with P' | ⟨O', hO'⟩ | ⟨J', hJ'⟩
    · rcases exists_mem_not_mem (fun h ↦ hne (congrArg Sum.inl h)) with ⟨a, ha, ha'⟩ | ⟨a, ha', ha⟩
      · exact Or.inl ((complete_uw_vw P _).2 ⟨a, ha, by simpa using ha'⟩)
      · exact Or.inr ((complete_uw_vw P' _).2 ⟨a, ha', by simpa using ha⟩)
    · exact Or.inr (complete_append_vw (prof_xO O') _)
    · exact Or.inr (complete_append_vw (prof_xJ hJ') _)
    · exact Or.inl (complete_append_vw (prof_xO O) _)
    · have hOO : O ≠ O' := fun h ↦ hne (by subst h; rfl)
      rcases exists_mem_not_mem hOO with ⟨a, ha, ha'⟩ | ⟨a, ha', ha⟩
      · exact Or.inl ((complete_append_zw (prof_xO O) O').2 ⟨a, Finset.mem_toList.2 ha, ha'⟩)
      · exact Or.inr ((complete_append_zw (prof_xO O') O).2 ⟨a, Finset.mem_toList.2 ha', ha⟩)
    · obtain ⟨a, ha⟩ := not_forall.1 fun h ↦ hO (Finset.eq_univ_iff_forall.2 h)
      exact Or.inr ((complete_append_zw (prof_xJ hJ') O).2 ⟨a, mem_jList J' a, ha⟩)
    · exact Or.inl (complete_append_vw (prof_xJ hJ) _)
    · obtain ⟨a, ha⟩ := not_forall.1 fun h ↦ hO' (Finset.eq_univ_iff_forall.2 h)
      exact Or.inl ((complete_append_zw (prof_xJ hJ) O').2 ⟨a, mem_jList J a, ha⟩)
    · have hJJ : J ≠ J' := fun h ↦ hne (by subst h; rfl)
      have left : ((bJ J' = bJ J ∧ ∃ a ∈ J, a ∉ J') ∨ bJ J' ∉ J ∨
          (bJ J' ∈ J ∧ bJ J ∈ J' ∧ (bJ J').val < (bJ J).val)) →
          (wheel k).Complete
            (failedLeft (.inr (.inr ⟨J, hJ⟩)) ++ failedRight (.inr (.inr ⟨J', hJ'⟩))) :=
        fun hC ↦ complete_xJ_cross hJ (bJ_not_mem_takeWhile hJ' hJ hC)
      have right : ((bJ J = bJ J' ∧ ∃ a ∈ J', a ∉ J) ∨ bJ J ∉ J' ∨
          (bJ J ∈ J' ∧ bJ J' ∈ J ∧ (bJ J).val < (bJ J').val)) →
          (wheel k).Complete
            (failedLeft (.inr (.inr ⟨J', hJ'⟩)) ++ failedRight (.inr (.inr ⟨J, hJ⟩))) :=
        fun hC ↦ complete_xJ_cross hJ' (bJ_not_mem_takeWhile hJ hJ' hC)
      by_cases hbb : bJ J = bJ J'
      · rcases exists_mem_not_mem hJJ with ⟨a, ha, ha'⟩ | ⟨a, ha', ha⟩
        · exact Or.inl (left (Or.inl ⟨hbb.symm, a, ha, ha'⟩))
        · exact Or.inr (right (Or.inl ⟨hbb, a, ha', ha⟩))
      · by_cases h1 : bJ J ∈ J'
        · by_cases h2 : bJ J' ∈ J
          · rcases Nat.lt_trichotomy (bJ J).val (bJ J').val with h | h | h
            · exact Or.inr (right (Or.inr (Or.inr ⟨h1, h2, h⟩)))
            · exact absurd (ZMod.val_injective _ h) hbb
            · exact Or.inl (left (Or.inr (Or.inr ⟨h2, h1, h⟩)))
          · exact Or.inl (left (Or.inr (Or.inl h2)))
        · exact Or.inr (right (Or.inr (Or.inl h1)))

/-! ### Small instances -/

/-- For `n = 3` the scan of `c!` emits `c` and halts at `!`, which has no transition from `p₀`. -/
example : (wheel 0).tok [.c, .bang] = [((), 1)] := by decide

/-- For `n = 3` the word `rrc` is one token, and the scan of `cd` halts at `d`. -/
example : (wheel 0).tok [.r, .r, .c] = [((), 3)] ∧ (wheel 0).tok [.c, .d] = [((), 1)] := by decide

/-- For `n = 4` the word `ccdr` is one token: its path stands in `g` after `c`, after `ccd` and at
the end. -/
example : (wheel 1).tok [.c, .c, .d, .r] = [((), 4)] := by decide

/-- For `n = 4` the word `c y_∅ = crrr` is completely tokenizable, and `cc y_R` is not: its
obligation `p₁` is in `R`. -/
example : (wheel 1).Complete ([.c] ++ yw (k := 1) fun _ ↦ false) ∧
    ¬ (wheel 1).Complete ([.c, .c] ++ yw (k := 1) fun _ ↦ true) := by
  decide

/-! ### Proposition 6 -/

/-- Proposition 6 (A larger lower bound over five symbols), for `n = k + 3`. The token automaton
`wheel k` over five symbols has `n` states, all of them live; every nondeterministic automaton
accepting its completely tokenizable words has at least `2 ^ n` states, and every nondeterministic
automaton accepting the words it does not tokenize completely has at least `3 · 2^{n-1} - 3`. -/
theorem proposition_6 (k : ℕ) :
    Fintype.card Sym5 = 5 ∧ Fintype.card (St k) = k + 3 ∧ (∀ q, (wheel k).Live q) ∧
      (∀ (σ : Type v) [Fintype σ] (N : NFA Sym5 σ),
        N.accepts = {w | (wheel k).Complete w} → 2 ^ (k + 3) ≤ Fintype.card σ) ∧
      ∀ (σ : Type v) [Fintype σ] (N : NFA Sym5 σ),
        N.accepts = {w | ¬ (wheel k).Complete w} → 3 * 2 ^ (k + 2) - 3 ≤ Fintype.card σ :=
  ⟨card_sym5, card_st k, live_wheel, fun _ _ N hN ↦ card_ge_of_accepts_complete N hN,
    fun _ _ N hN ↦ card_ge_of_accepts_failed N hN⟩

/-- Proposition 6 as stated: for every `n ≥ 3` there is a token automaton with `n` states, all of
them live, over five symbols such that every nondeterministic automaton accepting its completely
tokenizable words has at least `2 ^ n` states, and every one accepting the words it does not
tokenize completely has at least `3 · 2^{n-1} - 3`. -/
theorem proposition_6_exists (n : ℕ) (hn : 3 ≤ n) :
    ∃ (Q : Type) (_ : Fintype Q) (A : Automaton Sym5 Q Unit),
      Fintype.card Sym5 = 5 ∧ Fintype.card Q = n ∧ (∀ q, A.Live q) ∧
        (∀ (σ : Type v) [Fintype σ] (N : NFA Sym5 σ),
          N.accepts = {w | A.Complete w} → 2 ^ n ≤ Fintype.card σ) ∧
        ∀ (σ : Type v) [Fintype σ] (N : NFA Sym5 σ),
          N.accepts = {w | ¬ A.Complete w} → 3 * 2 ^ (n - 1) - 3 ≤ Fintype.card σ := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  exact ⟨St k, inferInstance, wheel k, proposition_6 k⟩

end Five

end SplitPoints
