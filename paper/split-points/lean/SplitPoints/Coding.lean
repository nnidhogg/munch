module

public import SplitPoints.Reduction

/-!
# The coding of Theorem 6 over three symbols

Section 5, the coding in the proof of Theorem 6: the six symbols of the reduction are coded over the
three symbols `0`, `1` and `#` by a prefix-free code, the coded automaton spells every code word
along a path of transitions and accepts the single symbol `0` as one further discarded token, and
its scanner follows the scanner over six symbols. In the coded automata `#` is again safe modulo the
discarded kind exactly when no word is accepted by every `Aᵢ`.
-/

@[expose] public section

namespace SplitPoints

namespace Coding

open Automaton Reduction

universe u v w

/-- The three symbols `0`, `1` and `#`. -/
inductive Tri
  | zero | one | hash
  deriving DecidableEq

/-- The code: `#` is kept, `$` becomes `1`, and `0`, `1`, `x`, `[` become `000`, `001`, `010`,
`011`. -/
def code : Sym → List Tri
  | .hash => [.hash]
  | .dollar => [.one]
  | .zero => [.zero, .zero, .zero]
  | .one => [.zero, .zero, .one]
  | .x => [.zero, .one, .zero]
  | .lb => [.zero, .one, .one]

/-- The map `φ` on words: the concatenation of the code words of the symbols. -/
local notation "φ" z:max => List.flatMap code z

/-- No code word is empty. -/
theorem code_ne (s : Sym) : code s ≠ [] := by cases s <;> simp [code]

/-- None of the six images is a prefix of another. -/
theorem code_prefix_free {s s' : Sym} {U V : List Tri} (h : code s ++ U <+: code s' ++ V) :
    s = s' := by
  cases s <;> cases s' <;> first | rfl | simp [code] at h

/-- If `φ(a)` is a prefix of `φ(b) r` then `a` is a prefix of `b` or properly extends `b`. -/
theorem prefix_of_phi_prefix {a b : List Sym} {r : List Tri} (h : φ a <+: φ b ++ r) :
    a <+: b ∨ ∃ s, s ≠ [] ∧ a = b ++ s := by
  induction a generalizing b with
  | nil => exact Or.inl List.nil_prefix
  | cons s a ih =>
    cases b with
    | nil => exact Or.inr ⟨s :: a, List.cons_ne_nil s a, rfl⟩
    | cons s' b =>
      rw [List.flatMap_cons, List.flatMap_cons, List.append_assoc] at h
      obtain rfl := code_prefix_free h
      rcases ih ((List.prefix_append_right_inj _).1 h) with hp | ⟨t, ht, rfl⟩
      · exact Or.inl ((List.cons_prefix_cons).2 ⟨rfl, hp⟩)
      · exact Or.inr ⟨t, ht, rfl⟩

/-- An occurrence of `#` in `φ(z)` is the image of an occurrence of `#` in `z`. -/
theorem hash_in_phi {z : List Sym} {j : ℕ} (h : (φ z)[j]? = some .hash) :
    ∃ z₁ z₂, z = z₁ ++ .hash :: z₂ ∧ j = (φ z₁).length := by
  induction z generalizing j with
  | nil => simp at h
  | cons s z ih =>
    rw [List.flatMap_cons] at h
    by_cases hj : j < (code s).length
    · rw [List.getElem?_append_left hj] at h
      have hs : s = .hash ∧ j = 0 := by
        cases s <;> rcases j with _ | _ | _ | j <;> simp [code] at h hj ⊢
      obtain ⟨rfl, rfl⟩ := hs
      exact ⟨[], z, rfl, rfl⟩
    · rw [List.getElem?_append_right (Nat.le_of_not_lt hj)] at h
      obtain ⟨z₁, z₂, rfl, hj'⟩ := ih h
      refine ⟨s :: z₁, z₂, rfl, ?_⟩
      simp only [List.flatMap_cons, List.length_append] at hj' ⊢
      omega

/-- The proper prefixes of the code words: the empty word, `0`, `00` and `01`. -/
inductive Pfx
  | e | p0 | p00 | p01

/-- The word a proper prefix stands for. -/
def Pfx.word : Pfx → List Tri
  | .e => []
  | .p0 => [.zero]
  | .p00 => [.zero, .zero]
  | .p01 => [.zero, .one]

section Coded

variable {σ : Type v} {κ : Type w} (A : Automaton Sym σ κ) (kD : κ)

/-- The transitions of the coded automaton. A state is a state of the source automaton together with
the part of a code word read from it. Every transition on `0`, `1`, `x` or `[` is replaced with a
path that spells its code word, the paths out of one state share their common prefixes, and every
transition on `$` is labeled `1`. -/
def codedStep : σ × Pfx → Tri → Option (σ × Pfx)
  | (q, .e), .hash => (A.step q .hash).map (·, .e)
  | (q, .e), .one => (A.step q .dollar).map (·, .e)
  | (q, .e), .zero =>
    if (A.step q .zero).isSome ∨ (A.step q .one).isSome ∨
      (A.step q .x).isSome ∨ (A.step q .lb).isSome then
      some (q, .p0)
    else none
  | (q, .p0), .zero =>
    if (A.step q .zero).isSome ∨ (A.step q .one).isSome then some (q, .p00) else none
  | (q, .p0), .one => if (A.step q .x).isSome ∨ (A.step q .lb).isSome then some (q, .p01) else none
  | (q, .p00), .zero => (A.step q .zero).map (·, .e)
  | (q, .p00), .one => (A.step q .one).map (·, .e)
  | (q, .p01), .zero => (A.step q .x).map (·, .e)
  | (q, .p01), .one => (A.step q .lb).map (·, .e)
  | _, _ => none

variable [DecidablePred (· = A.init)]

/-- The accepting map of the coded automaton: the states of the source automaton keep their kinds,
and the state that `0` leads to from the initial state accepts with the discarded kind. -/
def codedAccept : σ × Pfx → Option κ
  | (q, .e) => A.accept q
  | (q, .p0) => if q = A.init then some kD else none
  | _ => none

/-- The coded automaton: its tokens are the images `φ(t)` of the tokens `t` of the source automaton,
each with the kind of `t`, and the single symbol `0` with the discarded kind. -/
def coded : Automaton Tri (σ × Pfx) κ where
  step := codedStep A
  init := (A.init, .e)
  accept := codedAccept A kD

/-- A code word leads where its symbol leads. -/
theorem run_code (q : σ) (s : Sym) :
    (coded A kD).run (q, .e) (code s) = (A.step q s).map (·, .e) := by
  cases s <;> cases h : A.step q _ <;> simp [code, run_cons, coded, codedStep, h]

/-- The coded automaton's run from `(q, e)` on `φ(z)` is the source automaton's run from `q` on `z`,
paired with the empty prefix `e`. -/
theorem run_phi (q : σ) (z : List Sym) :
    (coded A kD).run (q, .e) (φ z) = (A.run q z).map (·, .e) := by
  induction z generalizing q with
  | nil => rfl
  | cons s z ih =>
    rw [List.flatMap_cons, run_append, run_code, run_cons]
    cases A.step q s with
    | none => rfl
    | some r => exact ih r

/-- A run of the coded automaton reads the image of a run of the source automaton and then part of a
code word. -/
theorem run_decode {q q' : σ} {p : Pfx} {u : List Tri}
    (h : (coded A kD).run (q, .e) u = some (q', p)) :
    ∃ z, A.run q z = some q' ∧ u = φ z ++ p.word := by
  induction u using List.reverseRecOn generalizing q' p with
  | nil =>
    cases Option.some.inj h
    exact ⟨[], rfl, rfl⟩
  | append_singleton u a ih =>
    obtain ⟨⟨q₁, p₁⟩, h₁, h₂⟩ := (coded A kD).run_append_eq_some.1 h
    obtain ⟨r, hr, hnil⟩ := (coded A kD).run_cons_eq_some.1 h₂
    cases Option.some.inj hnil
    obtain ⟨z, hz, rfl⟩ := ih h₁
    have key : ∀ s, (A.step q₁ s).map (·, Pfx.e) = some (q', p) →
      p = .e ∧ A.run q (z ++ [s]) = some q' := by
      intro s hs
      obtain ⟨r', hr', heq⟩ := Option.map_eq_some_iff.1 hs
      cases heq
      exact ⟨rfl, A.run_append_eq_some.2 ⟨q₁, hz, A.run_cons_eq_some.2 ⟨_, hr', rfl⟩⟩⟩
    change codedStep A (q₁, p₁) a = some (q', p) at hr
    cases p₁ <;> cases a <;> simp only [codedStep] at hr
    · split at hr
      · cases Option.some.inj hr
        exact ⟨z, hz, by simp [Pfx.word]⟩
      · cases hr
    · obtain ⟨rfl, hk⟩ := key _ hr
      exact ⟨_, hk, by simp [Pfx.word, code]⟩
    · obtain ⟨rfl, hk⟩ := key _ hr
      exact ⟨_, hk, by simp [Pfx.word, code]⟩
    · split at hr
      · cases Option.some.inj hr
        exact ⟨z, hz, by simp [Pfx.word]⟩
      · cases hr
    · split at hr
      · cases Option.some.inj hr
        exact ⟨z, hz, by simp [Pfx.word]⟩
      · cases hr
    · cases hr
    · obtain ⟨rfl, hk⟩ := key _ hr
      exact ⟨_, hk, by simp [Pfx.word, code]⟩
    · obtain ⟨rfl, hk⟩ := key _ hr
      exact ⟨_, hk, by simp [Pfx.word, code]⟩
    · cases hr
    · obtain ⟨rfl, hk⟩ := key _ hr
      exact ⟨_, hk, by simp [Pfx.word, code]⟩
    · obtain ⟨rfl, hk⟩ := key _ hr
      exact ⟨_, hk, by simp [Pfx.word, code]⟩
    · cases hr

/-- The tokens of the coded automaton, provided no transition of the source automaton leads to its
initial state: a word accepted from the initial state is the image of a token of the same kind or
the single symbol `0`. -/
theorem accept_decode (h0 : ∀ q a, A.step q a ≠ some A.init) {u : List Tri} {q' : σ × Pfx} {t : κ}
    (hrun : (coded A kD).run (coded A kD).init u = some q')
    (hacc : (coded A kD).accept q' = some t) :
    (∃ z q, u = φ z ∧ A.run A.init z = some q ∧ A.accept q = some t) ∨ (u = [.zero] ∧ t = kD) := by
  obtain ⟨q₁, p⟩ := q'
  obtain ⟨z, hz, rfl⟩ := run_decode A kD hrun
  change codedAccept A kD (q₁, p) = some t at hacc
  cases p <;> simp only [codedAccept] at hacc
  · exact Or.inl ⟨z, q₁, by simp [Pfx.word], hz, hacc⟩
  · split at hacc
    · next hq =>
      subst hq
      cases eq_nil_of_run_init h0 hz
      exact Or.inr ⟨rfl, (Option.some.inj hacc).symm⟩
    · cases hacc
  · cases hacc
  · cases hacc

theorem match_decode (h0 : ∀ q a, A.step q a ≠ some A.init) {X : List Tri} {n : ℕ} {t : κ}
    (hm : (coded A kD).Match X n t) :
    (∃ z q, z ≠ [] ∧ X.take n = φ z ∧ A.run A.init z = some q ∧ A.accept q = some t) ∨
      (n = 1 ∧ X.take n = [.zero] ∧ t = kD) := by
  obtain ⟨hn, hlen, q', hrun, hacc⟩ := hm
  have hl : (X.take n).length = n := by rw [List.length_take, Nat.min_eq_left hlen]
  rcases accept_decode A kD h0 hrun hacc with ⟨z, q, hX, hz, hq⟩ | ⟨hX, ht⟩
  · refine Or.inl ⟨z, q, ?_, hX, hz, hq⟩
    rintro rfl
    rw [hX] at hl
    exact absurd hl.symm (Nat.ne_of_gt hn)
  · rw [hX] at hl
    exact Or.inr ⟨hl.symm, hX, ht⟩

/-- The coded scanner follows the scanner of the source automaton, provided no transition of the
source automaton leads to its initial state and each of the symbols `0`, `1`, `x` and `[` is a
token. -/
theorem follows_coded (h0 : ∀ q a, A.step q a ≠ some A.init)
    (h1 : ∀ s, s ≠ .hash → s ≠ .dollar → ∃ q t, A.step A.init s = some q ∧ A.accept q = some t) :
    Follows A (coded A kD) code .hash where
  code_ne := code_ne
  code_hash := rfl
  token := fun {z q t} hrun hacc ↦
    ⟨(q, .e), (run_phi A kD A.init z).trans (by rw [hrun]; rfl), hacc⟩
  longest := fun {z k t} hd hl r ↦ by
    obtain ⟨hk, hkl, qa, hrun, hacc⟩ := hl.1
    have hz : φ z = φ (z.take k) ++ φ (z.drop k) := by
      rw [← List.flatMap_append, List.take_append_drop]
    have hpos : 0 < (φ (z.take k)).length := by
      cases hzk : z.take k with
      | nil =>
        have := congrArg List.length hzk
        rw [List.length_take, List.length_nil] at this
        omega
      | cons s l =>
        have := List.length_pos_iff.2 (code_ne s)
        rw [List.flatMap_cons, List.length_append]
        omega
    refine ⟨⟨hpos, ?_, (qa, .e), ?_, hacc⟩, fun n t' hm ↦ ?_⟩
    · rw [hz, List.length_append, List.length_append]
      omega
    · rw [hz, List.append_assoc, List.take_left]
      exact (run_phi A kD A.init (z.take k)).trans (by rw [hrun]; rfl)
    · rcases match_decode A kD h0 hm with ⟨z', q', hz', hX, hrun', hacc'⟩ | ⟨hn, _, _⟩
      · have hn : n = (φ z').length := by rw [← hX, List.length_take, Nat.min_eq_left hm.le_length]
        have hpre : φ z' <+: φ z ++ r := hX ▸ List.take_prefix _ _
        rcases prefix_of_phi_prefix hpre with hp | ⟨s, hs, rfl⟩
        · have hm' : A.Match z z'.length t' :=
            ⟨List.length_pos_iff.2 hz', hp.length_le, q',
              by rwa [← List.prefix_iff_eq_take.1 hp], hacc'⟩
          have hle := hl.2 _ _ hm'
          have htake : z.take k = z' ++ (z.drop z'.length).take (k - z'.length) := by
            conv => lhs; rw [show k = z'.length + (k - z'.length) by omega, List.take_add]
            rw [← List.prefix_iff_eq_take.1 hp]
          rw [hn, htake, List.flatMap_append, List.length_append]
          omega
        · rw [hd.run_append hs] at hrun'
          cases hrun'
      · omega
  halt := fun {z} hz hd hno r n t hm ↦ by
    rcases match_decode A kD h0 hm with ⟨z', q', hz', hX, hrun', hacc'⟩ | ⟨rfl, hX, _⟩
    · have hpre : φ z' <+: φ z ++ r := hX ▸ List.take_prefix _ _
      rcases prefix_of_phi_prefix hpre with hp | ⟨s, hs, rfl⟩
      · exact hno z'.length t
          ⟨List.length_pos_iff.2 hz', hp.length_le, q',
            by rwa [← List.prefix_iff_eq_take.1 hp], hacc'⟩
      · rw [hd.run_append hs] at hrun'
        cases hrun'
    · cases z with
      | nil => exact hz rfl
      | cons s z =>
        have hs : s ≠ .hash ∧ s ≠ .dollar := by
          cases s <;> simp [code] at hX ⊢
        obtain ⟨q, t', hq, hacc⟩ := h1 s hs.1 hs.2
        exact hno 1 t' (matchFrom_cons.2 ⟨q, hq, Or.inl ⟨rfl, hacc⟩⟩)
  inside := fun {X n t j} hm hj hjn hX ↦ by
    rcases match_decode A kD h0 hm with ⟨z, q, _, hXz, hrun, hacc⟩ | ⟨hn, _, _⟩
    · have hj' : (φ z)[j]? = some .hash := by
        rw [← hXz, List.getElem?_take_of_lt hjn]
        exact hX
      obtain ⟨z₁, z₂, rfl, hlen⟩ := hash_in_phi hj'
      refine ⟨z₁, z₂, q, hXz, hrun, hacc, ?_, hlen⟩
      rintro rfl
      simp at hlen
      omega
    · omega

/-- The tokens of the coded automaton are exactly the images of the tokens of the source automaton,
with their kinds, and the single symbol `0` with the discarded kind, provided no transition of the
source automaton leads to its initial state and `0` is a token of the source automaton. -/
theorem coded_token_iff (h0 : ∀ q a, A.step q a ≠ some A.init)
    (hzero : (A.step A.init .zero).isSome) (u : List Tri) (t : κ) :
    (∃ q', (coded A kD).run (coded A kD).init u = some q' ∧ (coded A kD).accept q' = some t) ↔
      (∃ z q, u = φ z ∧ A.run A.init z = some q ∧
        A.accept q = some t) ∨ (u = [.zero] ∧ t = kD) := by
  constructor
  · rintro ⟨q', hrun, hacc⟩
    exact accept_decode A kD h0 hrun hacc
  · rintro (⟨z, q, rfl, hrun, hacc⟩ | ⟨rfl, rfl⟩)
    · exact ⟨(q, .e), (run_phi A kD A.init z).trans (by rw [hrun]; rfl), hacc⟩
    · exact ⟨(A.init, .p0),
        by simp [coded, run_cons, codedStep, hzero], by simp [coded, codedAccept]⟩

end Coded

/-! ### Theorem 6, the coded automata over three symbols -/

section Main

variable {m : ℕ} {Q : Fin m → Type u} (D : ∀ i, DFA (Q i))

/-- Equality with the initial state `q₀` is decidable. -/
instance decInit (two : Bool) {κ : Type w} (kK kD : κ) :
    DecidablePred (· = (red D two kK kD).init) := fun q ↦
  match q with
  | .q0 => isTrue rfl
  | .h _ => isFalse (fun h ↦ by cases h)
  | .g => isFalse (fun h ↦ by cases h)
  | .gc _ => isFalse (fun h ↦ by cases h)
  | .c _ _ => isFalse (fun h ↦ by cases h)
  | .fK _ => isFalse (fun h ↦ by cases h)
  | .fD => isFalse (fun h ↦ by cases h)
  | .f => isFalse (fun h ↦ by cases h)

/-- The coded automaton with the kept kind `K` and the discarded kind `D`. -/
abbrev codedTwo : Automaton Tri (St Q true × Pfx) Kind := coded (twoKind D) .D

/-- The coded automaton with the single kind, in which the symbol `1` is no token. -/
abbrev codedOne : Automaton Tri (St Q false × Pfx) Unit := coded (oneKind D) ()

/-- With `m ≥ 1` the coded automaton of either reduction automaton follows it. -/
theorem follows_coded_red (hm : 0 < m) (two : Bool) {κ : Type w} (kK kD : κ) :
    Follows (red D two kK kD) (coded (red D two kK kD) kD) code .hash := by
  refine follows_coded _ kD (fun q a ↦ step_ne_init D two q a) (fun s h₁ h₂ ↦ ?_)
  cases s
  · exact ⟨.fD, kD, rfl, rfl⟩
  · exact ⟨.fD, kD, rfl, rfl⟩
  · exact ⟨.h ⟨0, hm⟩, kD, by simp [red, Reduction.step, hm], rfl⟩
  · exact absurd rfl h₂
  · exact ⟨.g, kD, rfl, rfl⟩
  · exact absurd rfl h₁

/-- **Theorem 6, the coded automaton with two kinds, complete tokenization**. Each of the three
symbols is a token, so every input over the three symbols is completely tokenizable. -/
theorem codedTwo_complete (w : List Tri) : (codedTwo D).Complete w := by
  refine complete_of_symbols (A := codedTwo D) (fun a ↦ ?_) w
  cases a
  · exact ⟨(.q0, .p0), .D, rfl, rfl⟩
  · exact ⟨(.fK rfl, .e), .K, rfl, rfl⟩
  · exact ⟨(.fD, .e), .D, rfl, rfl⟩

/-- **Theorem 6, the coded automaton with two kinds, the witness**. If `y` is accepted by every `Aᵢ`
then `φ([ # xᵐ y $)` is completely tokenizable with `#` at the cut `3`, its kept stream is empty,
the left chunk `011` has the empty kept stream and the right chunk `φ(# xᵐ y $)` has the kept stream
`(K, 1)`. -/
theorem codedTwo_witness (hm : 0 < m) {y : List Bool} (hy : ∀ i, (D i).Accepts y) :
    (codedTwo D).Complete (φ (wrapper m y)) ∧ (φ (wrapper m y))[3]? = some .hash ∧
      (φ (wrapper m y)).take 3 = [.zero, .one, .one] ∧ (φ (wrapper m y)).drop 3 = φ (chunk m y) ∧
      kept (· = Kind.D) ((codedTwo D).tok (φ (wrapper m y))) = [] ∧
      kept (· = Kind.D) ((codedTwo D).tok [.zero, .one, .one]) = [] ∧
      kept (· = Kind.D) ((codedTwo D).tok (φ (chunk m y))) = [(.K, 1)] := by
  have F := follows_coded_red D hm true Kind.K Kind.D
  have htw := F.tok_wrapper D true Kind.K Kind.D y
  have htl := F.tok_lb D true Kind.K Kind.D
  have hk := F.kept_chunk D Kind.K Kind.D (· = Kind.D) rfl (by decide) hy
  refine ⟨by simp [Complete, con, htw], rfl, rfl, rfl, ?_, ?_, hk⟩
  · rw [htw]
    rfl
  · exact (congrArg _ htl).trans rfl

/-- **Theorem 6, the coded automaton with two kinds**. For `m ≥ 1`, in the coded automaton over
three symbols with the kept kind `K` and the discarded kind `D`, the symbol `#` is safe modulo `{D}`
exactly when no word is accepted by every `Aᵢ`. -/
theorem codedTwo_safeMod_iff (hm : 0 < m) :
    (codedTwo D).SafeMod (· = Kind.D) .hash ↔ ¬ ∃ y, ∀ i, (D i).Accepts y := by
  constructor
  · rintro hs ⟨y, hy⟩
    exact (follows_coded_red D hm true Kind.K Kind.D).not_safeMod_two D Kind.K Kind.D
      (· = Kind.D) rfl (by decide) hy hs
  · exact (follows_coded_red D hm true Kind.K Kind.D).safeMod D true Kind.K Kind.D (· = Kind.D) rfl

/-- **Theorem 6, the coded automaton with a single kind, the witness**. If `y` is accepted by every
`Aᵢ` then `φ([ # xᵐ y $)` is completely tokenizable with `#` at the cut `3`, and its right chunk
`φ(# xᵐ y $)` is not completely tokenizable. -/
theorem codedOne_witness (hm : 0 < m) {y : List Bool} (hy : ∀ i, (D i).Accepts y) :
    (codedOne D).Complete (φ (wrapper m y)) ∧ (φ (wrapper m y))[3]? = some .hash ∧
      (φ (wrapper m y)).drop 3 = φ (chunk m y) ∧ ¬ (codedOne D).Complete (φ (chunk m y)) := by
  have F := follows_coded_red D hm false () ()
  have htw := F.tok_wrapper D false () () y
  exact ⟨by simp [Complete, con, htw], rfl, rfl, F.not_complete_chunk D () () hy⟩

/-- **Theorem 6, the coded automaton with a single kind**. For `m ≥ 1`, in the coded automaton over
three symbols with the single kind, which is discarded, the symbol `#` is safe modulo the set of all
kinds exactly when no word is accepted by every `Aᵢ`. -/
theorem codedOne_safeMod_iff (hm : 0 < m) :
    (codedOne D).SafeMod (fun _ ↦ True) .hash ↔ ¬ ∃ y, ∀ i, (D i).Accepts y := by
  constructor
  · rintro hs ⟨y, hy⟩
    exact (follows_coded_red D hm false () ()).not_safeMod_one D () () (fun _ ↦ True) hy hs
  · exact (follows_coded_red D hm false () ()).safeMod D false () () (fun _ ↦ True) trivial

/-- In the coded automaton with the single kind the symbol `1` is no token, and not every input is
completely tokenizable. -/
theorem codedOne_not_complete : ¬ (codedOne D).Complete [.one] := by
  have h : (codedOne D).tok [.one] = [] := by
    refine tok_of_no_match fun n t hm ↦ ?_
    obtain ⟨q', hq', _⟩ := matchFrom_cons.1 hm
    cases hq'
  rw [Complete, con, h]
  simp

end Main

/-! ### A closed instance -/

section Instance

/-- Where the automaton accepts every word, the coded wrapper `011 # 010 1` is one discarded token,
its left chunk `011` is one discarded token, and its right chunk ends with the kept token `1`. -/
theorem trivial_accepts_tok :
    (codedTwo (trivialFamily true)).tok (φ (wrapper 1 [])) = [(.D, 8)] ∧
      (codedTwo (trivialFamily true)).tok [.zero, .one, .one] = [(.D, 3)] ∧
      (codedTwo (trivialFamily true)).tok (φ (chunk 1 [])) = [(.D, 1), (.D, 3), (.K, 1)] ∧
      (codedOne (trivialFamily true)).tok (φ (chunk 1 [])) = [((), 1), ((), 3)] := by
  decide

/-- Where the automaton accepts no word, the right chunk ends with a coded tester. The single symbol
`0` is a token: the input `0 #` scans as two tokens, while `0 0 1` is the image of the token `1`. -/
theorem trivial_rejects_tok :
    (codedTwo (trivialFamily false)).tok (φ (chunk 1 [])) = [(.D, 1), (.D, 4)] ∧
      (codedTwo (trivialFamily false)).tok [.zero, .hash] = [(.D, 1), (.D, 1)] ∧
      (codedTwo (trivialFamily false)).tok [.zero, .zero, .one] = [(.D, 3)] := by
  decide

/-- Where the automaton accepts no word, `#` is safe modulo `{D}` in the coded automaton with two
kinds. -/
theorem trivial_rejects_safe : (codedTwo (trivialFamily false)).SafeMod (· = Kind.D) .hash :=
  (codedTwo_safeMod_iff _ Nat.one_pos).2 fun ⟨y, hy⟩ ↦ trivialDFA_rejects y (hy 0)

/-- Where the automaton accepts every word, `#` is not safe modulo `{D}` in the coded automaton with
two kinds. -/
theorem trivial_accepts_not_safe : ¬ (codedTwo (trivialFamily true)).SafeMod (· = Kind.D) .hash :=
  fun h ↦ (codedTwo_safeMod_iff _ Nat.one_pos).1 h ⟨[], fun _ ↦ rfl⟩

end Instance

end Coding

end SplitPoints
