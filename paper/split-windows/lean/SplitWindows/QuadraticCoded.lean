module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.IntervalCases
public import SplitWindows.Coding
public import SplitWindows.Quadratic

/-!
# The quadratic family of Theorem 13, coded

The quadratic family of Theorem 13 (A given window), coded over three and over two symbols. Every
state of the four-symbol automaton reads the codewords of its symbols through a trie of fresh
states. Over three symbols, with `x`, `y`, `a`, `b` written `2`, `1`, `00`, `010`, the automaton has
`3 (r + s) + 3` states, all live, and a shortest completely tokenizable input that refutes the
origin `0` of the window `21` has `2 + (2 r + 1) s` bytes. Over two symbols, with the codewords `1`,
`01`, `0000`, `00100`, it has `6 (r + s) + 5` states, all live, and a shortest input that refutes
the origin `0` of the window `101` has `3 + (4 r + 1) s` bytes. In both, the coded window occurs in
a completely tokenizable input only as the coding of an occurrence of `x y`.
-/

@[expose] public section

namespace SplitWindows

namespace Quadratic

open SplitPoints SplitPoints.Automaton

variable {r s : ℕ}

/-! ### The tries under the states, for a code given by an encoding -/

/-- The symbols a state reads. -/
def reads : St r s → List Letter
  | .root => [.x, .y]
  | .A => [.y]
  | .D => []
  | .P _ => [.a, .b]
  | .C _ => [.a, .b]

/-- A symbol is among those a state reads exactly when the state has a transition on it. -/
theorem mem_reads {q : St r s} {g : Letter} : g ∈ reads q ↔ ∃ q', (aut r s).step q g = some q' := by
  cases q <;> cases g <;>
    simp only [reads, aut, List.mem_cons, List.not_mem_nil, reduceCtorEq, or_self, or_true,
    or_false, false_iff, true_iff, not_exists, not_false_eq_true, implies_true, Option.some.injEq,
    exists_eq']
  split <;> exact ⟨_, rfl⟩

/-- Every sum over the states, kind by kind. -/
theorem sum_st (f : St r s → ℕ) :
    ∑ q, f q = f .root + f .A + f .D + ∑ i, f (.P i) + ∑ j, f (.C j) := by
  rw [Fintype.sum_equiv stEquiv f (f ∘ stEquiv.symm) (fun q ↦ by simp), Fintype.sum_sum_type,
    Fintype.sum_sum_type, Fin.sum_univ_three]
  rfl

section Encoding

variable {β : Type} [DecidableEq β] {enc : Letter → List β}

/-- The states of the trie under a state: the nonempty proper prefixes of the codewords of the
symbols it reads, listed with repetitions. -/
def trieList (enc : Letter → List β) (q : St r s) : List (List β) :=
  (reads q).flatMap fun g ↦ (enc g).inits.filter fun p ↦ p ≠ [] ∧ p ≠ enc g

/-- For an injective code, the states of the trie under `q` are exactly the words of
`trieList enc q`. -/
theorem inner_iff (hinj : Function.Injective enc) {q : St r s} {p : List β} :
    (aut r s).Inner (decOfEnc enc) q p ↔ p ∈ (trieList enc q).toFinset := by
  simp only [Inner, trieList, List.mem_toFinset, List.mem_flatMap, List.mem_filter, List.mem_inits,
    decide_eq_true_eq]
  constructor
  · rintro ⟨hp, k, g, q', hk, hg, hpre, hne⟩
    obtain rfl := (decOfEnc_eq_some hinj).1 hk
    exact ⟨g, mem_reads.2 ⟨q', hg⟩, hpre, hp, hne⟩
  · rintro ⟨g, hg, hpre, hp, hne⟩
    obtain ⟨q', hq'⟩ := mem_reads.1 hg
    exact ⟨hp, enc g, g, q', (decOfEnc_eq_some hinj).2 rfl, hq', hpre, hne⟩

omit [DecidableEq β] in
/-- For an injective code, there are finitely many trie states under each state. -/
theorem finite_inner (hinj : Function.Injective enc) (q : St r s) :
    Finite {p // (aut r s).Inner (decOfEnc enc) q p} := by
  classical
  exact Finite.of_equiv {p // p ∈ (trieList enc q).toFinset}
    (Equiv.subtypeEquivRight fun _ ↦ (inner_iff hinj).symm)

/-- The number of trie states under a state. -/
theorem card_inner (hinj : Function.Injective enc) (q : St r s) :
    Nat.card {p // (aut r s).Inner (decOfEnc enc) q p} = (trieList enc q).toFinset.card := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ inner_iff hinj), Nat.card_eq_fintype_card,
    Fintype.card_coe]

/-- The number of states of the coded automaton: the `r + s + 3` states and the trie states under
the root, under `A`, under `D`, under every `P_i` and under every `C_j`. -/
theorem card_used_enc (hinj : Function.Injective enc) :
    Nat.card {t // (aut r s).Used (decOfEnc enc) t} =
      r + s + 3 +
        ((trieList enc (.root : St r s)).toFinset.card +
        (trieList enc (.A : St r s)).toFinset.card +
        (trieList enc (.D : St r s)).toFinset.card + ∑ i,
          (trieList enc (.P i : St r s)).toFinset.card +
        ∑ j, (trieList enc (.C j : St r s)).toFinset.card) := by
  have := finite_inner (r := r) (s := s) hinj
  rw [card_used_sum, card_st, sum_st]
  simp only [card_inner hinj]

end Encoding

section Transfer

variable {β : Type} {enc : Letter → List β}

/-! ### Lengths of codings -/

/-- The coding of `g^n` has `n |enc g|` symbols. -/
theorem length_encode_replicate (enc : Letter → List β) (n : ℕ) (g : Letter) :
    (encode enc (List.replicate n g)).length = n * (enc g).length := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, encode_cons, List.length_append, ih, Nat.succ_mul, Nat.add_comm]

/-- The coding of `(a^(r-1) b)^k` has `k ((r - 1) |enc a| + |enc b|)` symbols. -/
theorem length_encode_pump (enc : Letter → List β) (r k : ℕ) :
    (encode enc (pump r k)).length = k * ((r - 1) * (enc .a).length + (enc .b).length) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pump_succ, encode_append, encode_cons, List.length_append, List.length_append, ih,
      length_encode_replicate, Nat.succ_mul]
    omega

/-! ### The coded automaton, for a code given by an encoding -/

/-- For an injective code, every symbol that a state reads is the decoding of some word. -/
theorem exists_codeword (hinj : Function.Injective enc) (q : St r s) (g : Letter) (q' : St r s)
    (_ : (aut r s).step q g = some q') : ∃ k, decOfEnc enc k = some g :=
  ⟨enc g, (decOfEnc_eq_some hinj).2 rfl⟩

/-- Nothing enters the root of the coded automaton. -/
theorem coded_step_ne_init {dec : List β → Option Letter} {t t' : St r s × List β} {c : β}
    (h : ((aut r s).coded dec).step t c = some t') : t' ≠ ((aut r s).coded dec).init := by
  obtain ⟨q, p⟩ := t
  obtain ⟨q', p'⟩ := t'
  rcases coded_step_eq_some.1 h with ⟨g, -, hg, rfl⟩ | ⟨-, -, -, rfl⟩
  · intro e
    exact step_ne_root hg (congrArg Prod.fst e)
  · intro e
    exact absurd (congrArg Prod.snd e) (by simp)

variable (hne : ∀ g, enc g ≠ []) (hpf : ∀ g g', enc g <+: enc g' → g = g')
include hne hpf

/-- The coding of `x y (a^(r-1) b)^s` is completely tokenizable, and in it the token containing the
last byte of the coding of `x y` does not begin at the origin `0`. -/
theorem refuting_coded_pump (hr : 1 ≤ r) :
    ((aut r s).codedTrie (decOfEnc enc)).Complete
      ([] ++ encode enc [Letter.x, .y] ++ encode enc (pump r s)) ∧
      ¬ ((aut r s).codedTrie (decOfEnc enc)).Covers
        ([] ++ encode enc [Letter.x, .y] ++ encode enc (pump r s))
        (([] : List β).length + 0)
          (([] : List β).length + (encode enc [Letter.x, .y]).length - 1) := by
  have hinj : Function.Injective enc := fun g g' e ↦ hpf g g' (e ▸ List.prefix_refl _)
  have hc := isCode_decOfEnc hne hpf
  have hcode : ∀ w : List Letter, Coded (decOfEnc enc) (encode enc w) w :=
    fun w ↦ (coded_decOfEnc hinj).2 rfl
  simp only [codedTrie_complete, codedTrie_covers]
  refine ⟨(coded_complete_occurrence hc .nil (hcode _) (hcode _)).2 (complete_pump hr), fun h ↦ ?_⟩
  exact not_covers_pump hr ((coded_covers_last hc .nil (hcode _) (hcode _) (o := 0) (by simp)).1 h)

/-- Every completely tokenizable input of the coded automaton that refutes the origin `0` of the
coding of `x y` at an occurrence is the coding of an input that refutes the origin `0` of `x y`, and
holds the coding of `(a^(r-1) b)^s` right after the occurrence, provided the coded window occurs
only at codeword boundaries. -/
theorem shape_of_not_covers_coded (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hal : (aut r s).CodeAligned (decOfEnc enc) (encode enc [Letter.x, .y])) {uc vc : List β}
    (hx : ((aut r s).codedTrie (decOfEnc enc)).Complete (uc ++ encode enc [Letter.x, .y] ++ vc))
    (hno : ¬ ((aut r s).codedTrie (decOfEnc enc)).Covers
    (uc ++ encode enc [Letter.x, .y] ++ vc) (uc.length + 0)
      (uc.length + (encode enc [Letter.x, .y]).length - 1)) :
    ∃ u v' : List Letter, uc = encode enc u ∧ vc = encode enc (pump r s) ++ encode enc v' ∧
      (aut r s).Complete (u ++ [Letter.x, .y] ++ (pump r s ++ v')) ∧
      ¬ (aut r s).Covers (u ++ [Letter.x, .y] ++ (pump r s ++ v')) (u.length + 0)
        (u.length + [Letter.x, Letter.y].length - 1) := by
  have hinj : Function.Injective enc := fun g g' e ↦ hpf g g' (e ▸ List.prefix_refl _)
  have hc := isCode_decOfEnc hne hpf
  have hW : Coded (decOfEnc enc) (encode enc [Letter.x, .y])
    [Letter.x, .y] := (coded_decOfEnc hinj).2 rfl
  simp only [codedTrie_complete, codedTrie_covers] at hx hno
  obtain ⟨u, v, hu, hv, hy⟩ := hal.exists hc hW hx
  have hno' : ¬ (aut r s).Covers (u ++ [Letter.x, .y] ++ v) (u.length + 0)
      (u.length + [Letter.x, Letter.y].length - 1) := fun h ↦
    hno ((coded_covers_last hc hu hW hv (o := 0) (by simp)).2 h)
  obtain ⟨-, v', rfl⟩ := shape_of_not_covers hr hs hy hno'
  exact ⟨u, v', (coded_decOfEnc hinj).1 hu,
    by rw [(coded_decOfEnc hinj).1 hv, encode_append], hy, hno'⟩

/-- So a shortest completely tokenizable input of the coded automaton that refutes the origin `0` of
the coding of `x y` is the coding of `x y (a^(r-1) b)^s`. -/
theorem isLeast_refuting_coded (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hal : (aut r s).CodeAligned (decOfEnc enc) (encode enc [Letter.x, .y])) :
    IsLeast {n | ∃ uc vc : List β,
      ((aut r s).codedTrie (decOfEnc enc)).Complete (uc ++ encode enc [Letter.x, .y] ++ vc) ∧
      ¬ ((aut r s).codedTrie (decOfEnc enc)).Covers
        (uc ++ encode enc [Letter.x, .y] ++ vc) (uc.length + 0)
        (uc.length + (encode enc [Letter.x, .y]).length - 1) ∧
      (uc ++ encode enc [Letter.x, .y] ++ vc).length = n}
      ((encode enc [Letter.x, .y]).length + (encode enc (pump r s)).length) := by
  constructor
  · obtain ⟨h1, h2⟩ := refuting_coded_pump (r := r) (s := s) hne hpf hr
    exact ⟨[], encode enc (pump r s), h1, h2, by simp [Nat.add_assoc]⟩
  · rintro n ⟨uc, vc, hx, hno, rfl⟩
    obtain ⟨u, v', -, rfl, -, -⟩ := shape_of_not_covers_coded hne hpf hr hs hal hx hno
    simp only [List.length_append]
    omega

/-- With aligned occurrences, the coded window occurs in a completely tokenizable input only as the
coding of an occurrence of `x y` in a completely tokenizable input. -/
theorem occurrence_coded (hal : (aut r s).CodeAligned (decOfEnc enc) (encode enc [Letter.x, .y]))
    {uc vc : List β}
    (hx : ((aut r s).codedTrie (decOfEnc enc)).Complete (uc ++ encode enc [Letter.x, .y] ++ vc)) :
    ∃ u v : List Letter, uc = encode enc u ∧ vc = encode enc v ∧
      (aut r s).Complete (u ++ [Letter.x, .y] ++ v) := by
  have hinj : Function.Injective enc := fun g g' e ↦ hpf g g' (e ▸ List.prefix_refl _)
  obtain ⟨u, v, hu, hv, hy⟩ := hal.exists (isCode_decOfEnc hne hpf) ((coded_decOfEnc hinj).2 rfl)
    (codedTrie_complete.1 hx)
  exact ⟨u, v, (coded_decOfEnc hinj).1 hu, (coded_decOfEnc hinj).1 hv, hy⟩

/-- Every state of the coded automaton is live. -/
theorem live_coded (t : {t // (aut r s).Used (decOfEnc enc) t}) :
    ((aut r s).codedTrie (decOfEnc enc)).Live t :=
  codedTrie_live_all (isCode_decOfEnc hne hpf)
    (exists_codeword fun g g' e ↦ hpf g g' (e ▸ List.prefix_refl _)) live_all t

omit hne hpf in
/-- The root of the coded automaton does not accept, nothing enters it, and it is not re-entrant. -/
theorem root_coded (dec : List β → Option Letter) :
    ¬ ((aut r s).codedTrie dec).Accepting ((aut r s).codedTrie dec).init ∧
      (∀ t c t', ((aut r s).codedTrie dec).step t c = some t' →
        t' ≠ ((aut r s).codedTrie dec).init) ∧
      ¬ ((aut r s).codedTrie dec).ReEntrant := by
  have hstep : ∀ t c t', ((aut r s).codedTrie dec).step t c = some t' →
    t' ≠ ((aut r s).codedTrie dec).init := by
    intro t c t' h e
    exact coded_step_ne_init (restrict_step.1 h) (congrArg Subtype.val e)
  refine ⟨fun h ↦
    not_accepting_root (coded_accepting_init.1 (codedTrie_accepting.1 h)), hstep, fun h ↦ ?_⟩
  obtain ⟨t, c, -, h, -⟩ := reEntrant_iff_incoming.1 h
  exact hstep t c _ h rfl

end Transfer

/-- A word that holds a given byte, cut at that byte. -/
theorem cut_at {β : Type} {k uc c' : List β} {c : β} (h : k = uc ++ c :: c') :
    uc.length < k.length ∧ k[uc.length]? = some c ∧ uc = k.take uc.length ∧
      c' = k.drop (uc.length + 1) := by
  subst h
  simp

/-! ### Three symbols -/

/-- The code over three symbols: `x`, `y`, `a`, `b` are written `2`, `1`, `00`, `010`. -/
def enc3 : Letter → List (Fin 3)
  | .x => [2]
  | .y => [1]
  | .a => [0, 0]
  | .b => [0, 1, 0]

/-- No codeword over three symbols is empty. -/
theorem enc3_ne (g : Letter) : enc3 g ≠ [] := by
  cases g <;> simp [enc3]

/-- The code over three symbols is prefix-free: a codeword that is a prefix of another is the
codeword of the same symbol. -/
theorem enc3_prefix (g g' : Letter) (h : enc3 g <+: enc3 g') : g = g' := by
  cases g <;> cases g' <;> first | rfl | exact absurd h (by decide)

/-- The code over three symbols is injective. -/
theorem enc3_injective : Function.Injective enc3 :=
  fun g g' e ↦ enc3_prefix g g' (e ▸ List.prefix_refl _)

/-- The token automaton coded over three symbols, with a trie of fresh states under every state. -/
noncomputable abbrev aut3 (r s : ℕ) :
    Automaton (Fin 3) {t // (aut r s).Used (decOfEnc enc3) t} Unit :=
  (aut r s).codedTrie (decOfEnc enc3)

/-- The code adds two states under every `P_i` and every `C_j` and none elsewhere, which gives
`3 (r + s) + 3` states. -/
theorem card_states_three : Nat.card {t // (aut r s).Used (decOfEnc enc3) t} = 3 * (r + s) + 3 := by
  rw [card_used_enc enc3_injective]
  have hP : ∀ i : Fin s, (trieList enc3 (.P i : St r s)).toFinset.card = 2 := fun _ ↦ rfl
  have hC : ∀ j : Fin r, (trieList enc3 (.C j : St r s)).toFinset.card = 2 := fun _ ↦ rfl
  have h0 : (trieList enc3 (.root : St r s)).toFinset.card = 0 := rfl
  have hA : (trieList enc3 (.A : St r s)).toFinset.card = 0 := rfl
  have hD : (trieList enc3 (.D : St r s)).toFinset.card = 0 := rfl
  simp only [hP, hC, h0, hA, hD, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  omega

/-- The byte `2` is the codeword of `x` and nothing else: what precedes it in a coding is a coding.
-/
theorem coding_before_two {ys : List Letter} {uc rest : List (Fin 3)}
    (h : encode enc3 ys = uc ++ 2 :: rest) :
    ∃ u, uc = encode enc3 u := by
  induction ys generalizing uc with
  | nil => simp at h
  | cons g ys ih =>
    rw [encode_cons] at h
    rcases List.append_eq_append_iff.1 h with ⟨a', rfl, h'⟩ | ⟨c', hk, h'⟩
    · obtain ⟨u, rfl⟩ := ih h'
      exact ⟨g :: u, by rw [encode_cons]⟩
    · rcases c' with _ | ⟨d, c'⟩
      · exact ⟨[g], by simpa using hk.symm⟩
      · obtain ⟨rfl, -⟩ := List.cons.inj h'
        obtain ⟨hlt, hget, huc, -⟩ := cut_at hk
        generalize uc.length = i at hlt hget huc
        cases g <;> simp only [enc3, List.length_cons, List.length_nil] at hlt <;>
          interval_cases i <;>
            first | exact absurd hget (by decide) | exact ⟨[], by simpa [enc3] using huc⟩

/-- The window `21` occurs in a completely tokenizable input of the coded automaton only at a
codeword boundary. -/
theorem aligned_three : (aut r s).CodeAligned (decOfEnc enc3) (encode enc3 [Letter.x, .y]) := by
  intro uc vc hx
  obtain ⟨ys, hys, -⟩ := (coded_complete (isCode_decOfEnc enc3_ne enc3_prefix)).1 hx
  have h := (coded_decOfEnc enc3_injective).1 hys
  obtain ⟨u, rfl⟩ :=
    coding_before_two (uc := uc) (rest := 1 :: vc) (by rw [← h]; simp [encode, enc3])
  exact ⟨u, (coded_decOfEnc enc3_injective).2 rfl⟩

/-- Over three symbols, a shortest completely tokenizable input with an occurrence of `21` at which
the token containing the window's last byte does not begin at the origin `0` has `2 + (2 r + 1) s`
bytes. -/
theorem isLeast_refuting_three (hr : 1 ≤ r) (hs : 1 ≤ s) :
    IsLeast {n | ∃ uc vc : List (Fin 3), (aut3 r s).Complete (uc ++ [2, 1] ++ vc) ∧
      ¬ (aut3 r s).Covers (uc ++ [2, 1] ++ vc) (uc.length + 0)
        (uc.length + [(2 : Fin 3), 1].length - 1) ∧
      (uc ++ [2, 1] ++ vc).length = n} (2 + (2 * r + 1) * s) := by
  have h := isLeast_refuting_coded enc3_ne enc3_prefix hr hs aligned_three
  rw [length_encode_pump] at h
  have e : (encode enc3 [Letter.x, .y]).length +
      s * ((r - 1) * (enc3 .a).length + (enc3 .b).length) =
      2 + (2 * r + 1) * s := by
    have e' : (r - 1) * (enc3 .a).length + (enc3 .b).length = 2 * r + 1 := by
      simp only [enc3, List.length_cons, List.length_nil]
      omega
    rw [e', Nat.mul_comm]
    rfl
  rw [e] at h
  exact h

/-! ### Two symbols -/

/-- The code over two symbols: `x`, `y`, `a`, `b` are written `1`, `01`, `0000`, `00100`. -/
def enc2 : Letter → List (Fin 2)
  | .x => [1]
  | .y => [0, 1]
  | .a => [0, 0, 0, 0]
  | .b => [0, 0, 1, 0, 0]

/-- No codeword over two symbols is empty. -/
theorem enc2_ne (g : Letter) : enc2 g ≠ [] := by
  cases g <;> simp [enc2]

/-- The code over two symbols is prefix-free: a codeword that is a prefix of another is the codeword
of the same symbol. -/
theorem enc2_prefix (g g' : Letter) (h : enc2 g <+: enc2 g') : g = g' := by
  cases g <;> cases g' <;> first | rfl | exact absurd h (by decide)

/-- The code over two symbols is injective. -/
theorem enc2_injective : Function.Injective enc2 :=
  fun g g' e ↦ enc2_prefix g g' (e ▸ List.prefix_refl _)

/-- The token automaton coded over two symbols, with a trie of fresh states under every state. -/
noncomputable abbrev aut2 (r s : ℕ) :
    Automaton (Fin 2) {t // (aut r s).Used (decOfEnc enc2) t} Unit :=
  (aut r s).codedTrie (decOfEnc enc2)

/-- The code adds one state under the root, one under `A` and five under every `P_i` and every
`C_j`, which gives `6 (r + s) + 5` states. -/
theorem card_states_two : Nat.card {t // (aut r s).Used (decOfEnc enc2) t} = 6 * (r + s) + 5 := by
  rw [card_used_enc enc2_injective]
  have hP : ∀ i : Fin s, (trieList enc2 (.P i : St r s)).toFinset.card = 5 := fun _ ↦ rfl
  have hC : ∀ j : Fin r, (trieList enc2 (.C j : St r s)).toFinset.card = 5 := fun _ ↦ rfl
  have h0 : (trieList enc2 (.root : St r s)).toFinset.card = 1 := rfl
  have hA : (trieList enc2 (.A : St r s)).toFinset.card = 1 := rfl
  have hD : (trieList enc2 (.D : St r s)).toFinset.card = 0 := rfl
  simp only [hP, hC, h0, hA, hD, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  omega

/-- The three cases of an occurrence of `101` in a coding. Its first byte is the codeword of `x`,
the last byte of the codeword of `y`, or the byte `1` of the codeword of `b`. In the first case what
precedes it is a coding; in the second the bytes `01` after it would begin a second `y`; in the
third the next bytes are `00`. -/
theorem coding_before_101 {ys : List Letter} {uc vc : List (Fin 2)}
    (hyy : ∀ p q, ys ≠ p ++ .y :: .y :: q) (h : encode enc2 ys = uc ++ 1 :: 0 :: 1 :: vc) :
    ∃ u, uc = encode enc2 u := by
  induction ys generalizing uc with
  | nil => simp at h
  | cons g ys ih =>
    rw [encode_cons] at h
    rcases List.append_eq_append_iff.1 h with ⟨a', rfl, h'⟩ | ⟨c', hk, h'⟩
    · obtain ⟨u, rfl⟩ := ih (fun p q e ↦ hyy (g :: p) q (by rw [e, List.cons_append])) h'
      exact ⟨g :: u, by rw [encode_cons]⟩
    · rcases c' with _ | ⟨d, c'⟩
      · exact ⟨[g], by simpa using hk.symm⟩
      · have h'' : 0 :: 1 :: vc = c' ++ encode enc2 ys := (List.cons.inj h').2
        obtain ⟨rfl, -⟩ := List.cons.inj h'
        obtain ⟨hlt, hget, huc, hc'⟩ := cut_at hk
        generalize uc.length = i at hlt hget huc hc'
        cases g <;>
          simp only [enc2, List.length_cons, List.length_nil] at hlt <;> interval_cases i <;>
          try first
          | exact absurd hget (by decide)
          | exact ⟨[], by simpa [enc2] using huc⟩
        · exfalso
          have hc0 : c' = [] := by simpa [enc2] using hc'
          rw [hc0, List.nil_append] at h''
          cases ys with
          | nil => simp at h''
          | cons g' ys =>
            cases g'
            · simp [enc2] at h''
            · exact hyy [] ys rfl
            · simp [enc2] at h''
            · simp [enc2] at h''
        · exfalso
          have hc0 : c' = [0, 0] := by simpa [enc2] using hc'
          rw [hc0] at h''
          simp at h''

/-- The window `101` occurs in a completely tokenizable input of the coded automaton only at a
codeword boundary. -/
theorem aligned_two (hr : 1 ≤ r) (hs : 1 ≤ s) :
    (aut r s).CodeAligned (decOfEnc enc2) (encode enc2 [Letter.x, .y]) := by
  intro uc vc hx
  obtain ⟨ys, hys, hcomp⟩ := (coded_complete (isCode_decOfEnc enc2_ne enc2_prefix)).1 hx
  have h := (coded_decOfEnc enc2_injective).1 hys
  have hyy : ∀ p q, ys ≠ p ++ .y :: .y :: q := by
    rintro p q rfl
    exact no_yy hr hs hcomp
  obtain ⟨u, rfl⟩ := coding_before_101 (uc := uc) (vc := vc) hyy (by rw [← h]; simp [encode, enc2])
  exact ⟨u, (coded_decOfEnc enc2_injective).2 rfl⟩

/-- Over two symbols, a shortest completely tokenizable input with an occurrence of `101` at which
the token containing the window's last byte does not begin at the origin `0` has `3 + (4 r + 1) s`
bytes. -/
theorem isLeast_refuting_two (hr : 1 ≤ r) (hs : 1 ≤ s) :
    IsLeast {n | ∃ uc vc : List (Fin 2), (aut2 r s).Complete (uc ++ [1, 0, 1] ++ vc) ∧
      ¬ (aut2 r s).Covers (uc ++ [1, 0, 1] ++ vc) (uc.length + 0)
        (uc.length + [(1 : Fin 2), 0, 1].length - 1) ∧
      (uc ++ [1, 0, 1] ++ vc).length = n} (3 + (4 * r + 1) * s) := by
  have h := isLeast_refuting_coded enc2_ne enc2_prefix hr hs (aligned_two hr hs)
  rw [length_encode_pump] at h
  have e : (encode enc2 [Letter.x, .y]).length +
      s * ((r - 1) * (enc2 .a).length + (enc2 .b).length) =
      3 + (4 * r + 1) * s := by
    have e' : (r - 1) * (enc2 .a).length + (enc2 .b).length = 4 * r + 1 := by
      simp only [enc2, List.length_cons, List.length_nil]
      omega
    rw [e', Nat.mul_comm]
    rfl
  rw [e] at h
  exact h

/-! ### Instances -/

/-- At `r = s = 1`. Over three symbols the coded automaton has nine states, and the coding `21 010`
of `x y b` is completely tokenizable with a token beginning inside the window `21`. Over two symbols
it has seventeen states, and the coding `101 00100` of `x y b` is completely tokenizable with a
token beginning inside the window `101`. -/
theorem instances_coded :
    Nat.card {t // (aut 1 1).Used (decOfEnc enc3) t} = 9 ∧
      (aut3 1 1).Complete ([] ++ [2, 1] ++ [0, 1, 0]) ∧
      ¬ (aut3 1 1).Covers ([] ++ [2, 1] ++ [0, 1, 0]) 0 1 ∧
      Nat.card {t // (aut 1 1).Used (decOfEnc enc2) t} = 17 ∧
      (aut2 1 1).Complete ([] ++ [1, 0, 1] ++ [0, 0, 1, 0, 0]) ∧
      ¬ (aut2 1 1).Covers ([] ++ [1, 0, 1] ++ [0, 0, 1, 0, 0]) 0 2 :=
  ⟨card_states_three, (refuting_coded_pump enc3_ne enc3_prefix (Nat.le_refl 1)).1,
    (refuting_coded_pump enc3_ne enc3_prefix (Nat.le_refl 1)).2, card_states_two,
    (refuting_coded_pump enc2_ne enc2_prefix (Nat.le_refl 1)).1,
    (refuting_coded_pump enc2_ne enc2_prefix (Nat.le_refl 1)).2⟩

/-- The least lengths at `r = s = 1`, which are `5` and `8`, and at `r = 2` and `s = 3`, which are
`17` and `30`. -/
theorem instances_coded_least :
    IsLeast {n | ∃ uc vc : List (Fin 3), (aut3 1 1).Complete (uc ++ [2, 1] ++ vc) ∧
        ¬ (aut3 1 1).Covers (uc ++ [2, 1] ++ vc) (uc.length + 0)
          (uc.length + [(2 : Fin 3), 1].length - 1) ∧
        (uc ++ [2, 1] ++ vc).length = n} 5 ∧
      IsLeast {n | ∃ uc vc : List (Fin 2), (aut2 1 1).Complete (uc ++ [1, 0, 1] ++ vc) ∧
        ¬ (aut2 1 1).Covers (uc ++ [1, 0, 1] ++ vc) (uc.length + 0)
          (uc.length + [(1 : Fin 2), 0, 1].length - 1) ∧
        (uc ++ [1, 0, 1] ++ vc).length = n} 8 ∧
      IsLeast {n | ∃ uc vc : List (Fin 3), (aut3 2 3).Complete (uc ++ [2, 1] ++ vc) ∧
        ¬ (aut3 2 3).Covers (uc ++ [2, 1] ++ vc) (uc.length + 0)
          (uc.length + [(2 : Fin 3), 1].length - 1) ∧
        (uc ++ [2, 1] ++ vc).length = n} 17 ∧
      IsLeast {n | ∃ uc vc : List (Fin 2), (aut2 2 3).Complete (uc ++ [1, 0, 1] ++ vc) ∧
        ¬ (aut2 2 3).Covers (uc ++ [1, 0, 1] ++ vc) (uc.length + 0)
          (uc.length + [(1 : Fin 2), 0, 1].length - 1) ∧
        (uc ++ [1, 0, 1] ++ vc).length = n} 30 :=
  ⟨isLeast_refuting_three (Nat.le_refl 1) (Nat.le_refl 1),
    isLeast_refuting_two (Nat.le_refl 1) (Nat.le_refl 1),
    isLeast_refuting_three (by omega) (by omega), isLeast_refuting_two (by omega) (by omega)⟩

end Quadratic

end SplitWindows
