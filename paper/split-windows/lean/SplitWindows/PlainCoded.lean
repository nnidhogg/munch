module

public import Mathlib.Algebra.BigOperators.Fin
public import SplitWindows.Coding
public import SplitWindows.Plain

/-!
# The token set of Appendix A, coded

The token set of Appendix A (the proof of Theorem 15, Windows that need no witness) coded over two
symbols. The six symbols are written in blocks of three bits: `H` as `000`, `t` as `101`, `j` as
`010`, `a` as `011`, `b` as `110`, and `E` as any of `111`, `001` and `100`, so that every block is
the code of exactly one symbol. Every state of the six-symbol automaton reads the blocks of its
symbols through a trie of at most six fresh states. The coded automaton has at most
`7 (|Q| + 2m + 5)` states, all live, one token kind, a root that does not accept and that nothing
enters. Its accepted words are the words of whole blocks that decode to accepted words, its
completely tokenizable inputs are the words of whole blocks that decode to completely tokenizable
inputs, and its tokens begin at offsets divisible by three.

Two results about windows follow. Every certified split window of the coded token set, witnessed or
not, has at least `3 (m + d + 3) - 3` bits, where `d` is the least length of a word that leads every
`s_i` to `f`, and there is none when no word does. With `K` the coding of `H t^m j z E` for such a
word `z`, the window `1 K 1 K 1 000` with its origin at the first of its last three bits is a
witnessed certified split window.
-/

@[expose] public section

namespace SplitWindows

namespace Plain

open SplitPoints SplitPoints.Automaton

/-! ### The block code -/

/-- The symbol of a block of three bits, with `false` for `0` and `true` for `1`. -/
def sym : Bool → Bool → Bool → Sym
  | false, false, false => .H
  | true, false, true => .t
  | false, true, false => .j
  | false, true, true => .a
  | true, true, false => .b
  | _, _, _ => .E

/-- The block code as a decoding map: the blocks of three bits decode, and nothing else does. -/
def dec : List Bool → Option Sym
  | [x, y, z] => some (sym x y z)
  | _ => none

/-- The symbols of a word of whole blocks, block by block; bits after the last whole block are
dropped. -/
def decode : List Bool → List Sym
  | x :: y :: z :: r => sym x y z :: decode r
  | _ => []

/-- The block of a symbol, with `E` written `111`. -/
def enc : Sym → List Bool
  | .H => [false, false, false]
  | .t => [true, false, true]
  | .j => [false, true, false]
  | .a => [false, true, true]
  | .b => [true, true, false]
  | .E => [true, true, true]

/-- A word of bits decodes to `g` exactly when it is a block of three bits whose symbol is `g`. -/
theorem dec_eq_some {k : List Bool} {g : Sym} :
    dec k = some g ↔ ∃ x y z, k = [x, y, z] ∧ sym x y z = g := by
  constructor
  · intro h
    rcases k with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, k⟩⟩⟩⟩ <;> cases h
    exact ⟨_, _, _, rfl, rfl⟩
  · rintro ⟨x, y, z, rfl, rfl⟩
    rfl

/-- The three blocks of `E`, and one block for every other symbol. -/
theorem dec_blocks :
    dec [false, false, false] = some .H ∧ dec [true, false, true] = some .t ∧
      dec [false, true, false] = some .j ∧
      dec [false, true, true] = some .a ∧ dec [true, true, false] = some .b ∧
        dec [true, true, true] = some .E ∧
      dec [false, false, true] = some .E ∧ dec [true, false, false] = some .E :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Only the blocks of three bits decode. -/
theorem dec_ne_three {k : List Bool} (h : k.length ≠ 3) : dec k = none := by
  rcases k with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, k⟩⟩⟩⟩ <;> first | rfl | exact absurd rfl h

/-- The block of a symbol decodes to the symbol. -/
theorem dec_enc (g : Sym) : dec (enc g) = some g := by
  cases g <;> rfl

/-- The block code is a prefix code. -/
theorem isCode_dec : IsCode dec where
  ne_nil := rfl
  eq_of_prefix := by
    intro k k' g g' hk hk' hpre
    obtain ⟨x, y, z, rfl, -⟩ := dec_eq_some.1 hk
    obtain ⟨x', y', z', rfl, -⟩ := dec_eq_some.1 hk'
    exact hpre.eq_of_length rfl

/-- A coding of a word of symbols has three bits per symbol. -/
theorem coded_length {x : List Bool} {y : List Sym} (h : Coded dec x y) :
    x.length = 3 * y.length := by
  induction h with
  | nil => rfl
  | cons hk _ ih =>
    obtain ⟨x, y, z, rfl, -⟩ := dec_eq_some.1 hk
    simp only [List.length_append, List.length_cons, List.length_nil, ih]
    omega

/-- Cutting a coding of `y` into blocks gives `y`. -/
theorem decode_of_coded {x : List Bool} {y : List Sym} (h : Coded dec x y) : decode x = y := by
  induction h with
  | nil => rfl
  | cons hk _ ih =>
    obtain ⟨x, y, z, rfl, rfl⟩ := dec_eq_some.1 hk
    simp only [List.cons_append, List.nil_append, decode, ih]

/-- A word of `n` whole blocks is a coding of its decoding, which has `n` symbols. -/
theorem coded_decode (n : ℕ) : ∀ {x : List Bool}, x.length = 3 * n →
    Coded dec x (decode x) ∧ (decode x).length = n := by
  induction n with
  | zero =>
    intro x hx
    obtain rfl := List.length_eq_zero_iff.1 hx
    exact ⟨.nil, rfl⟩
  | succ n ih =>
    intro x hx
    rcases x with _ |
      ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at hx <;>
      try omega
    obtain ⟨h1, h2⟩ := ih (x := r) (by omega)
    exact ⟨Coded.cons (k := [a, b, c]) rfl h1, by simp only [decode, List.length_cons, h2]⟩

/-- A word is a coding exactly when it consists of whole blocks, and then it codes its decoding. -/
theorem coded_iff {x : List Bool} {y : List Sym} : Coded dec x y ↔ 3 ∣ x.length ∧ decode x = y := by
  constructor
  · exact fun h ↦ ⟨⟨_, coded_length h⟩, decode_of_coded h⟩
  · rintro ⟨⟨n, hn⟩, rfl⟩
    exact (coded_decode n hn).1

/-- A word whose length is divisible by three decodes to a word of a third of its length. -/
theorem length_decode {x : List Bool} (h : 3 ∣ x.length) : 3 * (decode x).length = x.length := by
  obtain ⟨n, hn⟩ := h
  rw [(coded_decode n hn).2, hn]

/-- Decoding splits after a prefix of whole blocks: when `3` divides `|x₁|`, `x₁ ++ x₂` decodes to
the decoding of `x₁` followed by that of `x₂`. -/
theorem decode_append {x₁ : List Bool} (h : 3 ∣ x₁.length) (x₂ : List Bool) :
    decode (x₁ ++ x₂) = decode x₁ ++ decode x₂ := by
  obtain ⟨n, hn⟩ := h
  induction n generalizing x₁ with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.1 hn
    rfl
  | succ n ih =>
    rcases x₁ with _ |
      ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at hn <;>
      try omega
    simp only [List.cons_append, decode, ih (x₁ := r) (by omega)]

/-- A coding cut after whole blocks is a coding on both sides. -/
theorem coded_split {x₁ x₂ : List Bool} {y : List Sym} (h : Coded dec (x₁ ++ x₂) y)
    (h₁ : 3 ∣ x₁.length) :
    ∃ y₁ y₂, y = y₁ ++ y₂ ∧ Coded dec x₁ y₁ ∧ Coded dec x₂ y₂ := by
  obtain ⟨hd, rfl⟩ := coded_iff.1 h
  refine ⟨decode x₁, decode x₂, decode_append h₁ x₂, coded_iff.2 ⟨h₁, rfl⟩, coded_iff.2 ⟨?_, rfl⟩⟩
  rw [List.length_append] at hd
  exact (Nat.dvd_add_right h₁).1 hd

/-- Symbol boundary `j` of a coding is at offset `3 j`. -/
theorem codePos_eq {x : List Bool} {y : List Sym} (h : Coded dec x y) {j : ℕ} (hj : j ≤ y.length) :
    codePos dec x j = 3 * j := by
  have h1 := coded_length (h.take_drop isCode_dec hj).1
  have h2 := h.codePos_le_length isCode_dec j
  rw [List.length_take, List.length_take] at h1
  omega

/-- The blocks of the symbols of `y`, with `E` written `111`, are a coding of `y`. -/
theorem coded_encode (y : List Sym) : Coded dec (encode enc y) y := by
  induction y with
  | nil => exact .nil
  | cons g y ih => exact Coded.cons (dec_enc g) ih

/-- The blocks of the symbols of `y` have `3 |y|` bits. -/
theorem length_encode (y : List Sym) : (encode enc y).length = 3 * y.length :=
  coded_length (coded_encode y)

/-! ### The coded token automaton -/

variable {Q : Type} [DecidableEq Q] {m : ℕ} {δ : Q → Bool → Q} {s : Fin m → Q} {f : Q}

/-- The token automaton over `0` and `1`: every state of the six-symbol automaton reads the blocks
of its symbols through a trie of fresh states that do not accept. -/
noncomputable abbrev caut (δ : Q → Bool → Q) (s : Fin m → Q) (f : Q) :
    Automaton Bool {t // (aut δ s f).Used dec t} Unit :=
  (aut δ s f).codedTrie dec

/-- Every symbol that a state reads is the decoding of some block. -/
theorem exists_block (q : St Q m) (g : Sym) (q' : St Q m) (_ : (aut δ s f).step q g = some q') :
    ∃ k, dec k = some g :=
  ⟨enc g, dec_enc g⟩

/-- Nothing enters the root of the coded automaton. -/
theorem coded_step_ne_init {t t' : St Q m × List Bool} {c : Bool}
    (h : ((aut δ s f).coded dec).step t c = some t') : t' ≠ ((aut δ s f).coded dec).init := by
  obtain ⟨q, p⟩ := t
  obtain ⟨q', p'⟩ := t'
  rcases coded_step_eq_some.1 h with ⟨g, -, hg, rfl⟩ | ⟨-, -, -, rfl⟩
  · intro e
    exact step_ne_root hg (congrArg Prod.fst e)
  · intro e
    exact absurd (congrArg Prod.snd e) (by simp)

/-- The root of the coded automaton does not accept, nothing enters it, and it is not re-entrant. -/
theorem root_coded :
    ¬ (caut δ s f).Accepting (caut δ s f).init ∧
      (∀ t c t', (caut δ s f).step t c = some t' → t' ≠ (caut δ s f).init) ∧
        ¬ (caut δ s f).ReEntrant := by
  have hstep : ∀ t c t', (caut δ s f).step t c = some t' → t' ≠ (caut δ s f).init := by
    intro t c t' h e
    exact coded_step_ne_init (restrict_step.1 h) (congrArg Subtype.val e)
  refine ⟨fun h ↦
    not_accepting_root (coded_accepting_init.1 (codedTrie_accepting.1 h)), hstep, fun h ↦ ?_⟩
  obtain ⟨t, c, -, h, -⟩ := reEntrant_iff_incoming.1 h
  exact hstep t c _ h rfl

/-- Every state of the coded automaton is live when every state of `B` is reached from every state,
some state is not `f`, and `m ≥ 1`. -/
theorem live_coded (hm : 0 < m) (hsc : ∀ p p' : Q, ∃ w : List Bool, w.foldl δ p = p')
    (hf : ∃ p : Q, p ≠ f) (t : {t // (aut δ s f).Used dec t}) :
    (caut δ s f).Live t :=
  codedTrie_live_all isCode_dec exists_block (live_all hm hsc hf) t

/-- The accepted words of the coded automaton are the words of whole blocks that decode to accepted
words. -/
theorem word_coded {x : List Bool} :
    (caut δ s f).Word x ↔ 3 ∣ x.length ∧ (aut δ s f).Word (decode x) := by
  rw [codedTrie_word, coded_word isCode_dec]
  constructor
  · rintro ⟨y, hy, hw⟩
    obtain ⟨hd, rfl⟩ := coded_iff.1 hy
    exact ⟨hd, hw⟩
  · rintro ⟨hd, hw⟩
    exact ⟨_, coded_iff.2 ⟨hd, rfl⟩, hw⟩

/-- An input is completely tokenizable exactly when it consists of whole blocks and decodes to a
completely tokenizable input. -/
theorem complete_coded {x : List Bool} :
    (caut δ s f).Complete x ↔ 3 ∣ x.length ∧ (aut δ s f).Complete (decode x) := by
  rw [codedTrie_complete, coded_complete isCode_dec]
  constructor
  · rintro ⟨y, hy, hw⟩
    obtain ⟨hd, rfl⟩ := coded_iff.1 hy
    exact ⟨hd, hw⟩
  · rintro ⟨hd, hw⟩
    exact ⟨_, coded_iff.2 ⟨hd, rfl⟩, hw⟩

/-- The token boundaries of a word of whole blocks are the offsets `3 j` for the token boundaries
`j` of its decoding. -/
theorem boundary_coded {x : List Bool} (hx : 3 ∣ x.length) {i : ℕ} :
    (caut δ s f).Boundary x i ↔ ∃ j, i = 3 * j ∧ (aut δ s f).Boundary (decode x) j := by
  have hc : Coded dec x (decode x) := coded_iff.2 ⟨hx, rfl⟩
  have hle : ∀ {j}, (aut δ s f).Boundary (decode x) j → j ≤ (decode x).length := fun hj ↦
    Nat.le_trans hj.le_con (con_le_length _)
  rw [codedTrie_boundary]
  constructor
  · intro h
    obtain ⟨j, hj, rfl⟩ := hc.exists_of_boundary isCode_dec h
    exact ⟨j, codePos_eq hc (hle hj), hj⟩
  · rintro ⟨j, rfl, hj⟩
    rw [← codePos_eq hc (hle hj)]
    exact (hc.boundary_iff isCode_dec (hle hj)).2 hj

/-- The tokens of every input of the coded automaton begin at offsets divisible by three. -/
theorem dvd_of_boundary {x : List Bool} {i : ℕ} (h : (caut δ s f).Boundary x i) : 3 ∣ i := by
  have he := boundary_con (A := caut δ s f) x
  have hcomp := (tok_eq_take_append_drop he).2
  have hb : (caut δ s f).Boundary (x.take ((caut δ s f).con x)) i :=
    (boundary_take_iff he).2 ⟨h.le_con, h⟩
  obtain ⟨j, rfl, -⟩ := (boundary_coded (complete_coded.1 hcomp).1).1 hb
  exact ⟨j, rfl⟩

/-! ### The number of states -/

/-- The number of a short word of bits among the six of one or two bits. -/
def shortIndex : List Bool → Fin 6
  | [false] => 0
  | [true] => 1
  | [false, false] => 2
  | [false, true] => 3
  | [true, false] => 4
  | [true, true] => 5
  | _ => 0

/-- A state of a trie is a word of one or two bits. -/
theorem inner_length {q : St Q m} {p : List Bool} (h : (aut δ s f).Inner dec q p) :
    p.length = 1 ∨ p.length = 2 := by
  obtain ⟨hne, k, g, q', hk, -, hpre, hpk⟩ := h
  obtain ⟨x, y, z, rfl, -⟩ := dec_eq_some.1 hk
  have h1 := hpre.length_le
  have h2 : p.length ≠ 3 := fun h3 ↦ hpk (hpre.eq_of_length h3)
  have h3 : p.length ≠ 0 := fun h0 ↦ hne (List.length_eq_zero_iff.1 h0)
  simp only [List.length_cons, List.length_nil] at h1
  omega

/-- Two words of one or two bits with the same number among the six short words are equal. -/
theorem shortIndex_injective {p p' : List Bool} (hp : p.length = 1 ∨ p.length = 2)
    (hp' : p'.length = 1 ∨ p'.length = 2) (h : shortIndex p = shortIndex p') : p = p' := by
  rcases p with _ |
    ⟨x, _ | ⟨y, _ | ⟨z, p⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at hp <;>
    try omega
  all_goals
    rcases p' with _ |
      ⟨x', _ | ⟨y', _ | ⟨z', p'⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at hp' <;>
      try omega
  all_goals decide +revert

/-- The trie states, each sent to the state it lies under and its number among the six short words.
-/
def innerIndex (x : {t : St Q m × List Bool // (aut δ s f).Inner dec t.1 t.2}) : St Q m × Fin 6 :=
  (x.1.1, shortIndex x.1.2)

/-- Distinct trie states have distinct pairs of the state they lie under and their number among the
six short words. -/
theorem innerIndex_injective : Function.Injective (innerIndex (δ := δ) (s := s) (f := f)) := by
  rintro ⟨⟨q, p⟩, hp⟩ ⟨⟨q', p'⟩, hp'⟩ h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  obtain rfl : q = q' := h1
  obtain rfl : p = p' := shortIndex_injective (inner_length hp) (inner_length hp') h2
  rfl

/-- The coded automaton has finitely many states. -/
theorem finite_states [Finite Q] : Finite {t // (aut δ s f).Used dec t} := by
  have : Fintype Q := Fintype.ofFinite Q
  have hfin : Finite {t : St Q m × List Bool // (aut δ s f).Inner dec t.1 t.2} :=
    Finite.of_injective _ (innerIndex_injective (δ := δ) (s := s) (f := f))
  exact Finite.of_equiv _ usedEquiv.symm

/-- The coded automaton has at most `7 (|Q| + 2m + 5)` states: under each of the `|Q| + 2m + 5`
states a trie of at most six fresh states. -/
theorem card_states_le [Finite Q] :
    Nat.card {t // (aut δ s f).Used dec t} ≤ 7 * (Nat.card Q + 2 * m + 5) := by
  have : Fintype Q := Fintype.ofFinite Q
  have hfin : Finite {t : St Q m × List Bool // (aut δ s f).Inner dec t.1 t.2} :=
    Finite.of_injective _ (innerIndex_injective (δ := δ) (s := s) (f := f))
  have hle := Nat.card_le_card_of_injective _ (innerIndex_injective (δ := δ) (s := s) (f := f))
  rw [Nat.card_prod, Nat.card_fin, card_st] at hle
  rw [card_used, card_st]
  omega

/-- The symbols a state reads. -/
def reads (f : Q) : St Q m → List Sym
  | .root => if 0 < m then [.H, .t, .j, .a, .b] else [.H, .j, .a, .b]
  | .h _ => [.t, .j, .a, .b, .E]
  | .g => [.t, .j, .a, .b]
  | .c i => if (i : ℕ) + 1 < m then [.t, .j] else [.j]
  | .q p => if p = f then [.a, .b] else [.a, .b, .E]
  | .T => []
  | .Z => [.t, .j, .a, .b, .E]

/-- A symbol is among those a state reads exactly when the state has a transition on it. -/
theorem mem_reads {q : St Q m} {g : Sym} :
    g ∈ reads f q ↔ ∃ q', (aut δ s f).step q g = some q' := by
  cases q <;> cases g <;> simp only [reads, aut] <;> (try split) <;> simp

/-- The six words of one or two bits. -/
def shorts : List (List Bool) :=
  [[false], [true], [false, false], [false, true], [true, false], [true, true]]

/-- A word of bits is among the six short words exactly when it has one or two bits. -/
theorem mem_shorts {p : List Bool} : p ∈ shorts ↔ p.length = 1 ∨ p.length = 2 := by
  constructor
  · intro h
    simp only [shorts, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro h
    rcases p with _ |
      ⟨x, _ | ⟨y, _ | ⟨z, p⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at h <;>
      try omega
    all_goals decide +revert

/-- The states of the trie under a state that reads the symbols `R`: the words of one or two bits
that begin a block of a symbol of `R`. -/
def trieList (R : List Sym) : List (List Bool) :=
  shorts.filter fun p ↦ ∃ x y z : Bool, p <+: [x, y, z] ∧ sym x y z ∈ R

/-- The states of the trie under `q` are exactly the words of `trieList` for the symbols `q`
reads. -/
theorem inner_iff {q : St Q m} {p : List Bool} :
    (aut δ s f).Inner dec q p ↔ p ∈ (trieList (reads f q)).toFinset := by
  simp only [trieList, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
  constructor
  · intro h
    have hlen := inner_length h
    obtain ⟨-, k, g, q', hk, hg, hpre, -⟩ := h
    obtain ⟨x, y, z, rfl, rfl⟩ := dec_eq_some.1 hk
    exact ⟨mem_shorts.2 hlen, x, y, z, hpre, mem_reads.2 ⟨q', hg⟩⟩
  · rintro ⟨hp, x, y, z, hpre, hg⟩
    obtain ⟨q', hq'⟩ := mem_reads.1 hg
    have hlen := mem_shorts.1 hp
    refine ⟨?_, [x, y, z], _, q', rfl, hq', hpre, ?_⟩
    · rintro rfl
      simp at hlen
    · rintro rfl
      simp at hlen

/-- The sizes of the tries: six states for the symbols of the root, for the five symbols other than
`H`, and for `a`, `b`, `E`; five for `t`, `j`, `a`, `b`; four for `t`, `j` and for `a`, `b`; two for
`j`. -/
theorem card_trieList :
    (trieList [.H, .t, .j, .a, .b]).toFinset.card = 6 ∧
      (trieList [.t, .j, .a, .b, .E]).toFinset.card = 6 ∧
      (trieList [.t, .j, .a, .b]).toFinset.card = 5 ∧ (trieList [.t, .j]).toFinset.card = 4 ∧
      (trieList [.j]).toFinset.card = 2 ∧ (trieList [.a, .b]).toFinset.card = 4 ∧
      (trieList [.a, .b, .E]).toFinset.card = 6 ∧ (trieList []).toFinset.card = 0 := by
  decide

/-- The number of trie states under a state. -/
theorem card_inner (q : St Q m) :
    Nat.card {p // (aut δ s f).Inner dec q p} = (trieList (reads f q)).toFinset.card := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ inner_iff),
    Nat.card_eq_fintype_card, Fintype.card_coe]

/-- For `m ≥ 1`, a sum over `i < m` of `4`, or `2` for the last `i`, is `4m - 2`. -/
theorem sum_last_two (m : ℕ) (hm : 0 < m) :
    ∑ i : Fin m, (if (i : ℕ) + 1 < m then 4 else 2) = 4 * m - 2 := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Nat.add_lt_add_iff_right, Fin.is_lt, ↓reduceIte, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, Fin.val_last, Nat.lt_irrefl]
  omega

omit [DecidableEq Q] in
/-- A sum over the states of `Q` of `6`, or `4` for the state `f`, is `6 |Q| - 2`. -/
theorem sum_but_one [Fintype Q] [DecidableEq Q] (f : Q) :
    ∑ p : Q, (if p = f then 4 else 6) = 6 * Fintype.card Q - 2 := by
  have hpos : 0 < Fintype.card Q := Fintype.card_pos_iff.2 ⟨f⟩
  have h : ∀ x ∈ Finset.univ.erase f, (if x = f then 4 else 6) = 6 := fun x hx ↦ by
    simp only [Finset.ne_of_mem_erase hx, ↓reduceIte]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ f),
    Finset.sum_congr rfl h, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ f), Finset.card_univ, smul_eq_mul]
  simp only [↓reduceIte]
  omega

/-- The exact number of states of the coded automaton, for `m ≥ 1`: six trie states under the root,
under every `h_i`, under `Z` and under every state of `Q` but `f`, five under `g`, four under `f`
and under every `c_i` but the last, two under the last `c_i`, and none under `T`, which is
`7 |Q| + 12 m + 24` states. -/
theorem card_states [Finite Q] (hm : 0 < m) :
    Nat.card {t // (aut δ s f).Used dec t} = 7 * Nat.card Q + 12 * m + 24 := by
  have : Fintype Q := Fintype.ofFinite Q
  have hfin : ∀ q : St Q m, Finite {p // (aut δ s f).Inner dec q p} := fun q ↦
    Finite.of_equiv {p // p ∈ (trieList (reads f q)).toFinset}
      (Equiv.subtypeEquivRight fun _ ↦ inner_iff.symm)
  obtain ⟨k0, k1, k2, k3, k4, k5, k6, k7⟩ := card_trieList
  have hroot : (trieList (reads f (stEquiv.symm (.inl (.inl 0)) : St Q m))).toFinset.card = 6 := by
    change (trieList (reads f (.root : St Q m))).toFinset.card = 6
    simp only [reads, hm, ↓reduceIte]
    exact k0
  have hg : (trieList (reads f (stEquiv.symm (.inl (.inl 1)) : St Q m))).toFinset.card = 5 := k2
  have hT : (trieList (reads f (stEquiv.symm (.inl (.inl 2)) : St Q m))).toFinset.card = 0 := k7
  have hZ : (trieList (reads f (stEquiv.symm (.inl (.inl 3)) : St Q m))).toFinset.card = 6 := k1
  have hh : ∀ i : Fin (m + 1),
    (trieList (reads f (stEquiv.symm (.inl (.inr i)) : St Q m))).toFinset.card = 6 :=
    fun _ ↦ k1
  have hc : ∀ i : Fin m,
      (trieList (reads f (stEquiv.symm (.inr (.inl i)) : St Q m))).toFinset.card =
      if (i : ℕ) + 1 < m then 4 else 2 := by
    intro i
    change (trieList (reads f (.c i : St Q m))).toFinset.card = _
    simp only [reads]
    split
    · exact k3
    · exact k4
  have hq : ∀ p : Q, (trieList (reads f (stEquiv.symm (.inr (.inr p)) : St Q m))).toFinset.card =
      if p = f then 4 else 6 := by
    intro p
    change (trieList (reads f (.q p : St Q m))).toFinset.card = _
    simp only [reads]
    split
    · exact k5
    · exact k6
  have hQ : 0 < Fintype.card Q := Fintype.card_pos_iff.2 ⟨f⟩
  rw [card_used_sum, card_st]
  simp only [card_inner]
  rw [Fintype.sum_equiv stEquiv _
    (fun x ↦ (trieList (reads f (stEquiv.symm x : St Q m))).toFinset.card)
    (fun q ↦ by simp), Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fintype.sum_sum_type, Fin.sum_univ_four]
  simp only [hroot, hg, hT, hZ, hh, hc, hq, sum_last_two m hm, sum_but_one,
    Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, Nat.card_eq_fintype_card]
  omega

/-! ### The lower bound -/

/-- A word of bits that, placed after zero or one bit and filled up to whole blocks, decodes to
words that occur is not a certified split window at any origin: it occurs in completely tokenizable
inputs at two offsets that differ by one, and tokens begin only at offsets divisible by three. -/
theorem not_certified_of_short (hm : 0 < m) {d : ℕ} (hd : ∀ w, Sends δ s f w → d ≤ w.length)
    {W : List Bool} (hW : W.length + 4 ≤ 3 * (m + d + 3)) (o : ℕ) :
    ¬ (caut δ s f).CertifiedWindow W o := by
  intro hcert
  have key : ∀ ρ, ρ ≤ 1 → 3 ∣ 6 + ρ + o := by
    intro ρ hρ
    obtain ⟨e, n, he⟩ : ∃ e n, ρ + W.length + e = 3 * n ∧ e ≤ 2 :=
      ⟨(3 - (ρ + W.length) % 3) % 3,
        (ρ + W.length + (3 - (ρ + W.length) % 3) % 3) / 3, by omega, by omega⟩
    have hlen : (List.replicate ρ false ++ W ++ List.replicate e false).length = 3 * n := by
      simp only [List.length_append, List.length_replicate]
      exact he.1
    obtain ⟨hcod, hn⟩ := coded_decode n hlen
    have hnb : NoBad δ s f (decode (List.replicate ρ false ++ W ++ List.replicate e false)) :=
      noBad_of_length_lt hd (by rw [hn]; omega)
    have hcomp : (caut δ s f).Complete
        (([false, false, false, true, true, true] ++ List.replicate ρ false) ++
          W ++ List.replicate e false) := by
      rw [codedTrie_complete]
      have hc : Coded dec ([false, false, false] ++ ([true, true, true] ++
          (List.replicate ρ false ++ W ++ List.replicate e false))) _ :=
        Coded.cons (g := .H) rfl (Coded.cons (g := .E) rfl hcod)
      have := (hc.complete_iff (A := aut δ s f) isCode_dec).2 (complete_HE hm hnb)
      simpa using this
    have hb := (hcert.2 _ _ hcomp).boundary
    obtain ⟨k, hk⟩ := dvd_of_boundary hb
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate] at hk
    exact ⟨k, by omega⟩
  have h0 := key 0 (Nat.zero_le 1)
  have h1 := key 1 (Nat.le_refl 1)
  omega

/-- Every certified split window of the coded token set, witnessed or not, exists only when some
word leads every `s_i` to `f`, and then has at least `3 (m + d + 3) - 3` bits, for `d` the least
length of such a word. -/
theorem certified_lower_bound (hm : 0 < m) {W : List Bool} {o : ℕ}
    (h : (caut δ s f).CertifiedWindow W o) :
    (∃ w, Sends δ s f w) ∧
      ∀ z, Sends δ s f z → (∀ w, Sends δ s f w → z.length ≤ w.length) →
        3 * (m + z.length + 3) - 3 ≤ W.length := by
  constructor
  · by_contra hno
    exact not_certified_of_short (d := W.length) hm (fun w hw ↦ absurd ⟨w, hw⟩ hno) (by omega) o h
  · intro z _ hmin
    by_contra hlt
    exact not_certified_of_short hm hmin (by omega) o h

/-! ### The witnessed window -/

/-- The coding `K` of the word `H t^m j z E`, with `E` written `111`. -/
def codeK (m : ℕ) (z : List Bool) : List Bool := encode enc (badWord m z)

/-- The window `Y = 1 K 1 K 1 000`. -/
def windowY (m : ℕ) (z : List Bool) : List Bool :=
  true :: (codeK m z ++ true :: (codeK m z ++ [true, false, false, false]))

/-- The coding `K` of `H t^m j z E` has `3 (m + |z| + 3)` bits. -/
theorem length_codeK (m : ℕ) (z : List Bool) : (codeK m z).length = 3 * (m + z.length + 3) := by
  rw [codeK, length_encode, length_badWord]

/-- The window `Y` has `6 L + 6` bits, for `L = m + |z| + 3`. -/
theorem length_windowY (m : ℕ) (z : List Bool) :
    (windowY m z).length = 6 * (m + z.length + 3) + 6 := by
  simp only [windowY, List.length_cons, List.length_append, length_codeK, List.length_nil]
  omega

/-- The coding `K` of a bad word does not stand at a block boundary of a completely tokenizable
input. -/
theorem not_complete_codeK {z : List Bool} (hz : Sends δ s f z) {p r : List Bool}
    (hp : 3 ∣ p.length) :
    ¬ (caut δ s f).Complete (p ++ codeK m z ++ r) := by
  intro hx
  obtain ⟨y, hy, hcomp⟩ := (coded_complete isCode_dec).1 (codedTrie_complete.1 hx)
  rw [List.append_assoc] at hy
  obtain ⟨y₁, y', rfl, -, hy'⟩ := coded_split hy hp
  obtain ⟨y₂, y₃, rfl, hy₂, -⟩ := coded_split hy' ⟨_, length_codeK m z⟩
  obtain rfl := hy₂.unique isCode_dec (coded_encode (badWord m z))
  exact not_complete_bad ⟨z, hz, rfl⟩ (by simpa using hcomp)

/-- In every completely tokenizable input that contains `Y`, the token containing the last bit of
`Y` begins at the first of the last three bits of `Y`. -/
theorem certified_windowY {z : List Bool} (hz : Sends δ s f z) :
    (caut δ s f).CertifiedWindow (windowY m z) (6 * (m + z.length + 3) + 3) := by
  refine ⟨by rw [length_windowY]; omega, fun u v hx ↦ ?_⟩
  have hK := length_codeK m z
  have h3 : u.length % 3 = 0 := by
    by_contra h0
    rcases (by omega : u.length % 3 = 2 ∨ u.length % 3 = 1) with h2 | h1
    · refine not_complete_codeK (p := u ++ [true])
        (r := true :: (codeK m z ++ [true, false, false, false]) ++ v) hz ?_ ?_
      · rw [List.length_append, List.length_singleton]
        omega
      · simpa [windowY] using hx
    · refine not_complete_codeK (p := u ++ true :: (codeK m z ++ [true]))
        (r := [true, false, false, false] ++ v) hz ?_ ?_
      · simp only [List.length_append, List.length_cons, List.length_nil, hK]
        omega
      · simpa [windowY] using hx
  obtain ⟨y, hy, hcomp⟩ := (coded_complete isCode_dec).1 (codedTrie_complete.1 hx)
  have e : u ++ windowY m z ++ v =
      (u ++ true :: (codeK m z ++ true :: (codeK m z ++ [true]))) ++
        ([false, false, false] ++ v) := by
    simp [windowY]
  have hplen : (u ++ true :: (codeK m z ++ true :: (codeK m z ++ [true]))).length =
      u.length + 6 * (m + z.length + 3) + 3 := by
    simp only [List.length_append, List.length_cons, List.length_nil, hK]
    omega
  have hy0 := hy
  rw [e] at hy
  obtain ⟨y₁, y', rfl, hy₁, hy'⟩ := coded_split hy (by rw [hplen]; omega)
  obtain ⟨y₂, y₃, rfl, hy₂, -⟩ := coded_split hy' (by decide)
  obtain rfl : [Sym.H] = y₂ := decode_of_coded hy₂
  have hl1 := coded_length hy₁
  rw [hplen] at hl1
  have hb := boundary_H (hcomp : (aut δ s f).Complete (y₁ ++ .H :: y₃))
  have hcov : (aut δ s f).Covers (y₁ ++ ([Sym.H] ++ y₃)) y₁.length y₁.length :=
    covers_iff.2 ⟨hb, Nat.le_refl _, by rw [hcomp]; simp, fun i h1 h2 ↦ absurd h1 (Nat.not_lt.2 h2)⟩
  have hlen : (y₁ ++ ([Sym.H] ++ y₃)).length = y₁.length + 1 + y₃.length := by
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  have hp0 := codePos_eq hy0 (j := y₁.length) (by omega)
  have hp1 := codePos_eq hy0 (j := y₁.length + 1) (by omega)
  have hcov' := (hy0.covers_iff (A := aut δ s f) isCode_dec (s := y₁.length) (p := y₁.length)
    (i := u.length + (windowY m z).length - 1) (Nat.le_refl _) (by omega)
    (by rw [hp0, length_windowY]; omega) (by rw [hp1, length_windowY]; omega)).2 hcov
  rw [codedTrie_covers]
  rw [hp0] at hcov'
  rwa [show u.length + (6 * (m + z.length + 3) + 3) = 3 * y₁.length by omega]

/-- The block of a symbol other than `H` does not complete a block `000` with one bit or with two
bits, not both `0`, carried over from before, and its last two bits are not both `0`. -/
theorem enc_shape {g : Sym} (hg : g ≠ .H) :
    ∃ g₀ g₁ g₂, enc g = [g₀, g₁, g₂] ∧ (∀ c, sym c g₀ g₁ ≠ .H) ∧ (g₁ || g₂) = true ∧
      ∀ c₁ c₂, (c₁ || c₂) = true → sym c₁ c₂ g₀ ≠ .H := by
  cases g
  · exact absurd rfl hg
  all_goals exact ⟨_, _, _, rfl, by decide, by decide, by decide⟩

/-- The coding of a word without `H`, read one bit late, decodes to a word without `H`. -/
theorem decode_shift_one {x : List Sym} (hx : Sym.H ∉ x) :
    ∀ c : Bool, ∃ (ys : List Sym) (c' : Bool), Sym.H ∉ ys ∧
      ∀ rest, decode (c :: (encode enc x ++ rest)) = ys ++ decode (c' :: rest) := by
  induction x with
  | nil => exact fun c ↦ ⟨[], c, by simp, fun rest ↦ rfl⟩
  | cons g x ih =>
    intro c
    obtain ⟨g₀, g₁, g₂, hg, h1, -, -⟩ := enc_shape (g := g) fun e ↦ hx (e ▸ List.mem_cons_self)
    obtain ⟨ys, c', hys, h⟩ := ih (fun h ↦ hx (List.mem_cons_of_mem _ h)) g₂
    refine ⟨sym c g₀ g₁ :: ys, c', ?_, fun rest ↦ ?_⟩
    · simpa using ⟨fun e ↦ h1 c e.symm, hys⟩
    · simp only [encode_cons, hg, List.cons_append, List.nil_append, decode, h]

/-- The coding of a word without `H`, read two bits late after two bits not both `0`, decodes to a
word without `H`, and the two bits left over are not both `0`. -/
theorem decode_shift_two {x : List Sym} (hx : Sym.H ∉ x) :
    ∀ c₁ c₂ : Bool, (c₁ || c₂) = true →
      ∃ (ys : List Sym) (c₁' c₂' : Bool), Sym.H ∉ ys ∧ (c₁' || c₂') = true ∧
      ∀ rest, decode (c₁ :: c₂ :: (encode enc x ++ rest)) = ys ++ decode (c₁' :: c₂' :: rest) := by
  induction x with
  | nil => exact fun c₁ c₂ hc ↦ ⟨[], c₁, c₂, by simp, hc, fun rest ↦ rfl⟩
  | cons g x ih =>
    intro c₁ c₂ hc
    obtain ⟨g₀, g₁, g₂, hg, -, h2, h3⟩ := enc_shape (g := g) fun e ↦ hx (e ▸ List.mem_cons_self)
    obtain ⟨ys, c₁', c₂', hys, hc', h⟩ := ih (fun h ↦ hx (List.mem_cons_of_mem _ h)) g₁ g₂ h2
    refine ⟨sym c₁ c₂ g₀ :: ys, c₁', c₂', ?_, hc', fun rest ↦ ?_⟩
    · simpa using ⟨fun e ↦ h3 c₁ c₂ hc e.symm, hys⟩
    · simp only [encode_cons, hg, List.cons_append, List.nil_append, decode, h]

/-- No letter is `H`. -/
theorem letter_ne_H (x : Bool) : letter x ≠ .H := by
  cases x <;> simp [letter]

/-- Cut into blocks from its first bit, `Y` decodes to a word whose only `H` is its last symbol. -/
theorem decode_windowY (hm : 0 < m) (z : List Bool) :
    ∃ ys : List Sym, Sym.H ∉ ys ∧ decode (windowY m z) = ys ++ [.H] := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hfree : Sym.H ∉ List.replicate m Sym.t ++ .j :: (z.map letter ++ [.E]) := by
    simp [letter_ne_H]
  have hK : codeK (m + 1) z = false :: false :: false :: true :: false :: true ::
      encode enc (List.replicate m Sym.t ++ .j :: (z.map letter ++ [.E])) := by
    simp [codeK, badWord, List.replicate_succ, enc]
  obtain ⟨ys₁, c, hys₁, h1⟩ := decode_shift_one hfree true
  obtain ⟨ys₂, c₁, c₂, hys₂, -, h2⟩ := decode_shift_two hfree false true rfl
  refine ⟨.E :: .j :: ys₁ ++ sym c true false :: .E :: ys₂ ++ [sym c₁ c₂ true], ?_, ?_⟩
  · have hc : sym c true false ≠ .H := by cases c <;> decide
    have hc' : sym c₁ c₂ true ≠ .H := by cases c₁ <;> cases c₂ <;> decide
    simpa using ⟨hys₁, fun e ↦ hc e.symm, hys₂, fun e ↦ hc' e.symm⟩
  · simp only [windowY, hK, List.cons_append, decode, h1, h2, sym,
      List.append_assoc, List.nil_append]

omit [DecidableEq Q] in
/-- A word whose only `H` is its last symbol has no bad factor. -/
theorem noBad_of_H_last {ys : List Sym} (hys : Sym.H ∉ ys) : NoBad δ s f (ys ++ [.H]) := by
  rintro u X v h ⟨w, -, rfl⟩
  have hlen := congrArg List.length h
  simp only [List.length_append, length_badWord, List.length_cons, List.length_nil] at hlen
  have hget := congrArg (fun l ↦ l[u.length]?) h
  simp only [badWord, List.append_assoc, List.cons_append] at hget
  rw [List.getElem?_append_left (by omega),
    List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero] at hget
  exact hys (List.mem_of_getElem? hget)

/-- The window `Y` occurs in a completely tokenizable input: the blocks `000` and `111` followed by
`Y`. -/
theorem occurs_windowY (hm : 0 < m) (z : List Bool) : (caut δ s f).Occurs (windowY m z) := by
  obtain ⟨ys, hys, hdec⟩ := decode_windowY hm z
  have hd : 3 ∣ (windowY m z).length := by
    rw [length_windowY]
    omega
  have hc : Coded dec ([false, false, false] ++ ([true, true, true] ++ windowY m z)) _ :=
    Coded.cons (g := .H) rfl (Coded.cons (g := .E) rfl (coded_iff.2 ⟨hd, rfl⟩))
  refine ⟨[false, false, false, true, true, true], [], ?_⟩
  rw [codedTrie_complete, List.append_nil]
  refine (hc.complete_iff (A := aut δ s f) isCode_dec).2 (complete_HE hm ?_)
  rw [hdec]
  exact noBad_of_H_last hys

/-- The window `Y = 1 K 1 K 1 000`, with its origin at the first of its last three bits, is a
witnessed certified split window of the coded token set. -/
theorem witnessed_windowY (hm : 0 < m) {z : List Bool} (hz : Sends δ s f z) :
    (caut δ s f).Witnessed (windowY m z) (6 * (m + z.length + 3) + 3) :=
  ⟨certified_windowY hz, occurs_windowY hm z⟩

/-! ### The combined statement -/

omit [DecidableEq Q] in
/-- A shortest word that leads every `s_i` to `f` exists as soon as some word does. -/
theorem exists_shortest (h : ∃ w, Sends δ s f w) :
    ∃ z, Sends δ s f z ∧ ∀ w, Sends δ s f w → z.length ≤ w.length := by
  classical
  have h' : ∃ n, ∃ w, Sends δ s f w ∧ w.length = n := by
    obtain ⟨w, hw⟩ := h
    exact ⟨_, w, hw, rfl⟩
  obtain ⟨z, hz, hlen⟩ := Nat.find_spec h'
  exact ⟨z, hz, fun w hw ↦ hlen ▸ Nat.find_min' h' ⟨w, hw, rfl⟩⟩

/-- The coded token set has a certified split window exactly when it has a witnessed one, and
exactly when some word leads every `s_i` to `f`. -/
theorem certified_iff (hm : 0 < m) :
    ((∃ W o, (caut δ s f).CertifiedWindow W o) ↔ ∃ w, Sends δ s f w) ∧
      ((∃ W o, (caut δ s f).Witnessed W o) ↔ ∃ w, Sends δ s f w) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨W, o, h⟩
    exact (certified_lower_bound hm h).1
  · rintro ⟨z, hz⟩
    exact ⟨_, _, certified_windowY hz⟩
  · rintro ⟨W, o, h⟩
    exact (certified_lower_bound hm h.1).1
  · rintro ⟨z, hz⟩
    exact ⟨_, _, witnessed_windowY hm hz⟩

omit [DecidableEq Q] in
/-- A word that leads every `s_i` to one state can be continued to `f` when `f` is reached from
every state, so some word leads the `s_i` to one state exactly when some word leads them to `f`. -/
theorem sends_one_iff (hsc : ∀ p p' : Q, ∃ w : List Bool, w.foldl δ p = p') :
    (∃ (w : List Bool) (p : Q), ∀ i, w.foldl δ (s i) = p) ↔ ∃ w, Sends δ s f w := by
  constructor
  · rintro ⟨w, p, hw⟩
    obtain ⟨w', hw'⟩ := hsc p f
    exact ⟨w ++ w', fun i ↦ by rw [List.foldl_append, hw i, hw']⟩
  · rintro ⟨w, hw⟩
    exact ⟨w, f, hw⟩

/-! ### Instances -/

/-- The automaton with two states that both letters exchange. -/
def swap (p : Fin 2) (_ : Bool) : Fin 2 := p + 1

/-- In the automaton `swap` every state is reached from every state. -/
theorem swap_connected (p p' : Fin 2) : ∃ w : List Bool, w.foldl swap p = p' := by
  by_cases h : p = p'
  · exact ⟨[], h⟩
  · exact ⟨[false], by decide +revert⟩

/-- In the automaton `swap` a word leads distinct states to distinct states. -/
theorem foldl_swap_injective (w : List Bool) :
    ∀ {p p' : Fin 2}, w.foldl swap p = w.foldl swap p' → p = p' := by
  induction w with
  | nil => exact fun h ↦ h
  | cons x w ih => exact fun h ↦ add_right_cancel (ih h)

/-- With the one state `0` and `f = 0` the empty word leads the state to `f`, so `d = 0` and
`L = 4`. The word `H t j E` is bad and does not occur, and `H t j` occurs. The coded automaton has
`50` states, all live. Every certified split window of it has at least `9` bits, and the window `Y`
of `30` bits is witnessed at the origin `27`. -/
theorem instance_one :
    Bad swap (fun _ : Fin 1 ↦ 0) 0 [.H, .t, .j, .E] ∧
      ¬ (aut swap (fun _ : Fin 1 ↦ 0) 0).Occurs [.H, .t, .j, .E] ∧
      (aut swap (fun _ : Fin 1 ↦ 0) 0).Occurs [.H, .t, .j] ∧
      Nat.card {t // (aut swap (fun _ : Fin 1 ↦ 0) 0).Used dec t} = 50 ∧
      (∀ t, (caut swap (fun _ : Fin 1 ↦ 0) 0).Live t) ∧
      (∀ W o, (caut swap (fun _ : Fin 1 ↦ 0) 0).CertifiedWindow W o → 9 ≤ W.length) ∧
      windowY 1 [] =
        [true, false, false, false, true, false, true, false, true, false, true, true, true,
        true, false, false, false, true, false, true, false, true, false, true, true, true,
        true, false, false, false] ∧
      (caut swap (fun _ : Fin 1 ↦ 0) 0).Witnessed (windowY 1 []) 27 := by
  have hz : Sends swap (fun _ : Fin 1 ↦ 0) 0 [] := fun _ ↦ rfl
  have hmin : ∀ w, Sends swap (fun _ : Fin 1 ↦ 0) 0 w →
    ([] : List Bool).length ≤ w.length := fun _ _ ↦
    Nat.zero_le _
  obtain ⟨h1, -, h3, h4⟩ := shortest_bad Nat.one_pos hz hmin
  refine ⟨h1, h3, h4 _ (by decide), ?_,
    live_coded Nat.one_pos swap_connected ⟨1, by decide⟩, ?_, rfl,
    witnessed_windowY Nat.one_pos hz⟩
  · rw [card_states Nat.one_pos, Nat.card_eq_fintype_card, Fintype.card_fin]
  · intro W o h
    exact (certified_lower_bound Nat.one_pos h).2 [] hz hmin

/-- With both states and `f = 0` no word leads both states to `f`: every word over the six symbols
occurs, and the coded token set has no certified split window. -/
theorem instance_two :
    (∀ w, ¬ Sends swap (fun i : Fin 2 ↦ i) 0 w) ∧
      (∀ x, (aut swap (fun i : Fin 2 ↦ i) 0).Occurs x) ∧
      ¬ ∃ W o, (caut swap (fun i : Fin 2 ↦ i) 0).CertifiedWindow W o := by
  have hno : ∀ w, ¬ Sends swap (fun i : Fin 2 ↦ i) 0 w := fun w hw ↦
    absurd (foldl_swap_injective w ((hw 0).trans (hw 1).symm)) (by decide)
  refine ⟨hno, occurs_of_not_sends (by decide) hno, ?_⟩
  rintro ⟨W, o, h⟩
  obtain ⟨w, hw⟩ := (certified_lower_bound (by decide) h).1
  exact hno w hw

end Plain

end SplitWindows
