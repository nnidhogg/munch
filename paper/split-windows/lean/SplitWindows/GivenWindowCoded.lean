module

public import SplitWindows.Coding
public import SplitWindows.GivenWindowLive

/-!
# Theorem 13 over live automata, coded

The hardness constructions of Theorem 13 (A given window) over automata whose states are all live,
coded over three symbols and over two: every symbol of the seven-symbol construction is written as a
codeword of a prefix code and every state reads the codewords of its symbols through a trie of fresh
states.

Over three symbols `a` is written `2`, `c` is written `1`, and `0`, `1`, `e`, `#`, `!` are written
`0 1^i 0` for `i = 0, 1, 2, 3, 4` in this order; the window is `21`. Over two symbols `a` is written
`1`, `c` is written `01`, and the other five are written `00 1^i 00` in the same order; the window
is `101`. For each code the file proves that the window occurs in a completely tokenizable coded
input only at a codeword boundary, as the coding of an occurrence of `ac`, that every state of the
coded automaton is live, that its start state neither accepts nor is entered, and that the pair of
the window and the origin `0` is a certified split window, and a witnessed one, exactly when no path
leads from `s` to `t`. No complexity class is formalized.
-/

@[expose] public section

namespace SplitPoints

section Marker

variable {β : Type*} {Γ : Type*} {enc : Γ → List β}

/-- A byte that the codewords hold only as a first byte begins a codeword wherever it occurs in a
coding: what precedes it is a coding. -/
theorem encode_before_marker {b : β} (hb : ∀ g, b ∉ (enc g).tail) {uc r : List β} {y : List Γ}
    (h : encode enc y = uc ++ b :: r) : ∃ u, uc = encode enc u := by
  induction y generalizing uc with
  | nil => simp at h
  | cons g y ih =>
    rw [encode_cons, List.append_eq_append_iff] at h
    rcases h with ⟨a', rfl, h'⟩ | ⟨c', hg, h'⟩
    · obtain ⟨u, rfl⟩ := ih h'
      exact ⟨g :: u, by rw [encode_cons]⟩
    · cases c' with
      | nil => exact ⟨[g], by simp [hg]⟩
      | cons d c'' =>
        cases (List.cons.inj h').1
        cases uc with
        | nil => exact ⟨[], rfl⟩
        | cons x uc' => exact absurd (by rw [hg]; simp) (hb g)

end Marker

namespace Automaton

variable {β : Type*} {Γ : Type*} {σ : Type*} {τ : Type*}
  {A : Automaton Γ σ τ} {dec : List β → Option Γ}

/-- When nothing enters the start state, nothing enters the start state of the coded automaton. -/
theorem coded_step_ne_init (h : ∀ q g, A.step q g ≠ some A.init) (sp : σ × List β) (c : β) :
    (A.coded dec).step sp c ≠ some (A.coded dec).init := by
  intro hs
  rcases (coded_step_eq_some (q := sp.1) (p := sp.2) (q' := A.init) (p' := [])).1 hs with
    ⟨g, -, hg, -⟩ | ⟨-, -, -, hp⟩
  · exact h _ _ hg
  · simp at hp

/-- The same for the coded automaton on its used states. -/
theorem codedTrie_step_ne_init (h : ∀ q g, A.step q g ≠ some A.init) (sp : {s // A.Used dec s})
    (c : β) :
    (A.codedTrie dec).step sp c ≠ some (A.codedTrie dec).init :=
  fun hs ↦ coded_step_ne_init h sp.1 c (restrict_step.1 hs)

end Automaton

end SplitPoints

namespace SplitWindows

namespace GivenWindowCoded

open SplitPoints SplitPoints.Automaton Relation GivenWindowLive

variable {N : ℕ} {E : Fin N → Fin N → Prop} {s t : Fin N}

/-! ### The seven-symbol automaton under a code -/

section Generic

variable {β : Type*} {enc : Sym → List β} (hne : ∀ g, enc g ≠ [])
  (hpf : ∀ g g', enc g <+: enc g' → g = g')
include hne hpf

omit hne in
/-- An encoding of the symbols under which a codeword is a prefix of another only for equal symbols
is injective. -/
theorem enc_injective : Function.Injective enc := fun g g' e ↦ hpf g g' (e ▸ List.prefix_refl _)

omit hne in
/-- Under an encoding of the symbols under which a codeword is a prefix of another only for equal
symbols, every symbol on a transition of the token automaton has a codeword. -/
theorem enc_covers (q : St N) (g : Sym) (q' : St N) (_ : (aut E s t).step q g = some q') :
    ∃ k, decOfEnc enc k = some g :=
  ⟨enc g, (decOfEnc_eq_some (enc_injective hpf)).2 rfl⟩

/-- Every state of the coded automaton is live. -/
theorem coded_live_all (sp : {sp // (aut E s t).Used (decOfEnc enc) sp}) :
    ((aut E s t).codedTrie (decOfEnc enc)).Live sp :=
  codedTrie_live_all (isCode_decOfEnc hne hpf) (enc_covers hpf) live_all sp

omit hne hpf in
/-- The start state of the coded automaton does not accept. -/
theorem coded_not_accepting_init :
    ¬ ((aut E s t).codedTrie (decOfEnc enc)).Accepting
      ((aut E s t).codedTrie (decOfEnc enc)).init := by
  rw [codedTrie_accepting]
  exact fun h ↦ not_accepting_root (coded_accepting_init.1 h)

omit hne hpf in
/-- Nothing enters the start state of the coded automaton. -/
theorem coded_step_ne_init' (sp : {sp // (aut E s t).Used (decOfEnc enc) sp}) (c : β) :
    ((aut E s t).codedTrie (decOfEnc enc)).step sp c ≠
      some ((aut E s t).codedTrie (decOfEnc enc)).init :=
  codedTrie_step_ne_init (fun _ _ h ↦ step_ne_root h rfl) sp c

/-- The start state of the coded automaton is not re-entrant. -/
theorem coded_not_reEntrant : ¬ ((aut E s t).codedTrie (decOfEnc enc)).ReEntrant := by
  rw [codedTrie_reEntrant, coded_reEntrant (isCode_decOfEnc hne hpf) (enc_covers hpf)]
  exact not_reEntrant

omit hne hpf in
/-- The accepting states of the coded automaton are the states `A` and `D`. -/
theorem coded_accepting_iff (sp : {sp // (aut E s t).Used (decOfEnc enc) sp}) :
    ((aut E s t).codedTrie (decOfEnc enc)).Accepting sp ↔
      sp.1.2 = [] ∧ (sp.1.1 = .A ∨ sp.1.1 = .D) := by
  rw [codedTrie_accepting, coded_accepting, accepting_iff]

/-- An occurrence of an aligned coding of `ac` in a completely tokenizable coded input is the coding
of an occurrence of `ac` in a completely tokenizable input. -/
theorem coded_occurrence {Wc : List β} (hW : Wc = encode enc [.a, .c])
    (hal : (aut E s t).CodeAligned (decOfEnc enc) Wc) {uc vc : List β}
    (hx : ((aut E s t).codedTrie (decOfEnc enc)).Complete (uc ++ Wc ++ vc)) :
    ∃ u v, uc = encode enc u ∧ vc = encode enc v ∧ (aut E s t).Complete (u ++ [.a, .c] ++ v) := by
  have hinj := enc_injective hpf
  obtain ⟨u, v, hu, hv, hc⟩ :=
    hal.exists (isCode_decOfEnc hne hpf) ((coded_decOfEnc hinj).2 hW) (codedTrie_complete.1 hx)
  exact ⟨u, v, (coded_decOfEnc hinj).1 hu, (coded_decOfEnc hinj).1 hv, hc⟩

/-- For an aligned coding `Wc` of `ac`, the pair `(Wc, 0)` is a certified split window of the coded
automaton exactly when no path leads from `s` to `t`. -/
theorem coded_certifiedWindow_iff {Wc : List β} (hW : Wc = encode enc [.a, .c])
    (hal : (aut E s t).CodeAligned (decOfEnc enc) Wc) :
    ((aut E s t).codedTrie (decOfEnc enc)).CertifiedWindow Wc 0 ↔ ¬ ReflTransGen E s t := by
  rw [codedTrie_certifiedWindow]
  exact (certifiedWindow_coded (o := 0) (isCode_decOfEnc hne hpf) (enc_covers hpf)
    ((coded_decOfEnc (enc_injective hpf)).2 hW) hal).trans certifiedWindow_iff

/-- For an aligned coding `Wc` of `ac`, the pair `(Wc, 0)` is a witnessed split window of the coded
automaton exactly when no path leads from `s` to `t`. -/
theorem coded_witnessed_iff {Wc : List β} (hW : Wc = encode enc [.a, .c])
    (hal : (aut E s t).CodeAligned (decOfEnc enc) Wc) :
    ((aut E s t).codedTrie (decOfEnc enc)).Witnessed Wc 0 ↔ ¬ ReflTransGen E s t := by
  rw [codedTrie_witnessed]
  exact (witnessed_coded (o := 0) (isCode_decOfEnc hne hpf) (enc_covers hpf)
    ((coded_decOfEnc (enc_injective hpf)).2 hW) hal).trans witnessed_iff

end Generic

/-! ### Three symbols -/

/-- The code over three symbols: `a` is `2`, `c` is `1`, and `0`, `1`, `e`, `#`, `!` are `0 1^i 0`
for `i = 0, 1, 2, 3, 4`. -/
def enc3 : Sym → List (Fin 3)
  | .a => [2]
  | .c => [1]
  | .zero => [0, 0]
  | .one => [0, 1, 0]
  | .e => [0, 1, 1, 0]
  | .hash => [0, 1, 1, 1, 0]
  | .bang => [0, 1, 1, 1, 1, 0]

/-- No codeword over three symbols is empty. -/
theorem enc3_ne_nil (g : Sym) : enc3 g ≠ [] := by
  cases g <;> simp [enc3]

/-- The codewords over three symbols form a prefix code. -/
theorem enc3_prefix (g g' : Sym) (h : enc3 g <+: enc3 g') : g = g' := by
  cases g <;> cases g' <;> first | rfl | exact absurd h (by decide)

/-- The window `21` is the coding of `ac`. -/
theorem encode3_ac : ([2, 1] : List (Fin 3)) = encode enc3 [.a, .c] := rfl

/-- The token automaton over three symbols: the seven-symbol automaton with every symbol written as
its codeword and a trie of fresh states under every state. -/
noncomputable abbrev aut3 (E : Fin N → Fin N → Prop) (s t : Fin N) :
    Automaton (Fin 3) {sp // (aut E s t).Used (decOfEnc enc3) sp} Unit :=
  (aut E s t).codedTrie (decOfEnc enc3)

/-- The byte `2` is the codeword of `a` and nothing else, so the window `21` occurs in a coding only
at a codeword boundary. -/
theorem aligned3 : (aut E s t).CodeAligned (decOfEnc enc3) [2, 1] := by
  intro uc vc hx
  have hinj := enc_injective enc3_prefix
  obtain ⟨y, hy, -⟩ := (coded_complete (isCode_decOfEnc enc3_ne_nil enc3_prefix)).1 hx
  have h := (coded_decOfEnc hinj).1 hy
  rw [List.append_assoc] at h
  obtain ⟨u, rfl⟩ :=
    encode_before_marker (b := (2 : Fin 3)) (fun g ↦ by cases g <;> decide) (r := 1 :: vc) h.symm
  exact ⟨u, (coded_decOfEnc hinj).2 rfl⟩

/-- Every state of the automaton over three symbols is live. -/
theorem live3 (sp : {sp // (aut E s t).Used (decOfEnc enc3) sp}) : (aut3 E s t).Live sp :=
  coded_live_all enc3_ne_nil enc3_prefix sp

/-- The window `21` occurs in a completely tokenizable coded input only as the coding of an
occurrence of `ac`. -/
theorem occurrence3 {uc vc : List (Fin 3)} (hx : (aut3 E s t).Complete (uc ++ [2, 1] ++ vc)) :
    ∃ u v, uc = encode enc3 u ∧ vc = encode enc3 v ∧ (aut E s t).Complete (u ++ [.a, .c] ++ v) :=
  coded_occurrence enc3_ne_nil enc3_prefix encode3_ac aligned3 hx

/-- Over three symbols the pair `(21, 0)` is a certified split window exactly when no path leads
from `s` to `t`. -/
theorem certifiedWindow3_iff : (aut3 E s t).CertifiedWindow [2, 1] 0 ↔ ¬ ReflTransGen E s t :=
  coded_certifiedWindow_iff enc3_ne_nil enc3_prefix encode3_ac aligned3

/-- Over three symbols the pair `(21, 0)` is a witnessed split window exactly when no path leads
from `s` to `t`. -/
theorem witnessed3_iff : (aut3 E s t).Witnessed [2, 1] 0 ↔ ¬ ReflTransGen E s t :=
  coded_witnessed_iff enc3_ne_nil enc3_prefix encode3_ac aligned3

/-! ### Two symbols -/

/-- The code over two symbols, `false` for the byte `0` and `true` for the byte `1`: `a` is `1`, `c`
is `01`, and `0`, `1`, `e`, `#`, `!` are `00 1^i 00` for `i = 0, 1, 2, 3, 4`. -/
def enc2 : Sym → List Bool
  | .a => [true]
  | .c => [false, true]
  | .zero => [false, false, false, false]
  | .one => [false, false, true, false, false]
  | .e => [false, false, true, true, false, false]
  | .hash => [false, false, true, true, true, false, false]
  | .bang => [false, false, true, true, true, true, false, false]

/-- No codeword over two symbols is empty. -/
theorem enc2_ne_nil (g : Sym) : enc2 g ≠ [] := by
  cases g <;> simp [enc2]

/-- The codewords over two symbols form a prefix code. -/
theorem enc2_prefix (g g' : Sym) (h : enc2 g <+: enc2 g') : g = g' := by
  cases g <;> cases g' <;> first | rfl | exact absurd h (by decide)

/-- The window `101` is the coding of `ac`. -/
theorem encode2_ac : [true, false, true] = encode enc2 [.a, .c] := rfl

/-- The token automaton over two symbols: the seven-symbol automaton with every symbol written as
its codeword and a trie of fresh states under every state. -/
noncomputable abbrev aut2 (E : Fin N → Fin N → Prop) (s t : Fin N) :
    Automaton Bool {sp // (aut E s t).Used (decOfEnc enc2) sp} Unit :=
  (aut E s t).codedTrie (decOfEnc enc2)

/-- In a codeword `00 1^i 00`, a byte `1` is followed by `1` or by `00`. -/
theorem enc2_after_one {g : Sym} (hga : g ≠ .a) (hgc : g ≠ .c) {uc r : List Bool}
    (h : enc2 g = uc ++ true :: r) :
    r.head? = some true ∨ r.take 2 = [false, false] := by
  have key : ∀ i, (hi : i < (enc2 g).length) → (enc2 g)[i] = true →
      ((enc2 g).drop (i + 1)).head? = some true ∨
        ((enc2 g).drop (i + 1)).take 2 = [false, false] := by
    cases g <;> first | exact absurd rfl hga | exact absurd rfl hgc | decide
  have hi : uc.length < (enc2 g).length := by
    rw [h]
    simp
  have h1 := key uc.length hi (by simp [h])
  rwa [show (enc2 g).drop (uc.length + 1) = r by rw [h]; simp] at h1

/-- An occurrence of `101` in the coding of a word in which no `c` follows a `c` begins at a
codeword boundary. Its first byte is the codeword of `a`, the last byte of the codeword of `c`,
after which `01` would begin a second `c`, or a byte of a word `00 1^i 00`, after which `1` or `00`
follows. -/
theorem encode2_before_101 {y : List Sym} {uc vc : List Bool}
    (h : encode enc2 y = uc ++ true :: false :: true :: vc)
    (hcc : ∀ y₁ y₂, y ≠ y₁ ++ .c :: .c :: y₂) :
    ∃ u, uc = encode enc2 u := by
  induction y generalizing uc with
  | nil => simp at h
  | cons g y ih =>
    rw [encode_cons, List.append_eq_append_iff] at h
    rcases h with ⟨a', rfl, h'⟩ | ⟨c', hg, h'⟩
    · obtain ⟨u, rfl⟩ := ih h' fun y₁ y₂ e ↦ hcc (g :: y₁) y₂ (by rw [e]; rfl)
      exact ⟨g :: u, by rw [encode_cons]⟩
    · cases c' with
      | nil => exact ⟨[g], by simp [hg]⟩
      | cons d r =>
        cases (List.cons.inj h').1
        have h'' : false :: true :: vc = r ++ encode enc2 y := (List.cons.inj h').2
        by_cases hga : g = .a
        · subst hga
          cases uc with
          | nil => exact ⟨[], rfl⟩
          | cons x uc' => simp [enc2] at hg
        · exfalso
          by_cases hgc : g = .c
          · subst hgc
            have hr : r = [] := by
              rcases uc with _ | ⟨x, _ | ⟨x', uc''⟩⟩
              · simp only [enc2, List.nil_append, List.cons.injEq, Bool.false_eq_true,
                  false_and] at hg
              · simp only [enc2, List.cons_append, List.nil_append, List.cons.injEq, Bool.false_eq,
                  List.nil_eq, true_and] at hg
                exact hg.2
              · simp only [enc2, List.cons_append, List.cons.injEq, Bool.false_eq, Bool.true_eq,
                  List.nil_eq, List.append_eq_nil_iff, reduceCtorEq, and_false] at hg
            subst hr
            rw [List.nil_append] at h''
            cases y with
            | nil => simp at h''
            | cons g' y' =>
              rw [encode_cons] at h''
              cases g' <;> first | exact hcc [] y' rfl | simp [enc2] at h''
          · rcases enc2_after_one hga hgc hg with hh | hh
            · cases r with
              | nil => simp at hh
              | cons x r' =>
                simp only [List.head?_cons, Option.some.injEq] at hh
                subst hh
                simp at h''
            · rcases r with _ | ⟨x, _ | ⟨x', r''⟩⟩
              · simp at hh
              · simp at hh
              · simp only [List.take_succ_cons, List.take_zero, List.cons.injEq, and_true] at hh
                obtain ⟨rfl, rfl⟩ := hh
                simp at h''

/-- The window `101` occurs in a completely tokenizable coded input only at a codeword boundary. -/
theorem aligned2 : (aut E s t).CodeAligned (decOfEnc enc2) [true, false, true] := by
  intro uc vc hx
  have hinj := enc_injective enc2_prefix
  obtain ⟨y, hy, hcomp⟩ := (coded_complete (isCode_decOfEnc enc2_ne_nil enc2_prefix)).1 hx
  have h := (coded_decOfEnc hinj).1 hy
  rw [List.append_assoc] at h
  obtain ⟨u, rfl⟩ := encode2_before_101 (vc := vc) h.symm fun y₁ y₂ e ↦ not_complete_cc (e ▸ hcomp)
  exact ⟨u, (coded_decOfEnc hinj).2 rfl⟩

/-- Every state of the automaton over two symbols is live. -/
theorem live2 (sp : {sp // (aut E s t).Used (decOfEnc enc2) sp}) : (aut2 E s t).Live sp :=
  coded_live_all enc2_ne_nil enc2_prefix sp

/-- The window `101` occurs in a completely tokenizable coded input only as the coding of an
occurrence of `ac`. -/
theorem occurrence2 {uc vc : List Bool}
    (hx : (aut2 E s t).Complete (uc ++ [true, false, true] ++ vc)) :
    ∃ u v, uc = encode enc2 u ∧ vc = encode enc2 v ∧ (aut E s t).Complete (u ++ [.a, .c] ++ v) :=
  coded_occurrence enc2_ne_nil enc2_prefix encode2_ac aligned2 hx

/-- Over two symbols the pair `(101, 0)` is a certified split window exactly when no path leads from
`s` to `t`. -/
theorem certifiedWindow2_iff :
    (aut2 E s t).CertifiedWindow [true, false, true] 0 ↔ ¬ ReflTransGen E s t :=
  coded_certifiedWindow_iff enc2_ne_nil enc2_prefix encode2_ac aligned2

/-- Over two symbols the pair `(101, 0)` is a witnessed split window exactly when no path leads from
`s` to `t`. -/
theorem witnessed2_iff : (aut2 E s t).Witnessed [true, false, true] 0 ↔ ¬ ReflTransGen E s t :=
  coded_witnessed_iff enc2_ne_nil enc2_prefix encode2_ac aligned2

/-! ### A graph with a path and a graph with none -/

open GivenWindow in
/-- In the graph on two vertices with the single edge from `0` to `1`, the coded pairs are neither
certified nor witnessed for the question from `0` to `1`, and they are certified and witnessed for
the question from `1` to `0`. -/
theorem oneEdge_coded :
    (¬ (aut3 OneEdge 0 1).CertifiedWindow [2, 1] 0 ∧ ¬ (aut3 OneEdge 0 1).Witnessed [2, 1] 0 ∧
        (aut3 OneEdge 1 0).CertifiedWindow [2, 1] 0 ∧ (aut3 OneEdge 1 0).Witnessed [2, 1] 0) ∧
      ¬ (aut2 OneEdge 0 1).CertifiedWindow [true, false, true] 0 ∧
      ¬ (aut2 OneEdge 0 1).Witnessed [true, false, true] 0 ∧
      (aut2 OneEdge 1 0).CertifiedWindow [true, false, true] 0 ∧
      (aut2 OneEdge 1 0).Witnessed [true, false, true] 0 :=
  ⟨⟨fun h ↦ certifiedWindow3_iff.1 h oneEdge_path, fun h ↦ witnessed3_iff.1 h oneEdge_path,
      certifiedWindow3_iff.2 oneEdge_no_path, witnessed3_iff.2 oneEdge_no_path⟩,
    fun h ↦ certifiedWindow2_iff.1 h oneEdge_path, fun h ↦ witnessed2_iff.1 h oneEdge_path,
    certifiedWindow2_iff.2 oneEdge_no_path, witnessed2_iff.2 oneEdge_no_path⟩

end GivenWindowCoded

end SplitWindows
