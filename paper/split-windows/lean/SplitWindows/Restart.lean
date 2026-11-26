module

public import SplitWindows.Examples

/-!
# The discarded predecessor

Section 3, the discarded predecessor. The restarting variant of the model replaces the
acceptance-gated seed by a restart: a pair whose state cannot consume the byte is replaced by a pair
that begins a token at the current offset. Over `{a, abc, bx, x}` the variant certifies the window
`abx` at origin 2, which is not a certified split window, so the variant is unsound; the model
certifies `abx` at origin 1.
-/

@[expose] public section

namespace SplitPoints

namespace Automaton

universe u v w

variable {α : Type u} {σ : Type v} {τ : Type w} (A : Automaton α σ τ)

/-- One step of the restarting variant, reading byte `b` at offset `j`. The direct step with its
rename is the model's: a pair whose state consumes `b` into a live state moves there, with its
origin renamed to `j` when the rename is in force at its state and unchanged otherwise. There is no
acceptance-gated seed. A pair whose state cannot consume `b` into a live state is restarted: it is
replaced by `(δ(q₀, b), j)` when that target is live, and dropped otherwise. -/
def restartStep (C : Set (σ × Option ℕ)) (b : α) (j : ℕ) : Set (σ × Option ℕ) :=
  {p | (∃ q ω, (q, ω) ∈ C ∧ A.step q b = some p.1 ∧ A.Live p.1 ∧
          ((A.Renames q ∧ p.2 = some j) ∨ (¬ A.Renames q ∧ p.2 = ω))) ∨
        ((∃ q ω, (q, ω) ∈ C ∧ ¬ A.LiveDefined q b) ∧
          A.step A.init b = some p.1 ∧ A.Live p.1 ∧ p.2 = some j)}

/-- The variant's cloud after reading a word from offset `j` on, starting from `C`. -/
def restartAux : Set (σ × Option ℕ) → ℕ → List α → Set (σ × Option ℕ)
  | C, _, [] => C
  | C, j, b :: W => restartAux (restartStep A C b j) (j + 1) W

/-- The variant's cloud after the window `W`, from the model's initial cloud. -/
def restartCloud (W : List α) : Set (σ × Option ℕ) := A.restartAux A.cloud₀ 0 W

/-- The variant certifies `W` at origin `o`, by the model's criterion read on the variant's cloud.
-/
def RestartCertifies (W : List α) (o : ℕ) : Prop :=
  (A.restartCloud W).Nonempty ∧ o < W.length ∧ ∀ p ∈ A.restartCloud W, p.2 = some o

variable {A}

/-- The pairs after one step of the restarting variant, written out: a pair whose state consumes `b`
into a live state moves there with its origin renamed to `j` when the rename is in force and
unchanged otherwise, and when some pair cannot consume `b` into a live state the pair
`(δ(q₀, b), j)` is added when that target is live. -/
theorem mem_restartStep {C : Set (σ × Option ℕ)} {b : α} {j : ℕ} {p : σ × Option ℕ} :
    p ∈ A.restartStep C b j ↔
      (∃ q ω, (q, ω) ∈ C ∧ A.step q b = some p.1 ∧ A.Live p.1 ∧
          ((A.Renames q ∧ p.2 = some j) ∨ (¬ A.Renames q ∧ p.2 = ω))) ∨
        ((∃ q ω, (q, ω) ∈ C ∧ ¬ A.LiveDefined q b) ∧
          A.step A.init b = some p.1 ∧ A.Live p.1 ∧ p.2 = some j) :=
  Iff.rfl

/-- The variant's cloud after the empty window is the model's initial cloud. -/
@[simp] theorem restartCloud_nil : A.restartCloud [] = A.cloud₀ := rfl

/-- The variant reads `W ++ V` from offset `j` by reading `W` from `j` and then `V` from
`j + |W|`. -/
theorem restartAux_append (C : Set (σ × Option ℕ)) (j : ℕ) (W V : List α) :
    A.restartAux C j (W ++ V) = A.restartAux (A.restartAux C j W) (j + W.length) V := by
  induction W generalizing C j with
  | nil => rfl
  | cons b W ih =>
    rw [List.cons_append, restartAux, ih, restartAux, List.length_cons]
    congr 1
    omega

/-- The variant's cloud is stepped one byte at a time, at the offset of the byte. -/
theorem restartCloud_snoc (W : List α) (b : α) :
    A.restartCloud (W ++ [b]) = A.restartStep (A.restartCloud W) b W.length := by
  rw [restartCloud, restartAux_append, Nat.zero_add]
  rfl

/-! ### The executable variant -/

section RestartList

variable [DecidableEq σ]

/-- One step of the variant on lists. `live` lists the live states and `re` says whether `q₀` is
re-entrant. -/
def restartStepList (A : Automaton α σ τ) (live : List σ) (re : Bool) (C : List (σ × Option ℕ))
    (b : α) (j : ℕ) :
    List (σ × Option ℕ) :=
  C.filterMap (fun p ↦
      match A.step p.1 b with
      | none => none
      | some q' => if q' ∈ live then
        some (q', if p.1 = A.init ∧ re = false then some j else p.2) else none) ++
    if C.any (fun p ↦
        match A.step p.1 b with
        | none => true
        | some q' => decide (q' ∉ live)) = true then
      match A.step A.init b with
      | none => []
      | some q' => if q' ∈ live then [(q', some j)] else []
    else []

/-- The variant on lists after reading a word from offset `j` on. -/
def restartAuxList (A : Automaton α σ τ) (live : List σ) (re : Bool) :
    List (σ × Option ℕ) → ℕ → List α → List (σ × Option ℕ)
  | C, _, [] => C
  | C, j, b :: W => restartAuxList A live re (restartStepList A live re C b j) (j + 1) W

/-- The variant's cloud of a window, computed: a list that holds exactly the pairs of
`A.restartCloud W`. -/
def restartList (A : Automaton α σ τ) (live : List σ) (re : Bool) (W : List α) :
    List (σ × Option ℕ) :=
  restartAuxList A live re (live.map fun q ↦ (q, none)) 0 W

variable {live : List σ} {re : Bool}

/-- When `live` lists the live states and `re` says whether `q₀` is re-entrant, one step of the
variant on a list that holds the pairs of `C` holds exactly the pairs of the step of the variant on
`C`. -/
theorem mem_restartStepList (hlive : ∀ q, A.Live q ↔ q ∈ live) (hre : A.ReEntrant ↔ re = true)
    {Cl : List (σ × Option ℕ)} {C : Set (σ × Option ℕ)} (hC : ∀ p, p ∈ Cl ↔ p ∈ C) {b : α} {j : ℕ}
    {p : σ × Option ℕ} : p ∈ A.restartStepList live re Cl b j ↔ p ∈ A.restartStep C b j := by
  have hren : ∀ q, A.Renames q ↔ (q = A.init ∧ re = false) := fun q ↦ by
    rw [Renames, hre, Bool.not_eq_true]
  have hfail : (∃ q ω, (q, ω) ∈ C ∧ ¬ A.LiveDefined q b) ↔
      Cl.any (fun p ↦ match A.step p.1 b with
        | none => true
        | some q' => decide (q' ∉ live)) = true := by
    rw [List.any_eq_true]
    constructor
    · rintro ⟨q, ω, hmem, hnd⟩
      refine ⟨(q, ω), (hC _).2 hmem, ?_⟩
      dsimp only
      cases hstep : A.step q b with
      | none => rfl
      | some q' =>
        dsimp only
        exact decide_eq_true fun hl ↦ hnd ⟨q', hstep, (hlive _).2 hl⟩
    · rintro ⟨⟨q, ω⟩, hmem, ht⟩
      refine ⟨q, ω, (hC _).1 hmem, ?_⟩
      rintro ⟨q', hstep, hl⟩
      dsimp only at ht
      rw [hstep] at ht
      exact of_decide_eq_true ht ((hlive _).1 hl)
  rw [mem_restartStep, restartStepList, List.mem_append]
  refine or_congr ?_ ?_
  · rw [List.mem_filterMap]
    constructor
    · rintro ⟨⟨q, ω⟩, hmem, hf⟩
      dsimp only at hf
      cases hstep : A.step q b with
      | none =>
        rw [hstep] at hf
        cases hf
      | some q' =>
        rw [hstep] at hf
        dsimp only at hf
        by_cases hl : q' ∈ live
        · rw [ite_eq_left hl] at hf
          cases hf
          refine ⟨q, ω, (hC _).1 hmem, hstep, (hlive _).2 hl, ?_⟩
          by_cases hr : q = A.init ∧ re = false
          · exact Or.inl ⟨(hren q).2 hr, ite_eq_left hr⟩
          · exact Or.inr ⟨fun h ↦ hr ((hren q).1 h), ite_eq_right hr⟩
        · rw [ite_eq_right hl] at hf
          cases hf
    · rintro ⟨q, ω, hmem, hstep, hl, hor⟩
      refine ⟨(q, ω), (hC _).2 hmem, ?_⟩
      dsimp only
      rw [hstep]
      dsimp only
      rw [ite_eq_left ((hlive _).1 hl)]
      rcases hor with ⟨hr, h⟩ | ⟨hr, h⟩
      · rw [ite_eq_left ((hren q).1 hr), ← h]
      · rw [ite_eq_right (fun h' ↦ hr ((hren q).2 h')), ← h]
  · constructor
    · intro h
      split_ifs at h with hg
      · cases hstep : A.step A.init b with
        | none =>
          rw [hstep] at h
          cases h
        | some q' =>
          rw [hstep] at h
          dsimp only at h
          by_cases hl : q' ∈ live
          · rw [ite_eq_left hl, List.mem_singleton] at h
            subst h
            exact ⟨hfail.2 hg, rfl, (hlive _).2 hl, rfl⟩
          · rw [ite_eq_right hl] at h
            cases h
      · cases h
    · rintro ⟨hg, hstep, hl, h⟩
      rw [ite_eq_left (hfail.1 hg), hstep]
      dsimp only
      rw [ite_eq_left ((hlive _).1 hl), List.mem_singleton, ← h]

/-- When `live` lists the live states and `re` says whether `q₀` is re-entrant, the variant on lists
read over `W` from a list that holds the pairs of `C` holds exactly the pairs of the variant's cloud
read over `W` from `C`. -/
theorem mem_restartAuxList (hlive : ∀ q, A.Live q ↔ q ∈ live) (hre : A.ReEntrant ↔ re = true)
    (W : List α) :
    ∀ (Cl : List (σ × Option ℕ)) (C : Set (σ × Option ℕ)) (j : ℕ), (∀ p, p ∈ Cl ↔ p ∈ C) →
      ∀ p, p ∈ A.restartAuxList live re Cl j W ↔ p ∈ A.restartAux C j W := by
  induction W with
  | nil => exact fun Cl C j h ↦ h
  | cons b W ih => exact fun Cl C j h ↦ ih _ _ _ fun p ↦ mem_restartStepList hlive hre h

/-- The executable variant is the variant. -/
theorem mem_restartList (hlive : ∀ q, A.Live q ↔ q ∈ live) (hre : A.ReEntrant ↔ re = true)
    {W : List α} {p : σ × Option ℕ} :
    p ∈ A.restartList live re W ↔ p ∈ A.restartCloud W := by
  refine mem_restartAuxList hlive hre W _ _ 0 (fun p ↦ ?_) p
  rw [mem_cloud₀, List.mem_map]
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨(hlive q).2 hq, rfl⟩
  · rintro ⟨hq, hω⟩
    exact ⟨p.1, (hlive _).1 hq, by rw [← hω]⟩

/-- The variant's certificate, read on the executable variant. -/
theorem restartCertifies_iff_restartList (hlive : ∀ q, A.Live q ↔ q ∈ live)
    (hre : A.ReEntrant ↔ re = true) {W : List α} {o : ℕ} :
    A.RestartCertifies W o ↔
      A.restartList live re W ≠ [] ∧ o < W.length ∧
        ∀ p ∈ A.restartList live re W, p.2 = some o := by
  constructor
  · rintro ⟨⟨p, hp⟩, ho, hall⟩
    exact ⟨List.ne_nil_of_mem ((mem_restartList hlive hre).2 hp), ho,
      fun p hp ↦ hall p ((mem_restartList hlive hre).1 hp)⟩
  · rintro ⟨hne, ho, hall⟩
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ hne
    exact ⟨⟨p, (mem_restartList hlive hre).1 hp⟩, ho, fun p hp ↦
      hall p ((mem_restartList hlive hre).2 hp)⟩

end RestartList

section Trie

variable [DecidableEq α] {L : List (List α)}

/-- The executable variant of a literal set. -/
def trieRestart (L : List (List α)) (W : List α) : List (List α × Option ℕ) :=
  (trie L).restartList (prefixes L) false W

/-- The executable variant of a literal set holds exactly the pairs of the variant's cloud. -/
theorem mem_trieRestart {W : List α} {p : List α × Option ℕ} :
    p ∈ trieRestart L W ↔ p ∈ (trie L).restartCloud W :=
  mem_restartList (fun _ ↦ trie_live) trie_reEntrant_iff

/-- The variant's cloud of a literal set as the set of the members of a list that holds the same
pairs as the computed one. -/
theorem trie_restartCloud_eq {W : List α} {l : List (List α × Option ℕ)}
    (h : (∀ p ∈ trieRestart L W, p ∈ l) ∧ ∀ p ∈ l, p ∈ trieRestart L W) :
    (trie L).restartCloud W = {p | p ∈ l} := by
  ext p
  rw [← mem_trieRestart]
  exact ⟨h.1 p, h.2 p⟩

/-- Whether the variant certifies a window at an origin is decidable for a literal set. -/
instance decidableTrieRestartCertifies (W : List α) (o : ℕ) :
    Decidable ((trie L).RestartCertifies W o) :=
  decidable_of_iff _ (restartCertifies_iff_restartList (fun _ ↦ trie_live) trie_reEntrant_iff).symm

end Trie

end Automaton

end SplitPoints

namespace SplitWindows

namespace Examples

open SplitPoints SplitPoints.Automaton Sym

/-! ### The variant over `{a, abc, bx, x}` at `abx` -/

/-- After `ab` the variant's cloud is the single pair carrying origin 0 toward `abc`. -/
theorem discarded_restart_ab :
    discarded.restartCloud [a, b] = {p | p ∈ [(([a, b] : List Sym), some 0)]} :=
  trie_restartCloud_eq (by decide)

/-- The state of that pair, the prefix `ab` of `abc`, cannot consume the byte `x`. -/
theorem discarded_restart_dead : ¬ discarded.LiveDefined [a, b] x := by
  rintro ⟨q', h, -⟩
  have hnone : discarded.step [a, b] x = none := by decide
  rw [hnone] at h
  cases h

/-- After `abx` the variant's cloud is the single restarted pair, a token `x` beginning at offset 2.
-/
theorem discarded_restart_abx :
    discarded.restartCloud [a, b, x] = {p | p ∈ [(([x] : List Sym), some 2)]} :=
  trie_restartCloud_eq (by decide)

/-- The variant certifies `(abx, 2)`. -/
theorem discarded_restartCertifies : discarded.RestartCertifies [a, b, x] 2 := by decide

/-- The variant is unsound: it certifies a pair that is not a certified split window, although the
window occurs in a completely tokenizable input. -/
theorem discarded_restart_unsound :
    discarded.RestartCertifies [a, b, x] 2 ∧
      ¬ discarded.CertifiedWindow [a, b, x] 2 ∧ discarded.Occurs [a, b, x] :=
  ⟨discarded_restartCertifies, discarded_not_certifiedWindow, [], [], discarded_scan.2.1⟩

/-- The model's cloud after `ab` holds a second pair, seeded behind the accepting `a`, which the
variant lacks: the token `bx` beginning at offset 1. -/
theorem discarded_cloud_ab :
    discarded.cloud [a, b] = {p | p ∈ [(([a, b] : List Sym), some 0), ([b], some 1)]} :=
  trie_cloud_eq (by decide)

/-! ### Where the variant and the model agree -/

/-- On the window `a` over the same token set the variant and the model have the same cloud, the
single pair of the token `a` at origin 0, and both certify the window there. -/
theorem discarded_restart_a :
    discarded.restartCloud [a] = discarded.cloud [a] ∧
      discarded.cloud [a] = {p | p ∈ [(([a] : List Sym), some 0)]} ∧
      discarded.RestartCertifies [a] 0 ∧ discarded.ModelCertifies [a] 0 := by
  have h1 : discarded.restartCloud [a] = {p | p ∈ [(([a] : List Sym), some 0)]} :=
    trie_restartCloud_eq (by decide)
  have h2 : discarded.cloud [a] =
    {p | p ∈ [(([a] : List Sym), some 0)]} := trie_cloud_eq (by decide)
  exact ⟨h1.trans h2.symm, h2, by decide, by decide⟩

/-- Over the prefix code `{ab, c}` the variant and the model agree on the window `abc`: both clouds
are the single pair of the token `c` at origin 2, and both certify the window there. -/
theorem prefixCode_restart_abc :
    (trie [[a, b], [c]]).restartCloud [a, b, c] = (trie [[a, b], [c]]).cloud [a, b, c] ∧
      (trie [[a, b], [c]]).cloud [a, b, c] = {p | p ∈ [(([c] : List Sym), some 2)]} ∧
      (trie [[a, b], [c]]).RestartCertifies [a, b, c] 2 ∧
        (trie [[a, b], [c]]).ModelCertifies [a, b, c] 2 := by
  have h1 : (trie [[a, b], [c]]).restartCloud [a, b, c] = {p | p ∈ [(([c] : List Sym), some 2)]} :=
    trie_restartCloud_eq (by decide)
  have h2 : (trie [[a, b], [c]]).cloud [a, b, c] =
    {p | p ∈ [(([c] : List Sym), some 2)]} := trie_cloud_eq (by decide)
  exact ⟨h1.trans h2.symm, h2, by decide, by decide⟩

end Examples

end SplitWindows
