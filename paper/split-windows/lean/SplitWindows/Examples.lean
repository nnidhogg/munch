module

public import Mathlib.Data.List.Infix
public import SplitWindows.Factorization

/-!
# The examples of Sections 2, 3, 5, 8 and 11

The examples of Sections 2, 3, 5, 8 and 11. The infrastructure comes first: decidable forms of
boundaries and covering tokens on a concrete input, an executable cloud for an automaton whose live
states are listed, joined to the model by one membership lemma, and the trie of a literal token set
with its live states. The examples are then closed statements, proved by evaluation in the kernel on
small objects and by ordinary reasoning from the theorems.
-/

@[expose] public section

namespace SplitPoints

namespace Automaton

universe u v w

variable {α : Type u} {σ : Type v} {τ : Type w} {A : Automaton α σ τ}

/-! ### Boundaries and covering tokens of a concrete input -/

/-- From the number of emitted tokens on, the cumulative sum of the first `k` emitted lengths is the
final committed offset. -/
theorem offs_of_length_le {x : List α} {k : ℕ} (h : (A.tok x).length ≤ k) :
    A.offs x k = A.con x := by
  rw [offs, List.take_of_length_le h, con]

/-- The boundaries of an input are the cumulative sums up to the number of its tokens. -/
theorem boundary_iff_range {x : List α} {i : ℕ} :
    A.Boundary x i ↔ ∃ k ∈ List.range ((A.tok x).length + 1), A.offs x k = i := by
  constructor
  · rintro ⟨k, hk⟩
    rcases Nat.lt_or_ge k ((A.tok x).length + 1) with h | h
    · exact ⟨k, List.mem_range.2 h, hk⟩
    · refine ⟨(A.tok x).length, List.mem_range.2 (Nat.lt_succ_self _), ?_⟩
      rw [offs_length, ← hk, offs_of_length_le (by omega)]
  · rintro ⟨k, -, hk⟩
    exact ⟨k, hk⟩

/-- The covering token is one of the emitted tokens. -/
theorem covers_iff_range {x : List α} {s p : ℕ} :
    A.Covers x s p ↔
      ∃ k ∈ List.range (A.tok x).length, A.offs x k = s ∧ s ≤ p ∧ p < A.offs x (k + 1) := by
  constructor
  · rintro ⟨k, hk, hsp, hp⟩
    refine ⟨k, List.mem_range.2 ?_, hk, hsp, hp⟩
    by_contra hge
    have h1 := offs_of_length_le (A := A) (x := x) (k := k) (by omega)
    have h2 := offs_of_length_le (A := A) (x := x) (k := k + 1) (by omega)
    omega
  · rintro ⟨k, -, h⟩
    exact ⟨k, h⟩

/-- Whether an offset is a token boundary of an input is decidable. -/
instance decidableBoundary (x : List α) (i : ℕ) : Decidable (A.Boundary x i) :=
  decidable_of_iff _ boundary_iff_range.symm

/-- Whether the token of the scan of `x` that contains offset `p` begins at `s` is decidable. -/
instance decidableCovers (x : List α) (s p : ℕ) : Decidable (A.Covers x s p) :=
  decidable_of_iff _ covers_iff_range.symm

/-- Whether an input is completely tokenizable is decidable. -/
instance decidableComplete (x : List α) : Decidable (A.Complete x) :=
  inferInstanceAs (Decidable (A.con x = x.length))

/-! ### Refuting a certified split window and a model certificate -/

/-- Two occurrences whose covering tokens begin at different offsets of the window refute every
origin. -/
theorem not_certifiedWindow_of_covers {S u₁ v₁ u₂ v₂ : List α} {s₁ s₂ : ℕ}
    (h : A.Complete (u₁ ++ S ++ v₁) ∧ A.Covers (u₁ ++ S ++ v₁) s₁ (u₁.length + S.length - 1) ∧
      A.Complete (u₂ ++ S ++ v₂) ∧ A.Covers (u₂ ++ S ++ v₂) s₂ (u₂.length + S.length - 1) ∧
      s₁ + u₂.length ≠ s₂ + u₁.length) (o : ℕ) : ¬ A.CertifiedWindow S o := by
  obtain ⟨h₁, c₁, h₂, c₂, hne⟩ := h
  rintro ⟨-, hc⟩
  have e₁ := (hc u₁ v₁ h₁).unique c₁
  have e₂ := (hc u₂ v₂ h₂).unique c₂
  omega

/-- Two pairs of a cloud that disagree on the origin make the model refuse the window. -/
theorem not_modelCertifies_of_mem {W : List α} {p p' : σ × Option ℕ} (h : p ∈ A.cloud W)
    (h' : p' ∈ A.cloud W) (hne : p.2 ≠ p'.2) :
    ¬ ∃ o, A.ModelCertifies W o := by
  rintro ⟨o, -, -, hall⟩
  exact hne ((hall p h).trans (hall p' h').symm)

/-- Whether the model certifies a window at some origin: only the origins of the window need to be
tried. -/
theorem exists_modelCertifies_iff {W : List α} :
    (∃ o, A.ModelCertifies W o) ↔ ∃ o ∈ List.range W.length, A.ModelCertifies W o :=
  ⟨fun ⟨o, h⟩ ↦ ⟨o, List.mem_range.2 h.2.1, h⟩, fun ⟨o, _, h⟩ ↦ ⟨o, h⟩⟩

/-! ### The executable cloud -/

section CloudList

variable [DecidableEq σ]

/-- One step of the cloud on lists. `live` lists the live states and `re` says whether `q₀` is
re-entrant. -/
def cloudStepList (A : Automaton α σ τ) (live : List σ) (re : Bool) (C : List (σ × Option ℕ))
    (b : α) (j : ℕ) :
    List (σ × Option ℕ) :=
  C.filterMap (fun p ↦
      match A.step p.1 b with
      | none => none
      | some q' => if q' ∈ live then
        some (q', if p.1 = A.init ∧ re = false then some j else p.2) else none) ++
    if C.any (fun p ↦ (A.accept p.1).isSome) = true then
      match A.step A.init b with
      | none => []
      | some q' => if q' ∈ live then [(q', some j)] else []
    else []

/-- The cloud on lists after reading a word from offset `j` on. -/
def cloudAuxList (A : Automaton α σ τ) (live : List σ) (re : Bool) :
    List (σ × Option ℕ) → ℕ → List α → List (σ × Option ℕ)
  | C, _, [] => C
  | C, j, b :: W => cloudAuxList A live re (cloudStepList A live re C b j) (j + 1) W

/-- The cloud of a window, computed: a list that holds exactly the pairs of `A.cloud W`. -/
def cloudList (A : Automaton α σ τ) (live : List σ) (re : Bool) (W : List α) :
    List (σ × Option ℕ) :=
  cloudAuxList A live re (live.map fun q ↦ (q, none)) 0 W

variable {live : List σ} {re : Bool}

/-- When `live` lists the live states and `re` says whether `q₀` is re-entrant, one step on lists
from a list holding the pairs of `C` holds exactly the pairs of `cloudStep C b j`. -/
theorem mem_cloudStepList (hlive : ∀ q, A.Live q ↔ q ∈ live) (hre : A.ReEntrant ↔ re = true)
    {Cl : List (σ × Option ℕ)} {C : Set (σ × Option ℕ)} (hC : ∀ p, p ∈ Cl ↔ p ∈ C) {b : α} {j : ℕ}
    {p : σ × Option ℕ} : p ∈ A.cloudStepList live re Cl b j ↔ p ∈ A.cloudStep C b j := by
  have hren : ∀ q, A.Renames q ↔ (q = A.init ∧ re = false) := fun q ↦ by
    rw [Renames, hre, Bool.not_eq_true]
  have hgate : A.Gate C ↔ Cl.any (fun p ↦ (A.accept p.1).isSome) = true := by
    rw [List.any_eq_true]
    constructor
    · rintro ⟨p, hp, t, ht⟩
      exact ⟨p, (hC p).2 hp, by rw [ht]; rfl⟩
    · rintro ⟨p, hp, ht⟩
      exact ⟨p, (hC p).1 hp, Option.isSome_iff_exists.1 ht⟩
  rw [mem_cloudStep, cloudStepList, List.mem_append]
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
      by_cases hg : Cl.any (fun p ↦ (A.accept p.1).isSome) = true
      · rw [ite_eq_left hg] at h
        cases hstep : A.step A.init b with
        | none =>
          rw [hstep] at h
          cases h
        | some q' =>
          rw [hstep] at h
          dsimp only at h
          by_cases hl : q' ∈ live
          · rw [ite_eq_left hl, List.mem_singleton] at h
            subst h
            exact ⟨hgate.2 hg, rfl, (hlive _).2 hl, rfl⟩
          · rw [ite_eq_right hl] at h
            cases h
      · rw [ite_eq_right hg] at h
        cases h
    · rintro ⟨hg, hstep, hl, h⟩
      rw [ite_eq_left (hgate.1 hg), hstep]
      dsimp only
      rw [ite_eq_left ((hlive _).1 hl), List.mem_singleton, ← h]

/-- When `live` lists the live states and `re` says whether `q₀` is re-entrant, the cloud on lists
after `W` from a list holding the pairs of `C` holds exactly the pairs of `cloudAux C j W`. -/
theorem mem_cloudAuxList (hlive : ∀ q, A.Live q ↔ q ∈ live) (hre : A.ReEntrant ↔ re = true)
    (W : List α) :
    ∀ (Cl : List (σ × Option ℕ)) (C : Set (σ × Option ℕ)) (j : ℕ), (∀ p, p ∈ Cl ↔ p ∈ C) →
      ∀ p, p ∈ A.cloudAuxList live re Cl j W ↔ p ∈ A.cloudAux C j W := by
  induction W with
  | nil => exact fun Cl C j h ↦ h
  | cons b W ih => exact fun Cl C j h ↦ ih _ _ _ fun p ↦ mem_cloudStepList hlive hre h

/-- The executable cloud is the cloud of the model. -/
theorem mem_cloudList (hlive : ∀ q, A.Live q ↔ q ∈ live) (hre : A.ReEntrant ↔ re = true)
    {W : List α} {p : σ × Option ℕ} :
    p ∈ A.cloudList live re W ↔ p ∈ A.cloud W := by
  refine mem_cloudAuxList hlive hre W _ _ 0 (fun p ↦ ?_) p
  rw [mem_cloud₀, List.mem_map]
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨(hlive q).2 hq, rfl⟩
  · rintro ⟨hq, hω⟩
    exact ⟨p.1, (hlive _).1 hq, by rw [← hω]⟩

/-- The cloud of the model as the set of the members of a list that holds the same pairs as the
computed one. -/
theorem cloud_eq_of_cloudList (hlive : ∀ q, A.Live q ↔ q ∈ live) (hre : A.ReEntrant ↔ re = true)
    {W : List α} {l : List (σ × Option ℕ)}
    (h : (∀ p ∈ A.cloudList live re W, p ∈ l) ∧ ∀ p ∈ l, p ∈ A.cloudList live re W) :
    A.cloud W = {p | p ∈ l} := by
  ext p
  rw [← mem_cloudList hlive hre]
  exact ⟨h.1 p, h.2 p⟩

/-- The certificate of the model, read on the executable cloud. -/
theorem modelCertifies_iff_cloudList (hlive : ∀ q, A.Live q ↔ q ∈ live)
    (hre : A.ReEntrant ↔ re = true) {W : List α} {o : ℕ} :
    A.ModelCertifies W o ↔
      A.cloudList live re W ≠ [] ∧ o < W.length ∧ ∀ p ∈ A.cloudList live re W, p.2 = some o := by
  constructor
  · rintro ⟨⟨p, hp⟩, ho, hall⟩
    exact ⟨List.ne_nil_of_mem ((mem_cloudList hlive hre).2 hp), ho,
      fun p hp ↦ hall p ((mem_cloudList hlive hre).1 hp)⟩
  · rintro ⟨hne, ho, hall⟩
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ hne
    exact ⟨⟨p, (mem_cloudList hlive hre).1 hp⟩, ho, fun p hp ↦
      hall p ((mem_cloudList hlive hre).2 hp)⟩

end CloudList

/-! ### Literal token sets -/

/-- The prefixes of the words of a literal token set: the states of its trie. -/
def prefixes (L : List (List α)) : List (List α) := L.flatMap List.inits

section Prefixes

variable {L : List (List α)}

/-- `q` is in `prefixes L` exactly when it is a prefix of some word of `L`. -/
theorem mem_prefixes {q : List α} : q ∈ prefixes L ↔ ∃ w ∈ L, q <+: w := by
  simp only [prefixes, List.mem_flatMap, List.mem_inits]

/-- The prefixes of the words of `L` are closed under prefixes: when `q ++ r` is one, so is `q`. -/
theorem prefixes_of_append {q r : List α} (h : q ++ r ∈ prefixes L) : q ∈ prefixes L := by
  obtain ⟨w, hw, hpre⟩ := mem_prefixes.1 h
  exact mem_prefixes.2 ⟨w, hw, (List.prefix_append q r).trans hpre⟩

/-- Every word of `L` is in `prefixes L`. -/
theorem prefixes_of_mem {w : List α} (h : w ∈ L) : w ∈ prefixes L :=
  mem_prefixes.2 ⟨w, h, List.prefix_refl w⟩

/-- When `a ++ r = b ++ v`, the words `a` and `b` agree as far as both reach: `a` cut to `|b|` is
`b` cut to `|a|`. -/
theorem take_eq_take_of_append_eq {a b r v : List α} (h : a ++ r = b ++ v) :
    a.take b.length = b.take a.length := by
  rcases List.append_eq_append_iff.1 h with ⟨c, rfl, -⟩ | ⟨c, rfl, -⟩
  · rw [List.take_left, List.take_of_length_le (by simp)]
  · rw [List.take_left, List.take_of_length_le (by simp)]

end Prefixes

section Trie

variable [DecidableEq α]

/-- The automaton of a literal token set `L`. A state is the prefix read so far, the transition on
`a` extends it while the result is still a prefix of a word, and a word of `L` is accepted as
itself. -/
def trie (L : List (List α)) : Automaton α (List α) (List α) where
  init := []
  step q a := if q ++ [a] ∈ prefixes L then some (q ++ [a]) else none
  accept q := if q ∈ L then some q else none

variable {L : List (List α)}

/-- The trie steps from `q` on `a` to `q'` exactly when `q'` is `q ++ [a]` and `q ++ [a]` is a
prefix of a word of `L`. -/
theorem trie_step {q q' : List α} {a : α} :
    (trie L).step q a = some q' ↔ q' = q ++ [a] ∧ q ++ [a] ∈ prefixes L := by
  change (if q ++ [a] ∈ prefixes L then some (q ++ [a]) else none) = some q' ↔ _
  by_cases h : q ++ [a] ∈ prefixes L
  · rw [ite_eq_left h]
    exact ⟨fun e ↦ ⟨(Option.some.inj e).symm, h⟩, fun e ↦ e.1 ▸ rfl⟩
  · rw [ite_eq_right h]
    exact ⟨nofun, fun e ↦ absurd e.2 h⟩

/-- A state of the trie accepts `t` exactly when it is a word of `L` and `t` is that word. -/
theorem trie_accept {q t : List α} : (trie L).accept q = some t ↔ q ∈ L ∧ t = q := by
  change (if q ∈ L then some q else none) = some t ↔ _
  by_cases h : q ∈ L
  · rw [ite_eq_left h]
    exact ⟨fun e ↦ ⟨h, (Option.some.inj e).symm⟩, fun e ↦ e.2 ▸ rfl⟩
  · rw [ite_eq_right h]
    exact ⟨nofun, fun e ↦ absurd e.1 h⟩

/-- A state of the trie is accepting exactly when it is a word of `L`. -/
theorem trie_accepting {q : List α} : (trie L).Accepting q ↔ q ∈ L :=
  ⟨fun ⟨_, ht⟩ ↦ (trie_accept.1 ht).1, fun h ↦ ⟨q, trie_accept.2 ⟨h, rfl⟩⟩⟩

/-- A run of the trie appends what it reads, and exists while the result is a prefix of a word. -/
theorem trie_run {q q' u : List α} :
    (trie L).run q u = some q' ↔ q' = q ++ u ∧ (u = [] ∨ q ++ u ∈ prefixes L) := by
  induction u generalizing q with
  | nil =>
    rw [run_nil, List.append_nil]
    exact ⟨fun e ↦ ⟨(Option.some.inj e).symm, Or.inl rfl⟩, fun e ↦ e.1 ▸ rfl⟩
  | cons a u ih =>
    rw [run_cons_eq_some]
    constructor
    · rintro ⟨r, hr, hru⟩
      obtain ⟨rfl, hp⟩ := trie_step.1 hr
      obtain ⟨rfl, hu⟩ := ih.1 hru
      refine ⟨by rw [List.append_assoc, List.singleton_append], Or.inr ?_⟩
      rcases hu with rfl | hu
      · exact hp
      · rwa [List.append_assoc, List.singleton_append] at hu
    · rintro ⟨rfl, hu⟩
      have hu' : q ++ [a] ++ u ∈ prefixes L := by
        rw [List.append_assoc, List.singleton_append]
        exact hu.resolve_left (List.cons_ne_nil a u)
      exact ⟨q ++ [a], trie_step.2 ⟨rfl, prefixes_of_append hu'⟩,
        ih.2 ⟨by rw [List.append_assoc, List.singleton_append], Or.inr hu'⟩⟩

/-- Every prefix of a word is live, and nothing else is. -/
theorem trie_live {q : List α} : (trie L).Live q ↔ q ∈ prefixes L := by
  constructor
  · rintro ⟨-, v, q', hv, hacc⟩
    obtain ⟨rfl, -⟩ := trie_run.1 hv
    exact prefixes_of_append (prefixes_of_mem (trie_accepting.1 hacc))
  · intro h
    obtain ⟨w, hw, v, rfl⟩ := mem_prefixes.1 h
    exact ⟨⟨q, trie_run.2 ⟨rfl, Or.inr h⟩⟩, v, q ++ v,
      trie_run.2 ⟨rfl, Or.inr (prefixes_of_mem hw)⟩,
      trie_accepting.2 hw⟩

/-- Nothing enters the root of a trie. -/
theorem trie_not_reEntrant : ¬ (trie L).ReEntrant := by
  rintro ⟨u, hu, hrun⟩
  exact hu (trie_run.1 hrun.run).1.symm

/-- The trie is re-entrant exactly when `false = true`, which is never. -/
theorem trie_reEntrant_iff : (trie L).ReEntrant ↔ false = true :=
  ⟨fun h ↦ absurd h trie_not_reEntrant, nofun⟩

/-- A word of the token language of a literal set is one of its nonempty words. -/
theorem trie_word {f : List α} : (trie L).Word f ↔ f ≠ [] ∧ f ∈ L := by
  constructor
  · rintro ⟨hf, q, hq, hacc⟩
    obtain ⟨rfl, -⟩ := trie_run.1 hq
    exact ⟨hf, trie_accepting.1 hacc⟩
  · rintro ⟨hf, hmem⟩
    exact ⟨hf, f, trie_run.2 ⟨rfl, Or.inr (prefixes_of_mem hmem)⟩, trie_accepting.2 hmem⟩

/-- A match of a literal set is a word of the set at the head of the input, emitted as itself. -/
theorem trie_match {x t : List α} {n : ℕ} :
    (trie L).Match x n t ↔ 0 < n ∧ n ≤ x.length ∧ x.take n ∈ L ∧ t = x.take n := by
  constructor
  · rintro ⟨hpos, hle, qa, hrun, hacc⟩
    obtain ⟨rfl, -⟩ := trie_run.1 hrun
    exact ⟨hpos, hle, trie_accept.1 hacc⟩
  · rintro ⟨hpos, hle, hmem, rfl⟩
    exact ⟨hpos, hle, x.take n,
      trie_run.2 ⟨rfl, Or.inr (prefixes_of_mem hmem)⟩, trie_accept.2 ⟨hmem, rfl⟩⟩

/-- A token of a literal set is one of its words: the covering token begins with a word that reaches
past the covered offset. -/
theorem trie_covers_word {x : List α} {s p : ℕ} (h : (trie L).Covers x s p) :
    ∃ w ∈ L, ∃ r, x.drop s = w ++ r ∧ p < s + w.length := by
  obtain ⟨k, rfl, hsp, hp⟩ := h
  obtain ⟨n, t, hl, hn⟩ := exists_longestMatch_of_offs_lt (Nat.lt_of_le_of_lt hsp hp)
  obtain ⟨-, hle, hmem, -⟩ := trie_match.1 hl.1
  refine ⟨_, hmem, (x.drop ((trie L).offs x k)).drop n, (List.take_append_drop _ _).symm, ?_⟩
  rw [List.length_take, Nat.min_eq_left hle]
  omega

/-- A word of a literal set found at a boundary lies inside the token emitted there. -/
theorem trie_covers_of_boundary {x w r : List α} {s : ℕ} (p : ℕ) (hs : (trie L).Boundary x s)
    (hw : w ∈ L) (hx : x.drop s = w ++ r) (hsp : s ≤ p) (hp : p < s + w.length) :
    (trie L).Covers x s p := by
  refine Covers.of_match (n := w.length) (t := w) hs (trie_match.2 ⟨by omega, ?_, ?_, ?_⟩) hsp hp
  · rw [hx, List.length_append]
    exact Nat.le_add_right _ _
  · rw [hx, List.take_left]
    exact hw
  · rw [hx, List.take_left]

/-- Where a literal set forces a boundary. If no word of the set, read from one of its inner
offsets, agrees with `W` as far as both reach, then a token begins wherever `W` stands in a
completely tokenizable input. -/
theorem trie_boundary_of_drop {x W v : List α} {p : ℕ} (hx : (trie L).Complete x)
    (hp : x.drop p = W ++ v) (hW : W ≠ [])
    (h : ∀ w ∈ L, ∀ d ∈ List.range w.length,
      (w.drop d).take W.length = W.take (w.drop d).length → d = 0) :
    (trie L).Boundary x p := by
  have hlt : p < (trie L).con x := by
    rw [hx]
    by_contra hge
    rw [List.drop_eq_nil_of_le (by omega)] at hp
    exact hW (List.append_eq_nil_iff.1 hp.symm).1
  obtain ⟨s, hs⟩ := exists_covers hlt
  obtain ⟨w, hw, r, hdrop, hlen⟩ := trie_covers_word hs
  have hsp := hs.le
  have hd : (w ++ r).drop (p - s) = W ++ v := by
    rw [← hdrop, List.drop_drop, ← hp]
    congr 1
    omega
  rw [List.drop_append_of_le_length (by omega)] at hd
  have h0 := h w hw (p - s) (List.mem_range.2 (by omega)) (take_eq_take_of_append_eq hd)
  have hsp' : s = p := by omega
  exact hsp' ▸ hs.boundary

/-- The executable cloud of a literal set. -/
def trieCloud (L : List (List α)) (W : List α) : List (List α × Option ℕ) :=
  (trie L).cloudList (prefixes L) false W

/-- The executable cloud of a literal set holds exactly the pairs of the cloud of its trie. -/
theorem mem_trieCloud {W : List α} {p : List α × Option ℕ} :
    p ∈ trieCloud L W ↔ p ∈ (trie L).cloud W :=
  mem_cloudList (fun _ ↦ trie_live) trie_reEntrant_iff

/-- The cloud of a literal set as the set of the members of a list that holds the same pairs as the
computed one. -/
theorem trie_cloud_eq {W : List α} {l : List (List α × Option ℕ)}
    (h : (∀ p ∈ trieCloud L W, p ∈ l) ∧ ∀ p ∈ l, p ∈ trieCloud L W) :
    (trie L).cloud W = {p | p ∈ l} :=
  cloud_eq_of_cloudList (fun _ ↦ trie_live) trie_reEntrant_iff h

/-- Membership of a pair in the cloud of the trie after a window is decidable. -/
instance decidableMemTrieCloud (W : List α) (p : List α × Option ℕ) :
    Decidable (p ∈ (trie L).cloud W) :=
  decidable_of_iff _ mem_trieCloud

/-- Whether the model certifies a window at an origin for the trie is decidable. -/
instance decidableTrieModelCertifies (W : List α) (o : ℕ) :
    Decidable ((trie L).ModelCertifies W o) :=
  decidable_of_iff _ (modelCertifies_iff_cloudList (fun _ ↦ trie_live) trie_reEntrant_iff).symm

/-- Membership in the token language of the trie is decidable. -/
instance decidableTrieWord (f : List α) : Decidable ((trie L).Word f) :=
  decidable_of_iff _ trie_word.symm

end Trie

end Automaton

end SplitPoints

namespace SplitWindows

namespace Examples

open SplitPoints SplitPoints.Automaton

/-- The symbols the examples use, the letters and the two digits. Each example reads its inputs over
all of them, which only strengthens a statement about every input: a symbol outside a token set is
in no word of it. -/
inductive Sym
  | a | b | c | x | n0 | n1
  deriving DecidableEq

open Sym

/-! ### Section 2: a vacuous certificate over `{0, 00, 01}` -/

/-- The token set `{0, 00, 01}`. -/
abbrev vacuous : Automaton Sym (List Sym) (List Sym) := trie [[n0], [n0, n0], [n0, n1]]

/-- The model certifies the window `1001` at origin 2. -/
theorem vacuous_certifies : vacuous.ModelCertifies [n1, n0, n0, n1] 2 := by decide

/-- No completely tokenizable input contains `1001`. The model certifies `10` at origin 1, so a
token begins after the window's first byte; maximal munch takes `00` there, so no token begins at
the window's last byte; and the certificate of `1001` at origin 2 puts a token there. -/
theorem vacuous_not_occurs : ¬ vacuous.Occurs [n1, n0, n0, n1] := by
  rintro ⟨u, v, hx⟩
  have h1 : vacuous.CertifiedWindow [n1, n0] 1 := ModelCertifies.certifiedWindow (by decide)
  have e : u ++ [n1, n0, n0, n1] ++ v = u ++ [n1, n0] ++ ([n0, n1] ++ v) := by simp
  have hb : vacuous.Boundary (u ++ [n1, n0, n0, n1] ++ v) (u.length + 1) := by
    have hc := h1.2 u ([n0, n1] ++ v) (e ▸ hx)
    rw [← e] at hc
    exact hc.boundary
  have hc : vacuous.Covers (u ++ [n1, n0, n0, n1] ++ v) (u.length + 1) (u.length + 2) :=
    trie_covers_of_boundary (w := [n0, n0]) (r := [n1] ++ v) _ hb (by decide)
      (drop_occurrence u _ v (c := 1) (by decide)) (by omega) (by simp)
  exact hc.not_boundary (Nat.lt_succ_self _) (Nat.le_refl _)
    (vacuous_certifies.certifiedWindow.2 u v hx).boundary

/-- `01001` is `01`, `0`, `01`, three words of the token language, and the scan does not take that
factorization: the input is not completely tokenizable. -/
theorem vacuous_factorization :
    (∀ f ∈ [[n0, n1], [n0], [n0, n1]], vacuous.Word f) ∧
      [[n0, n1], [n0], [n0, n1]].flatten = [n0, n1, n0, n0, n1] ∧
      [n0, n1, n0, n0, n1] = [n0] ++ [n1, n0, n0, n1] ++ [] ∧
        ¬ vacuous.Complete [n0, n1, n0, n0, n1] := by
  decide

/-! ### Sections 2 and 8: `{a, ab, b}` at `ab`, example one -/

/-- The token set `{a, ab, b}`. -/
abbrev strictOne : Automaton Sym (List Sym) (List Sym) := trie [[a], [a, b], [b]]

/-- `(ab, 0)` is a certified split window. The model certifies the window `a` at origin 0, so a
token begins at every occurrence of `a`, and `ab` is a match there, so the token covers the `b`. -/
theorem strictOne_certifiedWindow : strictOne.CertifiedWindow [a, b] 0 := by
  have h1 : strictOne.CertifiedWindow [a] 0 := ModelCertifies.certifiedWindow (by decide)
  refine ⟨by decide, fun u v hx ↦ ?_⟩
  have e : u ++ [a, b] ++ v = u ++ [a] ++ ([b] ++ v) := by simp
  have hb : strictOne.Boundary (u ++ [a, b] ++ v) u.length := by
    have hc := h1.2 u ([b] ++ v) (e ▸ hx)
    rw [← e] at hc
    exact hc.boundary
  exact trie_covers_of_boundary (w := [a, b]) (r := v) _ hb (by decide)
    (drop_occurrence u _ v (c := 0) (by decide))
    (by simp) (by simp)

/-- The window `ab` is witnessed: the input `ab` is completely tokenizable. -/
theorem strictOne_witnessed : strictOne.Witnessed [a, b] 0 :=
  ⟨strictOne_certifiedWindow, [], [], by decide⟩

/-- The cloud of `ab`: the pair of the token `ab` at origin 0, and the competing pair of the token
`b` at origin 1, the segmentation `a`, `b` that the scan never chooses. -/
theorem strictOne_cloud : strictOne.cloud [a, b] = {p | p ∈ [([a, b], some 0), ([b], some 1)]} :=
  trie_cloud_eq (by decide)

/-- The model refuses the window `ab` at every origin. -/
theorem strictOne_refused : ¬ ∃ o, strictOne.ModelCertifies [a, b] o :=
  not_modelCertifies_of_mem (p := ([a, b], some 0)) (p' := ([b], some 1))
    (by decide) (by decide) (by decide)

/-! ### Section 2: `{a, abx, b, x}` at `ab`, a fixed boundary without a fixed covering origin -/

/-- The token set `{a, abx, b, x}`. -/
abbrev anchored : Automaton Sym (List Sym) (List Sym) := trie [[a], [a, b, x], [b], [x]]

/-- In every completely tokenizable input that contains `ab`, a token begins at the `a`: offset 0 of
the window is a fixed safe boundary. -/
theorem anchored_boundary {u v : List Sym} (hx : anchored.Complete (u ++ [a, b] ++ v)) :
    anchored.Boundary (u ++ [a, b] ++ v) u.length := by
  have h1 : anchored.CertifiedWindow [a] 0 := ModelCertifies.certifiedWindow (by decide)
  have e : u ++ [a, b] ++ v = u ++ [a] ++ ([b] ++ v) := by simp
  have hc := h1.2 u ([b] ++ v) (e ▸ hx)
  rw [← e] at hc
  exact hc.boundary

/-- The inputs `ab` and `abx` are completely tokenizable; the final `b` of the window is its own
token in the first, beginning at offset 1, and belongs to `abx` in the second, beginning at offset
0. -/
theorem anchored_covers :
    anchored.Complete [a, b] ∧ anchored.Covers [a, b] 1 1 ∧
      anchored.Complete [a, b, x] ∧ anchored.Covers [a, b, x] 0 1 := by
  decide

/-- No origin makes `ab` a certified split window. -/
theorem anchored_not_certifiedWindow : ¬ ∃ o, anchored.CertifiedWindow [a, b] o := by
  rintro ⟨o, h⟩
  exact not_certifiedWindow_of_covers (u₁ := []) (v₁ := []) (s₁ := 1) (u₂ := [])
    (v₂ := [x]) (s₂ := 0) (by decide)
    o h

/-! ### Section 3: the discarded predecessor over `{a, abc, bx, x}` -/

/-- The token set `{a, abc, bx, x}`. -/
abbrev discarded : Automaton Sym (List Sym) (List Sym) := trie [[a], [a, b, c], [b, x], [x]]

/-- The model certifies `abx` at origin 1, where the scanner does cut. -/
theorem discarded_certifies : discarded.ModelCertifies [a, b, x] 1 := by decide

/-- The input `abx` is completely tokenizable as `a` followed by `bx`, and the token that covers its
final byte begins at offset 1. -/
theorem discarded_scan :
    discarded.tok [a, b, x] = [([a], 1), ([b, x], 2)] ∧ discarded.Complete [a, b, x] ∧
      discarded.Covers [a, b, x] 1 2 := by
  decide

/-- `(abx, 2)`, the certificate the restarting variant issues, is not a certified split window. -/
theorem discarded_not_certifiedWindow : ¬ discarded.CertifiedWindow [a, b, x] 2 := by
  rintro ⟨-, h⟩
  exact absurd ((h [] [] discarded_scan.2.1).unique discarded_scan.2.2) (by decide)

/-! ### Section 8: `{ab, abc, c}` at `abc`, example two -/

/-- The token set `{ab, abc, c}`. -/
abbrev strictTwo : Automaton Sym (List Sym) (List Sym) := trie [[a, b], [a, b, c], [c]]

/-- `(abc, 0)` is a certified split window. The model certifies the window `a` at origin 0, so a
token begins at every occurrence of `a`, and `abc` is a match there. -/
theorem strictTwo_certifiedWindow : strictTwo.CertifiedWindow [a, b, c] 0 := by
  have h1 : strictTwo.CertifiedWindow [a] 0 := ModelCertifies.certifiedWindow (by decide)
  refine ⟨by decide, fun u v hx ↦ ?_⟩
  have e : u ++ [a, b, c] ++ v = u ++ [a] ++ ([b, c] ++ v) := by simp
  have hb : strictTwo.Boundary (u ++ [a, b, c] ++ v) u.length := by
    have hc := h1.2 u ([b, c] ++ v) (e ▸ hx)
    rw [← e] at hc
    exact hc.boundary
  exact trie_covers_of_boundary (w := [a, b, c]) (r := v) _ hb (by decide)
    (drop_occurrence u _ v (c := 0) (by decide)) (by simp) (by simp)

/-- The window `abc` is witnessed: the input `abc` is completely tokenizable. -/
theorem strictTwo_witnessed : strictTwo.Witnessed [a, b, c] 0 :=
  ⟨strictTwo_certifiedWindow, [], [], by decide⟩

/-- The cloud of `abc`: the pair of the token `abc` at origin 0, and the competing pair of the token
`c` at origin 2, seeded by the accepting proper prefix `ab`. -/
theorem strictTwo_cloud :
    strictTwo.cloud [a, b, c] = {p | p ∈ [([a, b, c], some 0), ([c], some 2)]} :=
  trie_cloud_eq (by decide)

/-- The model refuses the window `abc` at every origin. -/
theorem strictTwo_refused : ¬ ∃ o, strictTwo.ModelCertifies [a, b, c] o :=
  not_modelCertifies_of_mem (p := ([a, b, c], some 0)) (p' := ([c], some 2))
    (by decide) (by decide) (by decide)

/-! ### Section 11: the profile example over `{0, 1, x, 001x, 011x}` -/

/-- The token set `{0, 1, x, 001x, 011x}`. -/
abbrev profile : Automaton Sym (List Sym) (List Sym) :=
  trie [[n0], [n1], [x], [n0, n0, n1, x], [n0, n1, n1, x]]

/-- Gaps 0 and 1 of the window `0011` are forced: in every completely tokenizable input a token
begins at each of the window's first two bytes. A `0` lies inside a token only as the second byte of
`001x`, and neither of these two bytes is followed by `1x`. -/
theorem profile_forced {u v : List Sym} (hx : profile.Complete (u ++ [n0, n0, n1, n1] ++ v)) :
    profile.Boundary (u ++ [n0, n0, n1, n1] ++ v) u.length ∧
      profile.Boundary (u ++ [n0, n0, n1, n1] ++ v) (u.length + 1) :=
  ⟨trie_boundary_of_drop (W := [n0, n0, n1, n1]) (v := v) hx
      (drop_occurrence u _ v (c := 0) (by decide)) (by decide)
      (by decide),
    trie_boundary_of_drop (W := [n0, n1, n1]) (v := v) hx
      (drop_occurrence u _ v (c := 1) (by decide)) (by decide)
      (by decide)⟩

/-- The scans of the two inputs that open the other gaps: `0011x` is `0` followed by `011x`, and
`0011` is four tokens of one byte. -/
theorem profile_scans :
    profile.tok [n0, n0, n1, n1, x] = [([n0], 1), ([n0, n1, n1, x], 4)] ∧
      profile.tok [n0, n0, n1, n1] = [([n0], 1), ([n0], 1), ([n1], 1), ([n1], 1)] := by
  decide

/-- Gaps 2, 3 and 4 are open: both inputs are completely tokenizable, each of the three gaps is a
boundary in `0011` and none is in `0011x`. -/
theorem profile_open :
    profile.Complete [n0, n0, n1, n1] ∧ profile.Complete [n0, n0, n1, n1, x] ∧
      ∀ g ∈ [2, 3, 4],
        profile.Boundary [n0, n0, n1, n1] g ∧ ¬ profile.Boundary [n0, n0, n1, n1, x] g := by
  decide

/-- The covering token of the window's last byte begins at offset 3 in `0011` and at offset 1 in
`0011x`. -/
theorem profile_covers :
    profile.Covers [n0, n0, n1, n1] 3 3 ∧ profile.Covers [n0, n0, n1, n1, x] 1 3 := by
  decide

/-- No substring of the window is a certified split window at any origin: the last byte of each
begins a token in `0011` and lies inside an earlier token in `0011x`, or in `001x` when it is a `0`.
-/
theorem profile_no_substring {S : List Sym} (hS : S <:+: [n0, n0, n1, n1]) (o : ℕ) :
    ¬ profile.CertifiedWindow S o := by
  have hmem : S ∈ ([n0, n0, n1, n1] : List Sym).tails.flatMap List.inits := by
    obtain ⟨t, hpre, hsuf⟩ := List.infix_iff_prefix_suffix.1 hS
    exact List.mem_flatMap.2 ⟨t, (List.mem_tails _ _).2 hsuf, (List.mem_inits _ _).2 hpre⟩
  have hall : ∀ T ∈ ([n0, n0, n1, n1] : List Sym).tails.flatMap List.inits,
      T ∈ [[], [n0], [n0, n0], [n0, n0, n1], [n0, n0, n1, n1], [n0, n1],
        [n0, n1, n1], [n1], [n1, n1]] := by
    decide
  have hS' := hall S hmem
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hS'
  rcases hS' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fun h ↦ absurd h.1 (Nat.not_lt_zero o)
  · exact not_certifiedWindow_of_covers (u₁ := []) (v₁ := [n0, n1, n1])
      (s₁ := 0) (u₂ := [n0]) (v₂ := [n1, x])
      (s₂ := 0) (by decide) o
  · exact not_certifiedWindow_of_covers (u₁ := []) (v₁ := [n1, n1])
      (s₁ := 1) (u₂ := []) (v₂ := [n1, x])
      (s₂ := 0) (by decide) o
  · exact not_certifiedWindow_of_covers (u₁ := []) (v₁ := [n1]) (s₁ := 2) (u₂ := []) (v₂ := [n1, x])
      (s₂ := 1) (by decide) o
  · exact not_certifiedWindow_of_covers (u₁ := []) (v₁ := []) (s₁ := 3) (u₂ := []) (v₂ := [x])
      (s₂ := 1) (by decide) o
  · exact not_certifiedWindow_of_covers (u₁ := [n0]) (v₁ := [n1])
      (s₁ := 2) (u₂ := [n0]) (v₂ := [n1, x])
      (s₂ := 1) (by decide) o
  · exact not_certifiedWindow_of_covers (u₁ := [n0]) (v₁ := []) (s₁ := 3) (u₂ := [n0]) (v₂ := [x])
      (s₂ := 1) (by decide) o
  · exact not_certifiedWindow_of_covers (u₁ := [n0, n0]) (v₁ := [n1]) (s₁ := 2)
      (u₂ := [n0, n0]) (v₂ := [n1, x])
      (s₂ := 1) (by decide) o
  · exact not_certifiedWindow_of_covers (u₁ := [n0, n0]) (v₁ := [])
      (s₁ := 3) (u₂ := [n0, n0]) (v₂ := [x])
      (s₂ := 1) (by decide) o

/-!
### Section 5: origins accumulate over `a⁺`, and co-located origins die together over `{a⁺, b}`
-/

/-- The states of the automaton of `a⁺` beside `b`. -/
inductive Q
  | q0 | q1 | q2
  deriving DecidableEq

/-- The automaton of `a⁺`: `q₀` moves to the accepting `q₁` on `a`, and `q₁` loops on `a`. -/
def plus : Automaton Sym Q ℕ where
  init := .q0
  step
    | .q0, a => some .q1
    | .q1, a => some .q1
    | _, _ => none
  accept
    | .q1 => some 1
    | _ => none

/-- The accepting state `q₁` of the automaton of `a⁺` is live. -/
theorem plus_live_q1 : plus.Live .q1 := live_of_runs [a] [] (by decide) (by decide)

/-- The automaton of `a⁺` has a live run from `q₁` over `aⁿ` back to `q₁`, for every `n`. -/
theorem plus_liveRun_q1 (n : ℕ) : plus.LiveRun .q1 (List.replicate n a) .q1 := by
  induction n with
  | zero => rfl
  | succ n ih => exact ⟨.q1, rfl, plus_live_q1, ih⟩

/-- Over `a⁺` the cloud after `aⁿ` carries every origin below `n`, all in the accepting state, so
origins accumulate without bound. -/
theorem plus_cloud (n o : ℕ) : (Q.q1, some o) ∈ plus.cloud (List.replicate n a) ↔ o < n := by
  constructor
  · intro h
    simpa using origin_lt_of_mem_cloud h
  · intro ho
    obtain ⟨m, rfl⟩ : ∃ m, n = o + (m + 1) := ⟨n - o - 1, by omega⟩
    refine mem_cloud_some.2
      ⟨by simp, ?_, (Q.q1, none), mem_cloud_none.2 ⟨.q1, plus_live_q1, ?_, ?_⟩,
      1, rfl⟩
    · rw [List.drop_replicate, Nat.add_sub_cancel_left]
      exact ⟨.q1, rfl, plus_live_q1, plus_liveRun_q1 m⟩
    · rw [List.take_replicate, Nat.min_eq_left (Nat.le_add_right _ _)]
      exact plus_liveRun_q1 o
    · exact fun _ h ↦ nomatch h

/-- The automaton of `{a⁺, b}`: the automaton of `a⁺` with the accepting `q₂` reached from `q₀` on
`b`. -/
def plusB : Automaton Sym Q ℕ where
  init := .q0
  step
    | .q0, a => some .q1
    | .q1, a => some .q1
    | .q0, b => some .q2
    | _, _ => none
  accept
    | .q1 => some 1
    | .q2 => some 2
    | _ => none

/-- Every state is live. -/
theorem plusB_live (q : Q) : plusB.Live q ↔ q ∈ [Q.q0, Q.q1, Q.q2] := by
  cases q
  · exact ⟨fun _ ↦ by decide, fun _ ↦ live_of_runs [] [a] (by decide) (by decide)⟩
  · exact ⟨fun _ ↦ by decide, fun _ ↦ live_of_runs [a] [] (by decide) (by decide)⟩
  · exact ⟨fun _ ↦ by decide, fun _ ↦ live_of_runs [b] [] (by decide) (by decide)⟩

/-- No transition enters `q₀`. -/
theorem plusB_reEntrant : plusB.ReEntrant ↔ false = true :=
  ⟨fun h ↦ absurd h (not_reEntrant_of_no_incoming (L := fun _ ↦ True) (fun _ _ ↦ trivial)
    (by rintro ⟨⟩ ⟨⟩ <;> decide)), nofun⟩

/-- After `aa` the accepting state carries the two in-window origins 0 and 1, as well as `before`.
-/
theorem plusB_cloud :
    plusB.cloud [a, a] = {p | p ∈ [(Q.q1, none), (Q.q1, some 0), (Q.q1, some 1)]} :=
  cloud_eq_of_cloudList plusB_live plusB_reEntrant (by decide)

/-- On `b` all three pairs die, their acceptance opens the gate for one fresh origin, and the cloud
is unanimous: the model certifies `aab` at origin 2. A state that holds two origins can still
contribute to unanimity. -/
theorem plusB_certifies : plusB.ModelCertifies [a, a, b] 2 :=
  (modelCertifies_iff_cloudList plusB_live plusB_reEntrant).2 (by decide)

end Examples

end SplitWindows
