module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Order.Interval.Finset.Nat
public import SplitWindows.Bounds
public import SplitWindows.Exact

/-!
# Theorem 9, the bound on witnesses

Theorem 9, the bound on the words that witness a failure of condition (3). The non-empty prefixes of
the words of `X*` are the words spelled by the paths of a nondeterministic automaton `P` over the
live states, which follows `δ` and may reset to `q₀` before a byte read from an accepting state.
When condition (3) fails, a shortest joint path of `δ` from an accepting state and of `P` from `q₀`
repeats no pair of states, so with `n` live states there are `u` in `X`, a non-empty `r` with `u r`
in `X` and `z` with `r z` in `X*` of total length at most `n² + 2n - 2`.
-/

@[expose] public section

namespace SplitPoints

namespace Automaton

universe u v w

variable {α : Type u} {σ : Type v} {τ : Type w} (A : Automaton α σ τ)

/-- `Pref₊(X*)`: the non-empty prefixes of the words of `X*`. -/
def PrefPlus (r : List α) : Prop := r ≠ [] ∧ ∃ z, A.InStar (r ++ z)

/-- A path of the automaton `P` of Theorem 9's proof from one state to another: each byte either
follows `δ` into a live state or, when the current state accepts, is read from `q₀` in its place,
again into a live state. -/
inductive PPath (A : Automaton α σ τ) : σ → List α → σ → Prop
  | nil (p : σ) : PPath A p [] p
  | step {p p₁ p₂ : σ} {b : α} {r : List α} :
      A.step p b = some p₁ → A.Live p₁ → PPath A p₁ r p₂ → PPath A p (b :: r) p₂
  | reset {p p₁ p₂ : σ} {b : α} {r : List α} :
      A.Accepting p → A.step A.init b = some p₁ → A.Live p₁ →
        PPath A p₁ r p₂ → PPath A p (b :: r) p₂

variable {A}

/-- A path of `P` from `p` over the empty word ends in `q` exactly when `p = q`. -/
theorem pPath_nil_iff {p q : σ} : A.PPath p [] q ↔ p = q := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact .nil p

/-- A path of `P` from `p` over `b :: r` to `q` is exactly a step on `b` into a live state `p₁`, by
`δ` from `p` or, when `p` accepts, from `q₀` in its place, followed by a path from `p₁` over `r` to
`q`. -/
theorem pPath_cons_iff {p q : σ} {b : α} {r : List α} :
    A.PPath p (b :: r) q ↔
      ∃ p₁, A.Live p₁ ∧ A.PPath p₁ r q ∧
        (A.step p b = some p₁ ∨ (A.Accepting p ∧ A.step A.init b = some p₁)) := by
  constructor
  · intro h
    cases h with
    | step hs hl hrest => exact ⟨_, hl, hrest, Or.inl hs⟩
    | reset ha hs hl hrest => exact ⟨_, hl, hrest, Or.inr ⟨ha, hs⟩⟩
  · rintro ⟨p₁, hl, hrest, hs | ⟨ha, hs⟩⟩
    · exact .step hs hl hrest
    · exact .reset ha hs hl hrest

/-- Paths of `P` compose: a path from `p` over `u` to `m` followed by a path from `m` over `v` to
`q` is a path from `p` over `u ++ v` to `q`. -/
theorem PPath.append {p m q : σ} {u v : List α} (h : A.PPath p u m) (h' : A.PPath m v q) :
    A.PPath p (u ++ v) q := by
  induction h with
  | nil => exact h'
  | step hs hl _ ih => exact .step hs hl (ih h')
  | reset ha hs hl _ ih => exact .reset ha hs hl (ih h')

/-- A path of `P` passes through a state after each of its prefixes. -/
theorem PPath.split {p q : σ} (u : List α) {v : List α} (h : A.PPath p (u ++ v) q) :
    ∃ m, A.PPath p u m ∧ A.PPath m v q := by
  induction u generalizing p with
  | nil => exact ⟨p, .nil p, h⟩
  | cons b u ih =>
    cases h with
    | step hs hl hrest =>
      obtain ⟨m, hm, hmq⟩ := ih hrest
      exact ⟨m, .step hs hl hm, hmq⟩
    | reset ha hs hl hrest =>
      obtain ⟨m, hm, hmq⟩ := ih hrest
      exact ⟨m, .reset ha hs hl hm, hmq⟩

/-- The states of `P` are live. -/
theorem PPath.live_end {p q : σ} {r : List α} (h : A.PPath p r q) (hp : A.Live p) : A.Live q := by
  induction h with
  | nil => exact hp
  | step _ hl _ ih => exact ih hl
  | reset _ _ hl _ ih => exact ih hl

/-- A live run is a path of `P` that never resets. -/
theorem LiveRun.pPath {p q : σ} {u : List α} (h : A.LiveRun p u q) : A.PPath p u q := by
  induction u generalizing p with
  | nil =>
    have : p = q := h
    exact this ▸ .nil p
  | cons b u ih =>
    obtain ⟨r, hr, hl, hru⟩ := h
    exact .step hr hl (ih hru)

/-- A non-empty path from `q₀` is a path from every accepting state, which resets at once. -/
theorem PPath.of_init {q p : σ} {r : List α} (hq : q = A.init ∨ A.Accepting q) (hr : r ≠ [])
    (h : A.PPath A.init r p) : A.PPath q r p := by
  rcases hq with rfl | hq
  · exact h
  · cases h with
    | nil => exact absurd rfl hr
    | step hs hl hrest => exact .reset hq hs hl hrest
    | reset _ hs hl hrest => exact .reset hq hs hl hrest

/-- A path of `P` spells a sequence of accepted factors followed by a prefix of a live run. The path
is read after a word `a` that leads from `q₀` to its first state. -/
theorem PPath.exists_factors {q p : σ} {r : List α} (h : A.PPath q r p) :
    ∀ a : List α, A.run A.init a = some q → ∃ (fs : List (List α)) (tail : List α), A.Factors fs ∧
      a ++ r = fs.flatten ++ tail ∧ A.run A.init tail = some p ∧ (a ++ r ≠ [] → tail ≠ []) := by
  induction h with
  | nil p => exact fun a ha ↦ ⟨[], a, by simp [Factors], by simp, ha, by simp⟩
  | @step p p₁ p₂ b r hs _ _ ih =>
    intro a ha
    obtain ⟨fs, tail, hfs, hflat, hrun, hne⟩ :=
      ih (a ++ [b]) (A.run_append_eq_some.2 ⟨p, ha, by simp [run, hs]⟩)
    rw [List.append_assoc, List.singleton_append] at hflat hne
    exact ⟨fs, tail, hfs, hflat, hrun, hne⟩
  | @reset p p₁ p₂ b r hacc hs _ _ ih =>
    intro a ha
    obtain ⟨fs, tail, hfs, hflat, hrun, hne⟩ := ih [b] (by simp [run, hs])
    rw [List.singleton_append] at hflat hne
    by_cases hnil : a = []
    · subst hnil
      exact ⟨fs, tail, hfs, hflat, hrun, hne⟩
    · refine ⟨a :: fs, tail, ?_, ?_, hrun, fun _ ↦ hne (List.cons_ne_nil _ _)⟩
      · intro g hg
        rcases List.mem_cons.1 hg with rfl | hg
        · exact ⟨hnil, p, ha, hacc⟩
        · exact hfs g hg
      · rw [List.flatten_cons, List.append_assoc, hflat]

/-- A non-empty prefix of a factorization is spelled by resetting at each factor's end. -/
theorem exists_pPath_of_factors (fs : List (List α)) (hfs : A.Factors fs) :
    ∀ (r z : List α), r ≠ [] → fs.flatten = r ++ z → ∀ q,
      q = A.init ∨ A.Accepting q → ∃ p, A.PPath q r p := by
  induction fs with
  | nil =>
    intro r z hr hflat
    rw [List.flatten_nil] at hflat
    exact absurd (List.append_eq_nil_iff.1 hflat.symm).1 hr
  | cons f fs ih =>
    intro r z hr hflat q hq
    obtain ⟨hf, qa, hrun, hacc⟩ := hfs f (List.mem_cons_self ..)
    have hfs' : A.Factors fs := fun g hg ↦ hfs g (List.mem_cons_of_mem _ hg)
    have hlive : A.PPath A.init f qa := (liveRun_of_run A.reachable_init hrun hacc.coAcc).pPath
    rw [List.flatten_cons] at hflat
    rcases List.append_eq_append_iff.1 hflat with ⟨a', hra, hrest⟩ | ⟨c', hfc, -⟩
    · by_cases ha' : a' = []
      · subst ha'
        rw [List.append_nil] at hra
        exact ⟨qa, hra ▸ hlive.of_init hq hf⟩
      · obtain ⟨p, hp⟩ := ih hfs' a' z ha' hrest qa (Or.inr hacc)
        exact ⟨p, hra ▸ (hlive.of_init hq hf).append hp⟩
    · rw [hfc] at hrun
      obtain ⟨ρ, hρ, hc⟩ := A.run_append_eq_some.1 hrun
      exact ⟨ρ, (liveRun_of_run A.reachable_init hρ
        (CoAcc.of_run hc hacc.coAcc)).pPath.of_init hq hr⟩

/-- Theorem 9, the automaton `P` of the proof: a word is a non-empty prefix of a word of `X*`
exactly when it is non-empty and some path of `P` from `q₀` spells it. -/
theorem prefPlus_iff {r : List α} : A.PrefPlus r ↔ r ≠ [] ∧ ∃ p, A.PPath A.init r p := by
  constructor
  · rintro ⟨hr, z, fs, hfs, hflat⟩
    exact ⟨hr, exists_pPath_of_factors fs hfs r z hr hflat A.init (Or.inl rfl)⟩
  · rintro ⟨hr, p, hp⟩
    obtain ⟨fs, tail, hfs, hflat, hrun, hne⟩ := hp.exists_factors [] rfl
    rw [List.nil_append] at hflat hne
    obtain ⟨c, qa, hc, hacc⟩ : A.CoAcc p := by
      cases hp with
      | nil => exact absurd rfl hr
      | step _ hl hrest => exact (hrest.live_end hl).2
      | reset _ _ hl hrest => exact (hrest.live_end hl).2
    refine ⟨hr, c, fs ++ [tail ++ c], ?_, ?_⟩
    · intro g hg
      rcases List.mem_append.1 hg with hg | hg
      · exact hfs g hg
      · rw [List.mem_singleton.1 hg]
        exact Word.of_run (by simp [hne hr]) (A.run_append_eq_some.2 ⟨p, hrun, hc⟩) hacc
    · rw [List.flatten_append, List.flatten_singleton, hflat, List.append_assoc]

/-- Condition (3) of Theorem 9 through `Pref₊(X*)`: no word of `X` is a word of `X` followed by a
word of `Pref₊(X*)`. -/
theorem noOverlap_iff_prefPlus :
    A.NoOverlap ↔ ∀ u r : List α, A.Word u → A.Word (u ++ r) → ¬ A.PrefPlus r :=
  ⟨fun h u r hu hur ⟨hr, z, hz⟩ ↦
    h u r z hu hr hur hz, fun h u r z hu hr hur hz ↦ h u r hu hur ⟨hr, z, hz⟩⟩

/-- A shortest joint path repeats no pair: when `δ` reads a non-empty `r` from a live state `q` to a
co-accessible state while `P` reads it from `q₀`, some non-empty word of at most `n²` bytes is read
the same way, between the same states. The pairs after one byte or more, of a live state of `δ` and
a state of `P`, number at most `n²`. -/
theorem exists_joint_le (hfin : {q | A.Live q}.Finite) {q pa p' : σ} (hq : A.Live q)
    (hpa : A.CoAcc pa) {r : List α} (hr : r ≠ []) (hrun : A.run q r = some pa)
    (hP : A.PPath A.init r p') :
    ∃ r', r' ≠ [] ∧ r'.length ≤ A.liveCard ^ 2 ∧ A.run q r' = some pa ∧ A.PPath A.init r' p' := by
  induction hn : r.length using Nat.strongRecOn generalizing r with
  | ind len ih =>
    by_cases hle : r.length ≤ A.liveCard ^ 2
    · exact ⟨r, hr, hle, hrun, hP⟩
    · have hs : ∀ i : ℕ, ∃ s, A.run q (r.take i) = some s ∧
        A.run s (r.drop i) = some pa ∧ A.Live s := by
        intro i
        have h := hrun
        rw [← List.take_append_drop i r] at h
        obtain ⟨s, hs1, hs2⟩ := A.run_append_eq_some.1 h
        exact ⟨s, hs1, hs2, hq.1.run hs1, CoAcc.of_run hs2 hpa⟩
      have hm : ∀ i : ℕ, ∃ m, A.PPath A.init (r.take i) m ∧ A.PPath m (r.drop i) p' ∧ A.Live m := by
        intro i
        have h := hP
        rw [← List.take_append_drop i r] at h
        obtain ⟨m, hm1, hm2⟩ := h.split
        exact ⟨m, hm1, hm2, hm1.live_end hq.init⟩
      choose s hs1 hs2 hs3 using hs
      choose m hm1 hm2 hm3 using hm
      have cut : ∀ i j, 1 ≤ i → i < j → j ≤ r.length → (s i, m i) = (s j, m j) →
          ∃ r', r' ≠ [] ∧ r'.length < r.length ∧ A.run q r' = some pa ∧ A.PPath A.init r' p' := by
        intro i j hi hij hj he
        obtain ⟨he1, he2⟩ := Prod.mk.inj he
        refine ⟨r.take i ++ r.drop j, ?_, ?_, ?_, ?_⟩
        · intro hnil
          have := congrArg List.length hnil
          simp only [List.length_append, List.length_take,
            List.length_drop, List.length_nil] at this
          omega
        · simp only [List.length_append, List.length_take, List.length_drop]
          omega
        · exact A.run_append_eq_some.2 ⟨s i, hs1 i, he1 ▸ hs2 j⟩
        · exact (hm1 i).append (he2 ▸ hm2 j)
      have hshort : ∃ r', r' ≠ [] ∧ r'.length < r.length ∧
        A.run q r' = some pa ∧ A.PPath A.init r' p' := by
        have hmaps : ∀ i ∈ Finset.Icc 1 r.length, (s i, m i) ∈
          hfin.toFinset ×ˢ hfin.toFinset := fun i _ ↦
          Finset.mem_product.2 ⟨hfin.mem_toFinset.2 (hs3 i), hfin.mem_toFinset.2 (hm3 i)⟩
        have hcard : (hfin.toFinset ×ˢ hfin.toFinset).card < (Finset.Icc 1 r.length).card := by
          rw [Finset.card_product, Nat.card_Icc,
            ← Set.ncard_eq_toFinset_card _ hfin, Nat.add_sub_cancel, ← sq]
          exact Nat.lt_of_not_le hle
        obtain ⟨i, hi, j, hj, hne, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
        rw [Finset.mem_Icc] at hi hj
        rcases Nat.lt_or_gt_of_ne hne with hij | hji
        · exact cut i j hi.1 hij hj.2 he
        · exact cut j i hj.1 hji hi.2 he.symm
      obtain ⟨r', hr', hlen, hrun', hP'⟩ := hshort
      exact ih r'.length (by omega) hr' hrun' hP' rfl

/-- The words of a failure of condition (3), each as short as the states allow. With `n` live
states, if a word `u` of `X` followed by a non-empty `r` is a word of `X` and `r` is a prefix of a
word of `X*`, then the three words can be chosen with `|r| ≤ n²`, `|z| ≤ n - 1` and `|u| ≤ n`, and
with `|u| ≤ n - 1` when `q₀` does not accept. -/
theorem exists_overlap_parts (hfin : {q | A.Live q}.Finite) (h : ¬ A.NoOverlap) :
    ∃ u r z : List α, A.Word u ∧ r ≠ [] ∧ A.Word (u ++ r) ∧
      A.InStar (r ++ z) ∧ u.length ≤ A.liveCard ∧
      (¬ A.Accepting A.init → u.length < A.liveCard) ∧
        r.length ≤ A.liveCard ^ 2 ∧ z.length < A.liveCard := by
  have hex : ∃ u r z : List α, A.Word u ∧ r ≠ [] ∧ A.Word (u ++ r) ∧ A.InStar (r ++ z) := by
    by_contra hno
    exact h fun u r z hu hr hur hz ↦ hno ⟨u, r, z, hu, hr, hur, hz⟩
  obtain ⟨u, r, z, ⟨hune, q, hq, hqacc⟩, hr, ⟨-, pa, hpa, hpacc⟩, hz⟩ := hex
  have hqlive : A.Live q := ⟨A.reachable_init.run hq, hqacc.coAcc⟩
  obtain ⟨pa', hq', hrun⟩ := A.run_append_eq_some.1 hpa
  rw [hq] at hq'
  cases hq'
  obtain ⟨-, p', hP⟩ := prefPlus_iff.1 ⟨hr, z, hz⟩
  obtain ⟨r', hr', hlen, hrun', hP'⟩ := exists_joint_le hfin hqlive hpacc.coAcc hr hrun hP
  obtain ⟨fs, tail, hfs, hflat, htail, hne⟩ := hP'.exists_factors [] rfl
  rw [List.nil_append] at hflat hne
  have hp'live : A.Live p' := hP'.live_end hqlive.init
  obtain ⟨c, qa, hclen, hc, hacc⟩ := hp'live.exists_completion_lt hfin
  have hstar : A.InStar (r' ++ c) := by
    refine ⟨fs ++ [tail ++ c], ?_, ?_⟩
    · intro g hg
      rcases List.mem_append.1 hg with hg | hg
      · exact hfs g hg
      · rw [List.mem_singleton.1 hg]
        exact Word.of_run (by simp [hne hr']) (A.run_append_eq_some.2 ⟨p', htail, hc⟩) hacc
    · rw [List.flatten_append, List.flatten_singleton, hflat, List.append_assoc]
  have hu : ∃ a, a ≠ [] ∧ a.length ≤ A.liveCard ∧ (¬ A.Accepting A.init → a.length < A.liveCard) ∧
      A.run A.init a = some q := by
    by_cases hqi : q = A.init
    · subst hqi
      have hre : A.ReEntrant := ⟨u, hune, liveRun_of_run A.reachable_init hq hqacc.coAcc⟩
      obtain ⟨a, ha, hle, harun⟩ := hre.exists_run_le hfin
      exact ⟨a, ha, hle, fun hno ↦ absurd hqacc hno, harun⟩
    · obtain ⟨a, ha, hlt, harun⟩ := hqlive.exists_run_lt hfin hqi
      exact ⟨a, ha, Nat.le_of_lt hlt, fun _ ↦ hlt, harun⟩
  obtain ⟨a, ha, hale, halt, harun⟩ := hu
  exact ⟨a, r', c, Word.of_run ha harun hqacc, hr',
    Word.of_run (by simp [ha]) (A.run_append_eq_some.2 ⟨q, harun, hrun'⟩) hpacc,
      hstar, hale, halt, hlen, hclen⟩

/-- Theorem 9, the bound on the returned words: over `n` live states with a start state that does
not accept, when condition (3) fails there are `u` in `X`, a non-empty `r` with `u r` in `X` and `z`
with `r z` in `X*`, of total length at most `n² + 2n - 2`. -/
theorem exists_overlap_le (hfin : {q | A.Live q}.Finite) (h0 : ¬ A.Accepting A.init)
    (h : ¬ A.NoOverlap) :
    ∃ u r z : List α, A.Word u ∧ r ≠ [] ∧ A.Word (u ++ r) ∧ A.InStar (r ++ z) ∧
      u.length + r.length + z.length ≤ A.liveCard ^ 2 + 2 * A.liveCard - 2 := by
  obtain ⟨u, r, z, hu, hr, hur, hz, -, hlt, hrlen, hzlen⟩ := exists_overlap_parts hfin h
  have := hlt h0
  exact ⟨u, r, z, hu, hr, hur, hz, by omega⟩

/-- The same bound with nothing assumed of the start state: the total length is at most
`n² + 2n - 1`. -/
theorem exists_overlap_le_of_finite (hfin : {q | A.Live q}.Finite) (h : ¬ A.NoOverlap) :
    ∃ u r z : List α, A.Word u ∧ r ≠ [] ∧ A.Word (u ++ r) ∧ A.InStar (r ++ z) ∧
      u.length + r.length + z.length ≤ A.liveCard ^ 2 + 2 * A.liveCard - 1 := by
  obtain ⟨u, r, z, hu, hr, hur, hz, hle, -, hrlen, hzlen⟩ := exists_overlap_parts hfin h
  exact ⟨u, r, z, hu, hr, hur, hz, by omega⟩

end Automaton

end SplitPoints
