module

public import Mathlib.Order.Interval.Set.Nat
public import SplitWindows.Chosen
public import SplitWindows.ExactExamples
public import SplitWindows.Specialization
public import SplitWindows.Unroll

/-!
# The small examples

The small examples of Sections 5, 9, 12 and 13: the freshness and rename examples of Lemma 3, the
token kinds of Corollary 5's example, the obstructions that place the examples of Section 9.2
outside the exact class, the missed windows and the globally complete sets after Theorem 11, the
negative row `a⁺` of Table 4, under the model and under Definition 1, and the two reset-word
examples of Section 13.
-/

@[expose] public section

namespace SplitPoints

namespace Automaton

universe u v w

variable {α : Type u} {σ : Type v} {τ : Type w} (A : Automaton α σ τ)

/-- The model misses `(W, o)`: a witnessed certificate it refuses. -/
def Missed (W : List α) (o : ℕ) : Prop := A.Witnessed W o ∧ ¬ A.ModelCertifies W o

/-- The model is globally complete: it certifies every witnessed certificate. -/
def GloballyComplete : Prop := ∀ W o, A.Witnessed W o → A.ModelCertifies W o

variable {A}

/-- The model is globally complete exactly when it misses no pair. -/
theorem globallyComplete_iff : A.GloballyComplete ↔ ∀ W o, ¬ A.Missed W o := by
  constructor
  · exact fun h W o hm ↦ hm.2 (h W o hm.1)
  · intro h W o hw
    by_contra hn
    exact h W o ⟨hw, hn⟩

/-- A missed window has at least two bytes: at length one the model is exact on occurring bytes. -/
theorem Missed.two_le {W : List α} {o : ℕ} (h : A.Missed W o) : 2 ≤ W.length := by
  obtain ⟨⟨hc, hocc⟩, hn⟩ := h
  by_contra hlt
  have ho := hc.1
  obtain ⟨b, rfl⟩ : ∃ b, W = [b] := List.length_eq_one_iff.1 (by omega)
  obtain rfl : o = 0 := by simpa using ho
  exact not_certifiedWindow_of_refused hocc hn hc

/-- Where every factorization is the scan, the model is globally complete. -/
theorem ScanExact.globallyComplete (h : A.ScanExact) : A.GloballyComplete :=
  fun _ _ hw ↦ h.modelCertifies hw

/-- An obstruction to condition (3) of Theorem 9: `u ∈ X`, a non-empty `r` with `u r ∈ X`, and
`r z ∈ X*`. -/
theorem not_noOverlap_of {u r z : List α} (hu : A.Word u) (hr : r ≠ []) (hur : A.Word (u ++ r))
    (hz : A.InStar (r ++ z)) : ¬ A.NoOverlap := fun h ↦ h u r z hu hr hur hz

/-- A token set with a comment opener `s s`, comments that run through `t`, and a word of `X*` that
begins with `t` is outside the exact class: `s s` followed by `t` is one comment for the scan and
two factors otherwise. -/
theorem comment_obstruction {s t : α} {z : List α} {gs : List (List α)} (h₁ : A.Word [s, s])
    (h₂ : A.Word [s, s, t]) (hgs : A.Factors gs) (hflat : gs.flatten = [t] ++ z) :
    ¬ A.NoOverlap ∧ ¬ A.ScanExact ∧ A.Factors ([s, s] :: gs) ∧ ¬ A.IsScan ([s, s] :: gs) := by
  have hno : ¬ A.NoOverlap :=
    not_noOverlap_of (u := [s, s]) (r := [t]) (z := z) h₁ (by simp) h₂ ⟨gs, hgs, hflat⟩
  refine ⟨hno, fun h ↦ hno h.noOverlap, ?_, not_isScan_of_overlap (r := [t]) h₁ (by simp) h₂ hflat⟩
  intro f hf
  rcases List.mem_cons.1 hf with rfl | hf
  · exact h₁
  · exact hgs f hf

/-! ### Token languages of the runs of one byte -/

section Unary

variable {a : α} (hA : ∀ f, A.Word f ↔ f ≠ [] ∧ ∀ s ∈ f, s = a)

include hA

/-- When the tokens are the non-empty runs of one byte, a run of that byte is scanned as a single
token. -/
theorem unary_covers (n : ℕ) {p : ℕ} (hp : p ≤ n) :
    A.Complete (List.replicate (n + 1) a) ∧ A.Covers (List.replicate (n + 1) a) 0 p := by
  obtain ⟨-, q, hq, t, ht⟩ :=
    (hA (List.replicate (n + 1) a)).2 ⟨by simp, fun s hs ↦ List.eq_of_mem_replicate hs⟩
  have hl : A.LongestMatch (List.replicate (n + 1) a) (n + 1) t :=
    ⟨⟨Nat.succ_pos n, by simp, q, by simpa using hq, ht⟩, fun m t' hm ↦ by simpa using hm.le_length⟩
  have h1 : A.offs (List.replicate (n + 1) a) 1 = n + 1 := by
    have := offs_succ_of_longestMatch (A := A)
      (x := List.replicate (n + 1) a) (k := 0) (by simpa using hl)
    simpa using this
  have h2 := offs_le_con (A := A) (List.replicate (n + 1) a) 1
  have h3 := con_le_length (A := A) (List.replicate (n + 1) a)
  rw [List.length_replicate] at h3
  refine ⟨?_, 0, offs_zero _, Nat.zero_le _, ?_⟩
  · rw [Complete, List.length_replicate]
    omega
  · rw [Nat.zero_add, h1]
    omega

/-- Such a token language tokenizes completely only the runs of the byte. -/
theorem unary_complete {x : List α} (hx : A.Complete x) : ∀ s ∈ x, s = a := by
  obtain ⟨fs, hfs, rfl, -⟩ := hx.exists_factorization
  intro s hs
  obtain ⟨f, hf, hsf⟩ := List.mem_flatten.1 hs
  exact ((hA f).1 (hfs f hf)).2 s hsf

/-- Such a token language has no witnessed certified split window: a window that occurs is a run of
the byte, and one more byte before it moves the start of the single token away from every origin. -/
theorem unary_not_witnessed (W : List α) (o : ℕ) : ¬ A.Witnessed W o := by
  rintro ⟨⟨-, hc⟩, u, v, hx⟩
  have hall : ∀ s ∈ W, s = a := fun s hs ↦ unary_complete hA hx s (by simp [hs])
  have hW : W = List.replicate W.length a := List.eq_replicate_iff.2 ⟨rfl, hall⟩
  have hcat : [a] ++ W ++ [] = List.replicate (W.length + 1) a := by
    rw [List.append_nil, List.replicate_succ, ← hW]
    rfl
  have h := hc [a] []
  rw [hcat] at h
  have h0 := unary_covers hA W.length (p := [a].length + W.length - 1) (by simp)
  have := (h h0.1).unique h0.2
  simp at this

end Unary

end Automaton

end SplitPoints

namespace SplitWindows

namespace Examples

open SplitPoints SplitPoints.Automaton

open SplitWindows.Examples.Sym

/-! ### Lemma 3: freshness is not decorative, and the rename leaves the `before` support -/

/-- Over `{a⁺, b}` the cloud after `a` carries `before` and the origin 0. -/
theorem plusB_cloud_a : plusB.cloud [a] = {p | p ∈ [(Q.q1, none), (Q.q1, some 0)]} :=
  cloud_eq_of_cloudList plusB_live plusB_reEntrant (by decide)

/-- Stepping the cloud after `a` on `a` with the offset 0, which is not fresh, merges the seed into
the origin 0: the cloud is unchanged. -/
theorem plusB_step_stale : plusB.cloudStep (plusB.cloud [a]) a 0 = plusB.cloud [a] := by
  have hC : ∀ p, p ∈ [(Q.q1, (none : Option ℕ)), (Q.q1, some 0)] ↔ p ∈ plusB.cloud [a] := by
    intro p
    rw [plusB_cloud_a]
    rfl
  have h : (∀ p ∈ plusB.cloudStepList [Q.q0, Q.q1, Q.q2] false [(Q.q1, none), (Q.q1, some 0)] a 0,
        p ∈ [(Q.q1, (none : Option ℕ)), (Q.q1, some 0)]) ∧
      ∀ p ∈ [(Q.q1, (none : Option ℕ)), (Q.q1, some 0)],
        p ∈ plusB.cloudStepList [Q.q0, Q.q1, Q.q2] false [(Q.q1, none), (Q.q1, some 0)] a 0 := by
    decide
  ext p
  rw [← mem_cloudStepList plusB_live plusB_reEntrant hC, ← hC]
  exact ⟨h.1 p, h.2 p⟩

/-- Stepping it with the fresh offset 1 creates a second origin, and the two successors have
different keys: the same key would have two successors under arbitrary offsets. -/
theorem plusB_step_fresh :
    plusB.cloudStep (plusB.cloud [a]) a 1 =
      {p | p ∈ [(Q.q1, none), (Q.q1, some 0), (Q.q1, some 1)]} ∧
      key (plusB.cloudStep (plusB.cloud [a]) a 0) ≠
        key (plusB.cloudStep (plusB.cloud [a]) a 1) := by
  have h1 : plusB.cloudStep (plusB.cloud [a]) a 1 = plusB.cloud [a, a] := (cloud_snoc [a] a).symm
  refine ⟨h1.trans plusB_cloud, fun h ↦ ?_⟩
  rw [plusB_step_stale, h1] at h
  have htwo := ((key_eq_iff (aligned_cloud _) (aligned_cloud _)).1 h).2.2
  have hmem : Q.q1 ∈ twoSet (plusB.cloud [a, a]) := by
    rw [plusB_cloud]
    exact ⟨0, 1, by decide, by decide, by decide⟩
  rw [← htwo, plusB_cloud_a] at hmem
  obtain ⟨o, o', hne, ho, ho'⟩ := hmem
  simp only [Set.mem_ofPred_eq, List.mem_cons, Prod.mk.injEq,
    reduceCtorEq, and_false, Option.some.injEq,
    true_and, List.mem_nil_iff, or_false, false_or] at ho ho'
  exact hne (ho.trans ho'.symm)

/-- The single-token set `{a}`. -/
abbrev single : Automaton Sym (List Sym) (List Sym) := trie [[a]]

/-- Over `{a}`, stepping `C₀` on `a` renames the `before` origin of `q₀` to 0, so the `before`
support of the successor is empty, where the image with nothing set aside holds `δ(q₀, a)`. -/
theorem single_rename :
    single.cloud [a] = {p | p ∈ [([a], some 0)]} ∧ beforeSet (single.cloud [a]) = ∅ ∧
      [a] ∈ single.plainImage (beforeSet single.cloud₀) a := by
  have hc : single.cloud [a] = {p | p ∈ [([a], some 0)]} := trie_cloud_eq (by decide)
  refine ⟨hc, ?_, trie_live.2 (by decide), [],
    ⟨trie_live.2 (by decide), rfl⟩, trie_step.2 ⟨rfl, by decide⟩⟩
  ext q
  simp [beforeSet, hc]

/-! ### Corollary 5: token kinds can cost exponentially many states -/

/-- The binary words of length `k`. -/
def words : ℕ → List (List Bool)
  | 0 => [[]]
  | k + 1 => (words k).flatMap fun w ↦ [false :: w, true :: w]

/-- A binary word is among the words of length `k` exactly when its length is `k`. -/
theorem mem_words {k : ℕ} {w : List Bool} : w ∈ words k ↔ w.length = k := by
  induction k generalizing w with
  | zero => simp [words]
  | succ k ih =>
    cases w with
    | nil => simp [words]
    | cons c w => cases c <;> simp [words, ih]

/-- A binary word is a prefix of a word of length `k` exactly when its length is at most `k`. -/
theorem mem_prefixes_words {k : ℕ} {q : List Bool} : q ∈ prefixes (words k) ↔ q.length ≤ k := by
  rw [mem_prefixes]
  constructor
  · rintro ⟨w, hw, hq⟩
    rw [← mem_words.1 hw]
    exact hq.length_le
  · intro h
    exact ⟨q ++ List.replicate (k - q.length) false,
      mem_words.2 (by simp; omega), List.prefix_append _ _⟩

/-- The automaton that gives every binary word of length `k` its own token kind: the trie of the
words, which accepts each word as itself. -/
abbrev kinds (k : ℕ) : Automaton Bool (List Bool) (List Bool) := trie (words k)

/-- The Boolean recognizer of the binary words of length `k`: a counter from `0` to `k`. -/
def counter (k : ℕ) : Automaton Bool ℕ Unit where
  init := 0
  step i _ := if i < k then some (i + 1) else none
  accept i := if i = k then some () else none

/-- The counter starts at `0`. -/
@[simp] theorem counter_init (k : ℕ) : (counter k).init = 0 := rfl

/-- The counter runs from `i` over `f` to `q` exactly when `q = i + |f|` and `f` is empty or
`i + |f| ≤ k`. -/
theorem counter_run {k i q : ℕ} {f : List Bool} :
    (counter k).run i f = some q ↔ q = i + f.length ∧ (f = [] ∨ i + f.length ≤ k) := by
  induction f generalizing i with
  | nil => simp [eq_comm]
  | cons c f ih =>
    rw [run_cons_eq_some]
    constructor
    · rintro ⟨r, hr, hrun⟩
      have hr' : (if i < k then some (i + 1) else none) = some r := hr
      split at hr'
      · obtain rfl := Option.some.inj hr'
        obtain ⟨rfl, h⟩ := ih.1 hrun
        refine ⟨by simp; omega, Or.inr ?_⟩
        rcases h with rfl | h
        · simp
          omega
        · simp
          omega
      · cases hr'
    · rintro ⟨rfl, h⟩
      have hle : i + (f.length + 1) ≤ k := by simpa using h
      refine ⟨i + 1, ?_, ih.2 ⟨by simp; omega, Or.inr (by omega)⟩⟩
      change (if i < k then some (i + 1) else none) = some (i + 1)
      rw [ite_eq_left (by omega)]

/-- A state of the counter accepts exactly when it is `k`. -/
theorem counter_accepting {k i : ℕ} : (counter k).Accepting i ↔ i = k := by
  constructor
  · rintro ⟨t, ht⟩
    have ht' : (if i = k then some () else none) = some t := ht
    split at ht'
    · assumption
    · cases ht'
  · rintro rfl
    exact ⟨(), ite_eq_left rfl⟩

/-- The words of the counter are the non-empty binary words of length `k`. -/
theorem counter_word {k : ℕ} {f : List Bool} : (counter k).Word f ↔ f ≠ [] ∧ f.length = k := by
  constructor
  · rintro ⟨hf, q, hrun, hacc⟩
    obtain ⟨rfl, -⟩ := counter_run.1 hrun
    have := counter_accepting.1 hacc
    exact ⟨hf, by simpa using this⟩
  · rintro ⟨hf, rfl⟩
    exact ⟨hf, f.length, counter_run.2 ⟨by simp, Or.inr (by simp)⟩, counter_accepting.2 rfl⟩

/-- A state of the counter is live exactly when it is at most `k`. -/
theorem counter_live {k i : ℕ} : (counter k).Live i ↔ i ≤ k := by
  constructor
  · rintro ⟨-, v, q, hrun, hacc⟩
    obtain ⟨rfl, -⟩ := counter_run.1 hrun
    have := counter_accepting.1 hacc
    omega
  · intro h
    refine ⟨⟨List.replicate i false, counter_run.2 ⟨by simp, Or.inr (by simpa using h)⟩⟩,
      List.replicate (k - i) false, k, counter_run.2 ⟨by simp; omega, Or.inr (by simp; omega)⟩,
      counter_accepting.2 rfl⟩

/-- The words of the trie of the binary words of length `k` are the non-empty binary words of length
`k`. -/
theorem kinds_word {k : ℕ} {f : List Bool} : (kinds k).Word f ↔ f ≠ [] ∧ f.length = k := by
  rw [trie_word, mem_words]

/-- The binary words of length at most `k` number `2 ^ (k + 1) - 1`. -/
theorem ncard_length_le (k : ℕ) :
    {q : List Bool | q.length ≤ k}.Finite ∧
      {q : List Bool | q.length ≤ k}.ncard + 1 = 2 ^ (k + 1) := by
  induction k with
  | zero =>
    have : {q : List Bool | q.length ≤ 0} = {[]} := by
      ext q
      simp
    rw [this]
    simp
  | succ k ih =>
    obtain ⟨hfin, hcard⟩ := ih
    have hset : {q : List Bool | q.length ≤ k + 1} =
        insert [] ((List.cons false) '' {q | q.length ≤ k} ∪
          (List.cons true) '' {q | q.length ≤ k}) := by
      ext q
      cases q with
      | nil => simp
      | cons c q => cases c <;> simp
    have hf : ((List.cons false) '' {q : List Bool | q.length ≤ k}).Finite := hfin.image _
    have ht : ((List.cons true) '' {q : List Bool | q.length ≤ k}).Finite := hfin.image _
    have hdisj : Disjoint ((List.cons false) '' {q : List Bool | q.length ≤ k})
        ((List.cons true) '' {q : List Bool | q.length ≤ k}) := by
      rw [Set.disjoint_left]
      rintro _ ⟨q, -, rfl⟩ ⟨q', -, h⟩
      simp at h
    have hnil : ([] : List Bool) ∉
        (List.cons false) '' {q : List Bool | q.length ≤ k} ∪
          (List.cons true) '' {q | q.length ≤ k} := by
      simp
    refine ⟨hset ▸ (hf.union ht).insert _, ?_⟩
    rw [hset, Set.ncard_insert_of_notMem hnil (hf.union ht), Set.ncard_union_eq hdisj hf ht,
      Set.ncard_image_of_injective _ (List.cons_injective),
        Set.ncard_image_of_injective _ (List.cons_injective)]
    omega

/-- The live states of the trie of the binary words of length `k` are the binary words of length at
most `k`. -/
theorem kinds_live_eq (k : ℕ) : {q | (kinds k).Live q} = {q : List Bool | q.length ≤ k} := by
  ext q
  exact trie_live.trans mem_prefixes_words

/-- The automaton that keeps the kinds accepts a word of length `k` as itself. -/
theorem kinds_kind_of_length {k : ℕ} {w : List Bool} (h : w.length = k) :
    ((kinds k).run (kinds k).init w).bind (kinds k).accept = some w := by
  have hmem : w ∈ words k := mem_words.2 h
  have hrun : (kinds k).run (kinds k).init w = some w :=
    trie_run.2 ⟨(List.nil_append w).symm, Or.inr (prefixes_of_mem hmem)⟩
  rw [hrun, Option.bind_some, trie_accept.2 ⟨hmem, rfl⟩]

/-- It accepts a word only as itself. -/
theorem kinds_kind_eq {k : ℕ} {w t : List Bool}
    (h : ((kinds k).run (kinds k).init w).bind (kinds k).accept = some t) : t = w := by
  obtain ⟨q, hq, hacc⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨rfl, -⟩ := trie_run.1 hq
  exact (trie_accept.1 hacc).2

/-- The automaton that keeps the kinds is minimal: an automaton with finitely many states that
accepts the same words with the same kinds has at least `2 ^ (k + 1) - 1` live states. The states it
reaches on the words of length at most `k` are live and pairwise different. -/
theorem kinds_minimal (k : ℕ) {σ' : Type*} [Finite σ'] (B : Automaton Bool σ' (List Bool))
    (hB : ∀ w, (B.run B.init w).bind B.accept =
      ((kinds k).run (kinds k).init w).bind (kinds k).accept) :
    2 ^ (k + 1) - 1 ≤ {q | B.Live q}.ncard := by
  have hpad : ∀ p : List Bool, p.length ≤ k →
    (p ++ List.replicate (k - p.length) false).length = k := by
    intro p hp
    rw [List.length_append, List.length_replicate]
    omega
  have hreach : ∀ p : List Bool, p.length ≤ k → ∃ q, B.run B.init p = some q ∧ B.Live q := by
    intro p hp
    have h := hB (p ++ List.replicate (k - p.length) false)
    rw [kinds_kind_of_length (hpad p hp)] at h
    obtain ⟨q', hq', hacc⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨q, hq, hz⟩ := (run_append_eq_some B).1 hq'
    exact ⟨q, hq, ⟨p, hq⟩, _, q', hz, _, hacc⟩
  have hinj : ∀ p p' : List Bool, p.length ≤ k → B.run B.init p = B.run B.init p' → p = p' := by
    intro p p' hp he
    have h := hB (p ++ List.replicate (k - p.length) false)
    rw [kinds_kind_of_length (hpad p hp), run_append, he, ← run_append, hB] at h
    exact List.append_cancel_right (kinds_kind_eq h)
  have hle : {q : List Bool | q.length ≤ k}.ncard ≤ {q | B.Live q}.ncard := by
    refine Set.ncard_le_ncard_of_injOn (fun p ↦ (B.run B.init p).getD B.init) ?_ ?_ (Set.toFinite _)
    · intro p hp
      obtain ⟨q, hq, hl⟩ := hreach p hp
      simpa [hq] using hl
    · intro p hp p' hp' he
      obtain ⟨q, hq, -⟩ := hreach p hp
      obtain ⟨q', hq', -⟩ := hreach p' hp'
      simp only [hq, hq', Option.getD_some] at he
      exact hinj p p' hp (by rw [hq, hq', he])
  have := (ncard_length_le k).2
  omega

/-- The live states of the two automata of Corollary 5's example are finitely many. -/
theorem kinds_counter_finite (k : ℕ) :
    {q | (kinds k).Live q}.Finite ∧ {q | (counter k).Live q}.Finite :=
  ⟨kinds_live_eq k ▸ (ncard_length_le k).1,
    (Set.finite_le_nat k).subset fun _ hq ↦ counter_live.1 hq⟩

/-- Corollary 5's example. With one token kind per binary word of length `k`, the automaton that
keeps the kinds has `2 ^ (k + 1) - 1` live states, any two of which some word tells apart, so no
smaller automaton keeps the kinds; the Boolean recognizer has `k + 1`; the two have the same token
language, hence the same certificates. -/
theorem kinds_counter (k : ℕ) :
    (∀ f, (kinds k).Word f ↔ (counter k).Word f) ∧
      {q | (kinds k).Live q}.ncard = 2 ^ (k + 1) - 1 ∧ {q | (counter k).Live q}.ncard = k + 1 ∧
      (∀ w, w.length = k → (kinds k).accept w = some w) ∧
      (∀ p p', (kinds k).Live p → (kinds k).Live p' → p ≠ p' →
        ∃ z, ((kinds k).run p z).bind (kinds k).accept ≠
          ((kinds k).run p' z).bind (kinds k).accept) ∧
      ∀ W o, (kinds k).ModelCertifies W o ↔ (counter k).ModelCertifies W o := by
  have hw : ∀ f, (kinds k).Word f ↔ (counter k).Word f := fun f ↦ kinds_word.trans counter_word.symm
  refine ⟨hw, ?_, ?_, fun w h ↦
    trie_accept.2 ⟨mem_words.2 h, rfl⟩, ?_, fun W o ↦ modelCertifies_congr hw⟩
  · have : {q | (kinds k).Live q} = {q : List Bool | q.length ≤ k} := by
      ext q
      exact trie_live.trans mem_prefixes_words
    rw [this]
    have := (ncard_length_le k).2
    omega
  · have : {q | (counter k).Live q} = Set.Iic k := by
      ext q
      exact counter_live
    rw [this, Set.ncard_Iic_nat]
  · intro p p' hp hp' hne
    have hpk : p.length ≤ k := mem_prefixes_words.1 (trie_live.1 hp)
    refine ⟨List.replicate (k - p.length) false, ?_⟩
    have hmem : p ++ List.replicate (k - p.length) false ∈ words k := mem_words.2 (by simp; omega)
    have hrun : (kinds k).run p (List.replicate (k - p.length) false) =
        some (p ++ List.replicate (k - p.length) false) :=
      trie_run.2 ⟨rfl, Or.inr (prefixes_of_mem hmem)⟩
    rw [hrun, Option.bind_some, trie_accept.2 ⟨hmem, rfl⟩]
    intro h
    obtain ⟨q', hq', hacc⟩ := Option.bind_eq_some_iff.1 h.symm
    obtain ⟨rfl, -⟩ := trie_run.1 hq'
    obtain ⟨hin, heq⟩ := trie_accept.1 hacc
    have hlen : p'.length = p.length := by
      have h1 := congrArg List.length heq
      simp only [List.length_append] at h1
      omega
    exact hne (List.append_inj_left heq hlen.symm)

/-! ### Theorem 9: the obstructions of the examples -/

/-- `{a, ab, bb}` is outside the exact class, with the obstruction `abb`: `a` and `ab` are words and
`bb` is in `X*`. -/
theorem suffixOne_obstruction :
    suffixOne.Word [a] ∧ suffixOne.Word ([a] ++ [b]) ∧
      suffixOne.InStar ([b] ++ [b]) ∧ ¬ suffixOne.NoOverlap ∧
      ¬ suffixOne.ScanExact := by
  have h1 : suffixOne.Word [a] := by decide
  have h2 : suffixOne.Word ([a] ++ [b]) := by decide
  have h3 : suffixOne.InStar ([b] ++ [b]) :=
    ⟨[[b, b]], (by decide : ∀ f ∈ [[b, b]], suffixOne.Word f), rfl⟩
  have hno := not_noOverlap_of h1 (by simp) h2 h3
  exact ⟨h1, h2, h3, hno, fun h ↦ hno h.noOverlap⟩

/-- `{a, ab, b}` is outside the exact class, with the obstruction `ab`. -/
theorem strictOne_obstruction :
    strictOne.Word [a] ∧ strictOne.Word ([a] ++ [b]) ∧
      strictOne.InStar ([b] ++ []) ∧ ¬ strictOne.NoOverlap ∧
      ¬ strictOne.ScanExact := by
  have h1 : strictOne.Word [a] := by decide
  have h2 : strictOne.Word ([a] ++ [b]) := by decide
  have h3 : strictOne.InStar ([b] ++ []) :=
    ⟨[[b]], (by decide : ∀ f ∈ [[b]], strictOne.Word f), rfl⟩
  have hno := not_noOverlap_of h1 (by simp) h2 h3
  exact ⟨h1, h2, h3, hno, fun h ↦ hno h.noOverlap⟩

/-- `{0, 00, 01}` is outside the exact class, with the obstruction `00`, whose factorization `0`,
`0` the scan does not take. -/
theorem vacuous_obstruction :
    vacuous.Word [n0] ∧ vacuous.Word ([n0] ++ [n0]) ∧
      vacuous.InStar ([n0] ++ []) ∧ ¬ vacuous.NoOverlap ∧
      ¬ vacuous.ScanExact ∧ vacuous.Factors [[n0], [n0]] ∧ ¬ vacuous.IsScan [[n0], [n0]] := by
  have h1 : vacuous.Word [n0] := by decide
  have h2 : vacuous.Word ([n0] ++ [n0]) := by decide
  have h3 : vacuous.InStar ([n0] ++ []) :=
    ⟨[[n0]], (by decide : ∀ f ∈ [[n0]], vacuous.Word f), rfl⟩
  have hno := not_noOverlap_of h1 (by simp) h2 h3
  exact ⟨h1, h2, h3, hno, fun h ↦ hno h.noOverlap, (by decide : ∀ f ∈ [[n0], [n0]], vacuous.Word f),
    not_isScan_of_overlap (r := [n0]) (z := []) h1 (by simp) h2 rfl⟩

/-- A literal instance of the comment obstruction: with `a` for the slash and `b` for the tab, the
set `{aa, aab, b}` has a comment opener, a comment through the tab, and the tab as a word. -/
theorem comment_instance :
    (trie [[a, a], [a, a, b], [b]]).Word [a, a] ∧ (trie [[a, a], [a, a, b], [b]]).Word [a, a, b] ∧
      (trie [[a, a], [a, a, b], [b]]).Factors [[b]] ∧ [[b]].flatten = [b] ++ [] :=
  ⟨by decide, by decide, (by decide : ∀ f ∈ [[b]], (trie [[a, a], [a, a, b], [b]]).Word f), rfl⟩

/-! ### Theorem 11: the missed windows of the examples, and two globally complete sets -/

/-- Over `{a, ab, b}` the window `ab` at origin 0 is missed, no shorter window is, the input `ab` is
completely tokenizable, and its factorization `a`, `b` covers the last byte from origin 1. -/
theorem strictOne_missed :
    strictOne.Missed [a, b] 0 ∧
      (∀ W o, strictOne.Missed W o → 2 ≤ W.length) ∧ strictOne.Complete [a, b] ∧
      strictOne.Factors [[a], [b]] ∧
        [[a], [b]].flatten = [] ++ [a, b] ++ [] ∧ FactorAt [[a], [b]] 1 1 :=
  ⟨⟨strictOne_witnessed, fun h ↦ strictOne_refused ⟨0, h⟩⟩, fun _ _ h ↦ h.two_le, by decide,
    (by decide : ∀ f ∈ [[a], [b]], strictOne.Word f), rfl,
      ⟨[[a]], [b], [], rfl, rfl, by decide, by decide⟩⟩

/-- Over `{a, ab, bb}` the window `ab` at origin 0 is missed, no shorter window is, the input `ab`
is completely tokenizable, and the factorization `a`, `bb` of `abb` covers the window's last byte
from origin 1. -/
theorem suffixOne_missed :
    suffixOne.Missed [a, b] 0 ∧
      (∀ W o, suffixOne.Missed W o → 2 ≤ W.length) ∧ suffixOne.Complete [a, b] ∧
      suffixOne.Factors [[a], [b, b]] ∧
        [[a], [b, b]].flatten = [] ++ [a, b] ++ [b] ∧ FactorAt [[a], [b, b]] 1 1 :=
  ⟨⟨suffixOne_witnessed, fun h ↦ suffixOne_refused ⟨0, h⟩⟩, fun _ _ h ↦ h.two_le, by decide,
    suffixOne_factorization.1, suffixOne_factorization.2.1, suffixOne_factorization.2.2.1⟩

/-- The model is globally complete over `{a}`, where the window `a` is a witnessed certificate. -/
theorem single_globallyComplete : single.GloballyComplete ∧ single.Witnessed [a] 0 := by
  have hp : single.PrefixCode := by
    intro f g hf hg _
    have hf' := (trie_word.1 hf).2
    have hg' := (trie_word.1 hg).2
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf' hg'
    rw [hf', hg']
  exact ⟨(scanExact_iff_noOverlap.2 hp.noOverlap).globallyComplete,
    ModelCertifies.certifiedWindow (by decide), [], [], by decide⟩

/-- The model is globally complete over `{a, ab}`, where the window `a` is a witnessed certificate.
-/
theorem exactOne_globallyComplete : exactOne.GloballyComplete ∧ exactOne.Witnessed [a] 0 :=
  ⟨(scanExact_iff_noOverlap.2 exactOne_noOverlap).globallyComplete,
    ModelCertifies.certifiedWindow (by decide), [], [], by decide⟩

/-- The model is not globally complete over `{a, ab, b}`. -/
theorem strictOne_not_globallyComplete : ¬ strictOne.GloballyComplete :=
  fun h ↦ strictOne_missed.1.2 (h _ _ strictOne_missed.1.1)

/-! ### Table 4: the negative row `a⁺` -/

/-- Every transition of the automaton of `a⁺` reads `a` and leads to `q₁`. -/
theorem plus_step {q q' : Q} {s : Sym} (h : plus.step q s = some q') : s = a ∧ q' = .q1 := by
  cases q <;> cases s <;> first | exact ⟨rfl, (Option.some.inj h).symm⟩ | cases h

/-- A window whose cloud is non-empty over `a⁺` is a run of `a`. -/
theorem plus_window {W : List Sym} (h : (plus.cloud W).Nonempty) :
    W = List.replicate W.length a := by
  induction W using List.reverseRecOn with
  | nil => rfl
  | append_singleton W s ih =>
    have hW := ih (cloud_nonempty_of_append h)
    obtain ⟨⟨q', ω⟩, hp⟩ := h
    rw [cloud_snoc] at hp
    have hc : s = a := by
      rcases hp with ⟨q, -, -, hs, -⟩ | ⟨-, hs, -⟩
      · exact (plus_step hs).1
      · exact (plus_step hs).1
    rw [hc, List.length_append, List.length_singleton, List.replicate_succ', ← hW]

/-- The negative row of Table 4: over `a⁺` the model certifies no window. Every non-empty cloud of a
non-empty window holds the accepting state with `before`. -/
theorem plus_no_certificate (W : List Sym) (o : ℕ) : ¬ plus.ModelCertifies W o := by
  rintro ⟨hne, ho, hall⟩
  have hW := plus_window hne
  have hmem : (Q.q1, none) ∈ plus.cloud W := by
    rw [hW]
    exact mem_cloud_none.2 ⟨.q1, plus_live_q1, plus_liveRun_q1 _, fun _ h ↦ nomatch h⟩
  exact nomatch hall _ hmem

/-- The automaton of `a*`: one accepting state that loops on `a`. -/
def aStar : Automaton Sym Unit ℕ where
  init := ()
  step
    | _, a => some ()
    | _, _ => none
  accept _ := some 1

/-- A defined run of the automaton of `a⁺` reads only `a`. -/
theorem plus_run {q q' : Q} {f : List Sym} (h : plus.run q f = some q') : ∀ s ∈ f, s = a := by
  induction f generalizing q with
  | nil => simp
  | cons s f ih =>
    obtain ⟨r, hr, hrun⟩ := (run_cons_eq_some _).1 h
    intro d hd
    rcases List.mem_cons.1 hd with rfl | hd
    · exact (plus_step hr).1
    · exact ih hrun d hd

/-- The words of the automaton of `a⁺` are the non-empty words all of whose symbols are `a`. -/
theorem plus_word {f : List Sym} : plus.Word f ↔ f ≠ [] ∧ ∀ s ∈ f, s = a := by
  constructor
  · rintro ⟨hf, q, hrun, -⟩
    exact ⟨hf, plus_run hrun⟩
  · rintro ⟨hf, hall⟩
    have hrep : f = List.replicate f.length a := List.eq_replicate_iff.2 ⟨rfl, hall⟩
    obtain ⟨n, hn⟩ : ∃ n, f.length = n + 1 :=
      ⟨f.length - 1, by have := List.length_pos_iff.2 hf; omega⟩
    refine ⟨hf, .q1, ?_, 1, rfl⟩
    rw [hrep, hn, List.replicate_succ, run_cons_eq_some]
    exact ⟨.q1, rfl, (plus_liveRun_q1 n).run⟩

/-- The words of the automaton of `a*` are the non-empty words all of whose symbols are `a`. -/
theorem aStar_word {f : List Sym} : aStar.Word f ↔ f ≠ [] ∧ ∀ s ∈ f, s = a := by
  have hrun : ∀ f : List Sym, aStar.run () f = some () ↔ ∀ s ∈ f, s = a := by
    intro f
    induction f with
    | nil => simp
    | cons s f ih =>
      rw [run_cons_eq_some]
      constructor
      · rintro ⟨r, hr, hrun⟩
        have hc : s = a := by
          cases s <;> first | rfl | cases hr
        intro d hd
        rcases List.mem_cons.1 hd with rfl | hd
        · exact hc
        · exact ih.1 hrun d hd
      · intro h
        obtain rfl := h s (by simp)
        exact ⟨(), rfl, ih.2 fun d hd ↦ h d (by simp [hd])⟩
  constructor
  · rintro ⟨hf, ⟨⟩, hr, -⟩
    exact ⟨hf, (hrun f).1 hr⟩
  · rintro ⟨hf, hall⟩
    exact ⟨hf, (), (hrun f).2 hall, 1, rfl⟩

/-- The set `a*`, read through its positive-width equivalent, has the token language of `a⁺`, so the
model certifies no window over it either. -/
theorem aStar_no_certificate (W : List Sym) (o : ℕ) : ¬ aStar.unroll.ModelCertifies W o := fun h ↦
  plus_no_certificate W o
    ((modelCertifies_congr fun _ ↦
      (unroll_word (A := aStar)).trans (aStar_word.trans plus_word.symm)).1 h)

/-- Under Definition 1 the row is negative as well: a window that occurs over `a⁺` is a run of `a`,
scanned as one token wherever it lies, so no pair is a witnessed certified split window, and a
certified split window occurs in no completely tokenizable input. -/
theorem plus_not_witnessed (W : List Sym) (o : ℕ) : ¬ plus.Witnessed W o :=
  unary_not_witnessed (fun _ ↦ plus_word) W o

/-- The same over `a*`, read through its positive-width equivalent. -/
theorem aStar_not_witnessed (W : List Sym) (o : ℕ) : ¬ aStar.unroll.Witnessed W o :=
  unary_not_witnessed (fun _ ↦ (unroll_word (A := aStar)).trans aStar_word) W o

/-! ### Section 13: certified windows and reset words -/

/-- The token set `{a, b}`. -/
abbrev letters : Automaton Sym (List Sym) (List Sym) := trie [[a], [b]]

/-- Over `{a, b}` the window `ab` is certified at origin 1, and it occurs, while no state has a run
over `ab`: the action of `ab` on the automaton is empty. -/
theorem letters_not_reset :
    letters.ModelCertifies [a, b] 1 ∧ letters.Occurs [a, b] ∧ ∀ q, letters.run q [a, b] = none := by
  refine ⟨by decide, ⟨[], [], by decide⟩, fun q ↦ ?_⟩
  by_contra h
  obtain ⟨q', hq'⟩ := Option.ne_none_iff_exists'.1 h
  obtain ⟨-, h | h⟩ := trie_run.1 hq'
  · cases h
  · obtain ⟨w, hw, hpre⟩ := mem_prefixes.1 h
    have hlen := hpre.length_le
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hw
    rcases hw with rfl | rfl <;> simp at hlen

/-- The automaton of `b*a`: `q₀` loops on `b` and moves to the accepting `q₁` on `a`. -/
def bStarA : Automaton Sym Q2 ℕ where
  init := .q0
  step
    | .q0, b => some .q0
    | .q0, a => some .q1
    | _, _ => none
  accept
    | .q1 => some 1
    | _ => none

/-- Over `b*a` the letter `b` acts with rank one on the live states, every live `b`-transition
ending in `q₀`, while `q₀` is re-entrant and `b` occurs inside the token `bba`; the model does not
certify `b`, and `b` is not a certified split window. -/
theorem bStarA_rank_one :
    (∃ q q', bStarA.Live q ∧ bStarA.step q b = some q' ∧ bStarA.Live q') ∧
      (∀ q q', bStarA.Live q → bStarA.step q b = some q' → q' = bStarA.init) ∧ bStarA.ReEntrant ∧
      bStarA.Complete [b, b, a] ∧ bStarA.Covers [b, b, a] 0 1 ∧ ¬ bStarA.ModelCertifies [b] 0 ∧
      ¬ bStarA.CertifiedWindow [b] 0 := by
  have hl : bStarA.Live .q0 := live_of_runs [] [a] (by decide) (by decide)
  have hre : bStarA.ReEntrant := ⟨[b], by simp, .q0, rfl, hl, rfl⟩
  have hc : bStarA.Complete [b, b, a] := by decide
  have hn : ¬ bStarA.ModelCertifies [b] 0 := fun h ↦ (modelCertifies_singleton.1 h).2.2 hre
  refine ⟨⟨.q0, .q0, hl, rfl, hl⟩, ?_, hre, hc, by decide, hn,
    not_certifiedWindow_of_refused ⟨[], [b, a], hc⟩ hn⟩
  intro q q' _ hs
  cases q
  · exact (Option.some.inj hs).symm
  · cases hs

end Examples

end SplitWindows
