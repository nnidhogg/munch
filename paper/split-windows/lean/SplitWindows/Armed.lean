module

public import SplitWindows.Examples
public import SplitWindows.MarkedGraph
public import SplitWindows.Scan

/-!
# The armed-run automaton

Section 9.3: the armed-run automaton, a recognizer of the completely tokenizable inputs that marks
their token boundaries, and Lemma 6 (Factors).

The automaton is the marked graph `A.armed`. A state is a pair `(c, S)`: the current component `c`
is a state of the token being read or the fresh boundary `⊥` (`none`), and `S` is the set of armed
states, the states of the tokens committed so far, run onward. The transition rule, over the live
part `(Q⁺, δ⁺)` of the token automaton, is this. From `(c, S)` on the byte `b`:

* every armed state moves by `δ⁺`: the new armed set is `S' = δ⁺(S, b)`, so an armed state whose run
  leaves `Q⁺` is dropped, and the move is forbidden when `S'` holds an accepting state (an armed run
  accepts again);
* the current component moves to `q' = δ⁺(c, b)`, read from `q₀` when `c = ⊥`, and the move is
  forbidden when that is undefined; the edge is marked exactly when `c = ⊥`, that is, when a token
  begins just before `b`;
* the successor is `(q', S')`, the token continues, or, when `q'` accepts, `(⊥, S' ∪ {q'})`, the
  token is committed and its state armed.

The initial state is `(⊥, ∅)` and the final states are the `(⊥, S)`. There is one edge per byte and
no silent move.

The main theorem, `armed_accepts_iff`, says that an accepting path spells `x` with the marks `ms`
exactly when `x` is completely tokenizable and `ms` marks the token starts of its scan, so the
accepted words are the completely tokenizable inputs and the marks of an accepting path are
determined by its word. Every state an edge enters lies in `A.armedStates`, the `(n + 1) 2 ^ n`
pairs of a live state or `⊥` with a set of live states. Lemma 6 is `armed_fact_acceptsWord_iff`, and
`armed_spelled_iff` and `armed_spelled_ends_iff` give it with the marks and with the current
components at the two ends of the path.
-/

@[expose] public section

namespace SplitPoints

universe u v w

/-- The states of the armed-run automaton: a current token state or the fresh boundary `none`,
together with the set of armed states. -/
abbrev ArmedState (σ : Type v) : Type v := Option σ × Set σ

namespace Automaton

open MarkedGraph

variable {α : Type u} {σ : Type v} {τ : Type w} (A : Automaton α σ τ)

/-! ### Segmentations -/

variable {A} in
/-- No accepted prefix of `f r` is longer than `f` exactly when `f` extends within `f r` to no
longer accepted word. -/
theorem forall_match_le_iff {f r : List α} :
    (∀ m t, A.Match (f ++ r) m t → m ≤ f.length) ↔ ∀ g, g ≠ [] → g <+: r → ¬ A.Word (f ++ g) := by
  constructor
  · rintro h g hg ⟨r', rfl⟩ ⟨-, q, hrun, t, hacc⟩
    have hm : A.Match (f ++ (g ++ r')) (f.length + g.length) t :=
      ⟨by have := List.length_pos_iff.2 hg; omega, by simp, q,
        by rwa [← List.append_assoc, ← List.length_append, List.take_left], hacc⟩
    have := h _ _ hm
    have := List.length_pos_iff.2 hg
    omega
  · intro h m t hm
    by_contra hlt
    obtain ⟨-, hle, q, hrun, hacc⟩ := hm
    rw [List.length_append] at hle
    have htake : (f ++ r).take m = f ++ r.take (m - f.length) := by
      rw [List.take_append, List.take_of_length_le (by omega)]
    have hne : r.take (m - f.length) ≠ [] := by
      rw [← List.length_pos_iff, List.length_take]
      omega
    exact h _ hne (List.take_prefix _ _)
      ⟨List.append_ne_nil_of_right_ne_nil f hne, q, htake ▸ hrun, t, hacc⟩

variable {A} in
/-- A factorization is greedy exactly when its factors are words of `X` and no factor extends,
within the rest of the input from its start on, to a longer word of `X`. -/
theorem greedy_iff_forall {fs : List (List α)} :
    A.Greedy fs ↔ (∀ f ∈ fs, A.Word f) ∧
      ∀ k f, fs[k]? = some f → ∀ g,
        g ≠ [] → f ++ g <+: (fs.drop k).flatten → ¬ A.Word (f ++ g) := by
  induction fs with
  | nil => simp
  | cons f fs ih =>
    rw [greedy_cons, ih, forall_match_le_iff]
    constructor
    · rintro ⟨hf, hext, hall, hrest⟩
      refine ⟨fun f' hf' ↦ ?_, fun k f' hk g hg hpre ↦ ?_⟩
      · rcases List.mem_cons.1 hf' with rfl | hf'
        · exact hf
        · exact hall f' hf'
      · cases k with
        | zero =>
          obtain rfl : f = f' := by simpa using hk
          exact hext g hg ((List.prefix_append_right_inj f).1 (by simpa using hpre))
        | succ k => exact hrest k f' (by simpa using hk) g hg (by simpa using hpre)
    · rintro ⟨hall, hrest⟩
      refine ⟨hall f List.mem_cons_self, fun g hg hpre ↦ ?_, fun f' hf' ↦
        hall f' (List.mem_cons_of_mem _ hf'),
        fun k f' hk g hg hpre ↦ hrest (k + 1) f' (by simpa using hk) g hg (by simpa using hpre)⟩
      exact hrest 0 f rfl g hg (by simpa using (List.prefix_append_right_inj f).2 hpre)

variable {A} in
/-- The sentence of Section 9.3: an input is completely tokenizable exactly when it segments into
accepted words such that no committed word extends, within the input, to a longer accepted word from
the same start. -/
theorem complete_iff_exists_segmentation {x : List α} :
    A.Complete x ↔ ∃ fs : List (List α), fs.flatten = x ∧ (∀ f ∈ fs, A.Word f) ∧
      ∀ k f, fs[k]? = some f → ∀ g,
        g ≠ [] → f ++ g <+: (fs.drop k).flatten → ¬ A.Word (f ++ g) := by
  rw [complete_iff_exists_greedy]
  constructor
  · rintro ⟨fs, hfs, hflat⟩
    exact ⟨fs, hflat, greedy_iff_forall.1 hfs⟩
  · rintro ⟨fs, hflat, hfs⟩
    exact ⟨fs, greedy_iff_forall.2 hfs, hflat⟩

/-! ### The marks of an input -/

/-- The marks of the `k` bytes of `x` from offset `t` on: a byte is marked when a token boundary of
the scan of `x` lies just before it. -/
def startsAt (x : List α) (t k : ℕ) : List Bool :=
  (List.range k).map fun g ↦ decide (A.Boundary x (t + g))

/-- The marks of an input: a byte is marked when a token of the scan begins at it. -/
def starts (x : List α) : List Bool := A.startsAt x 0 x.length

variable {A}

/-- The marks of the `k` bytes of `x` from offset `t` on form a list of length `k`. -/
@[simp] theorem length_startsAt (x : List α) (t k : ℕ) : (A.startsAt x t k).length = k := by
  simp [startsAt]

/-- The marks of an input are as long as the input. -/
@[simp] theorem length_starts (x : List α) : (A.starts x).length = x.length := length_startsAt x 0 _

/-- The mark at index `g` of the `k` bytes from offset `t` on records whether a token boundary lies
at `t + g` when `g < k`, and is absent otherwise. -/
theorem getElem?_startsAt (x : List α) (t k g : ℕ) :
    (A.startsAt x t k)[g]? = if g < k then some (decide (A.Boundary x (t + g))) else none := by
  by_cases hg : g < k
  · simp [startsAt, hg]
  · simp [startsAt, hg]

/-- A list of marks is the marks of a range of an input exactly when it has the length of the range
and marks the token boundaries in it. -/
theorem eq_startsAt_iff {x : List α} {t k : ℕ} {ms : List Bool} :
    ms = A.startsAt x t k ↔
      ms.length = k ∧ ∀ g, g < k → (ms[g]? = some true ↔ A.Boundary x (t + g)) := by
  constructor
  · rintro rfl
    refine ⟨length_startsAt x t k, fun g hg ↦ ?_⟩
    rw [getElem?_startsAt]
    simp [hg]
  · rintro ⟨hlen, h⟩
    refine List.ext_getElem? fun g ↦ ?_
    rw [getElem?_startsAt]
    by_cases hg : g < k
    · simp only [hg, ↓reduceIte]
      obtain ⟨m, hm⟩ : ∃ m, ms[g]? = some m := ⟨ms[g]'(hlen ▸ hg), List.getElem?_eq_getElem _⟩
      have := h g hg
      rw [hm] at this ⊢
      cases m <;> simp_all
    · simp only [hg, ↓reduceIte]
      exact List.getElem?_eq_none (by omega)

/-- The marks of a range inside a longer range. -/
theorem take_drop_startsAt (x : List α) {t k n : ℕ} (h : t + k ≤ n) :
    ((A.startsAt x 0 n).drop t).take k = A.startsAt x t k := by
  refine List.ext_getElem? fun g ↦ ?_
  rw [List.getElem?_take, List.getElem?_drop, getElem?_startsAt, getElem?_startsAt]
  by_cases hg : g < k
  · simp [hg, show t + g < n by omega]
  · simp [hg]

/-- In a completely tokenizable input, the marks of a non-empty range have origin `o` exactly when
the token that covers the last byte of the range begins `o` bytes into it. -/
theorem hasOrigin_startsAt_iff {x : List α} (hx : A.Complete x) {t k o : ℕ} (hk : 0 < k)
    (hle : t + k ≤ x.length) :
    HasOrigin (A.startsAt x t k) o ↔ A.Covers x (t + o) (t + k - 1) := by
  have hcon : A.con x = x.length := hx
  have hget : ∀ j, (A.startsAt x t k)[j]? = some true ↔ j < k ∧ A.Boundary x (t + j) := by
    intro j
    rw [getElem?_startsAt]
    by_cases hj : j < k
    · simp [hj]
    · simp [hj]
  rw [HasOrigin, covers_iff, hget]
  constructor
  · rintro ⟨⟨ho, hb⟩, hno⟩
    refine ⟨hb, by omega, by omega, fun i hi hip hbi ↦
      hno (i - t) (by omega) ((hget _).2 ⟨by omega, ?_⟩)⟩
    rwa [show t + (i - t) = i by omega]
  · rintro ⟨hb, hle', -, hno⟩
    exact ⟨⟨by omega, hb⟩, fun j hj hget' ↦
      hno (t + j) (by omega) (by have := ((hget j).1 hget').1; omega)
      ((hget j).1 hget').2⟩

/-! ### Armed runs -/

variable (A)

/-- The armed states after `w`: the states the live runs from the states of `S` reach on `w`. An
armed state whose run leaves the live states is dropped. -/
def armedRun (S : Set σ) (w : List α) : Set σ := {a' | ∃ a ∈ S, A.LiveRun a w a'}

/-- No armed run accepts again: no state of `S` reaches an accepting state by a live run on a
non-empty prefix of `w`. -/
def Quiet (S : Set σ) (w : List α) : Prop :=
  ∀ g, g ≠ [] → g <+: w → ∀ a' ∈ A.armedRun S g, ¬ A.Accepting a'

variable {A}

/-- The armed states after the empty word are the states of `S`. -/
@[simp] theorem armedRun_nil (S : Set σ) : A.armedRun S [] = S := by
  ext a'
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ha
  · exact fun ha ↦ ⟨a', ha, rfl⟩

/-- The armed states after `u v` are the armed states after `v` from the armed states after `u`. -/
theorem armedRun_append (S : Set σ) (u v : List α) :
    A.armedRun S (u ++ v) = A.armedRun (A.armedRun S u) v := by
  ext a'
  constructor
  · rintro ⟨a, ha, h⟩
    obtain ⟨r, hr, hrv⟩ := liveRun_append_iff.1 h
    exact ⟨r, ⟨a, ha, hr⟩, hrv⟩
  · rintro ⟨r, ⟨a, ha, hr⟩, hrv⟩
    exact ⟨a, ha, liveRun_append_iff.2 ⟨r, hr, hrv⟩⟩

/-- The armed states after `b :: w` are the armed states after `w` from the armed states after
`[b]`. -/
theorem armedRun_cons (S : Set σ) (b : α) (w : List α) :
    A.armedRun S (b :: w) = A.armedRun (A.armedRun S [b]) w :=
  armedRun_append S [b] w

/-- One step of the armed set: the live successors of its states. -/
theorem mem_armedRun_singleton {S : Set σ} {b : α} {a' : σ} :
    a' ∈ A.armedRun S [b] ↔ A.Live a' ∧ ∃ a ∈ S, A.step a b = some a' := by
  constructor
  · rintro ⟨a, ha, h⟩
    obtain ⟨hstep, hlive⟩ := liveRun_singleton.1 h
    exact ⟨hlive, a, ha, hstep⟩
  · rintro ⟨hlive, a, ha, hstep⟩
    exact ⟨a, ha, liveRun_singleton.2 ⟨hstep, hlive⟩⟩

/-- The armed states after one symbol `b` are the live successors on `b` of the states of `S`. -/
theorem armedRun_singleton (S : Set σ) (b : α) :
    A.armedRun S [b] = {a' | A.Live a' ∧ ∃ a ∈ S, A.step a b = some a'} :=
  Set.ext fun _ ↦ mem_armedRun_singleton

/-- The armed states grow with the start set: for `S ⊆ T`, those from `S` after `w` are among those
from `T`. -/
theorem armedRun_mono {S T : Set σ} (h : S ⊆ T) (w : List α) : A.armedRun S w ⊆ A.armedRun T w :=
  fun _ ⟨a, ha, hr⟩ ↦ ⟨a, h ha, hr⟩

/-- From the empty set no state is armed after any word. -/
@[simp] theorem armedRun_empty (w : List α) : A.armedRun (∅ : Set σ) w = ∅ := by
  ext a'
  simp [armedRun]

/-- The armed states after a non-empty word are live. -/
theorem live_of_mem_armedRun {S : Set σ} {w : List α} {a' : σ} (h : a' ∈ A.armedRun S w)
    (hw : w ≠ []) :
    A.Live a' := by
  obtain ⟨a, -, hr⟩ := h
  exact hr.live_of_ne_nil hw

/-- Armed runs are quiet on the empty word. -/
theorem quiet_nil (S : Set σ) : A.Quiet S [] :=
  fun _ hg hpre ↦ absurd (List.prefix_nil.1 hpre) hg

/-- Armed runs from the empty set are quiet on every word. -/
theorem quiet_empty (w : List α) : A.Quiet (∅ : Set σ) w := by
  intro _ _ _ a' ha'
  simp at ha'

/-- Quietness passes to subsets: if the armed runs from `T` are quiet on `w`, so are those from any
`S ⊆ T`. -/
theorem Quiet.mono {S T : Set σ} {w : List α} (h : A.Quiet T w) (hST : S ⊆ T) : A.Quiet S w :=
  fun g hg hpre a' ha' ↦ h g hg hpre a' (armedRun_mono hST g ha')

/-- The armed runs from `S ∪ T` are quiet on `w` exactly when those from `S` and those from `T` both
are. -/
theorem quiet_union {S T : Set σ} {w : List α} : A.Quiet (S ∪ T) w ↔ A.Quiet S w ∧ A.Quiet T w := by
  constructor
  · exact fun h ↦ ⟨h.mono Set.subset_union_left, h.mono Set.subset_union_right⟩
  · rintro ⟨hS, hT⟩ g hg hpre a' ⟨a, ha | ha, hr⟩
    · exact hS g hg hpre a' ⟨a, ha, hr⟩
    · exact hT g hg hpre a' ⟨a, ha, hr⟩

/-- The armed runs from `S` are quiet on `b :: w` exactly when no armed state after `[b]` is
accepting and the armed runs from those states are quiet on `w`. -/
theorem quiet_cons {S : Set σ} {b : α} {w : List α} :
    A.Quiet S (b :: w) ↔
      (∀ a' ∈ A.armedRun S [b], ¬ A.Accepting a') ∧ A.Quiet (A.armedRun S [b]) w := by
  constructor
  · intro h
    refine ⟨h [b] (List.cons_ne_nil _ _) ⟨w, rfl⟩, fun g hg hpre a' ha' ↦ ?_⟩
    rw [← armedRun_cons] at ha'
    exact h (b :: g) (List.cons_ne_nil _ _) (List.cons_prefix_cons.2 ⟨rfl, hpre⟩) a' ha'
  · rintro ⟨h₁, h₂⟩ g hg hpre a' ha'
    rcases List.prefix_cons_iff.1 hpre with rfl | ⟨g', rfl, hg'⟩
    · exact absurd rfl hg
    · by_cases hnil : g' = []
      · subst hnil
        exact h₁ a' ha'
      · rw [armedRun_cons] at ha'
        exact h₂ g' hnil hg' a' ha'

/-- Armed runs stay quiet on `u v` exactly when they stay quiet on `u` and, run onward, on `v`. -/
theorem quiet_append {S : Set σ} {u v : List α} :
    A.Quiet S (u ++ v) ↔ A.Quiet S u ∧ A.Quiet (A.armedRun S u) v := by
  induction u generalizing S with
  | nil => simp [quiet_nil]
  | cons b u ih => rw [List.cons_append, quiet_cons, quiet_cons, ih, armedRun_cons S b u, and_assoc]

/-- The armed run of a committed word stays quiet on the rest of the input exactly when the word
extends within the input to no longer accepted word. -/
theorem quiet_singleton_iff {f r : List α} {q : σ} (hf : f ≠ []) (hrun : A.run A.init f = some q) :
    A.Quiet {q} r ↔ ∀ m t, A.Match (f ++ r) m t → m ≤ f.length := by
  rw [forall_match_le_iff]
  have hreach : A.Reachable q := ⟨f, hrun⟩
  constructor
  · rintro h g hg hpre ⟨-, qa, hqa, hacc⟩
    obtain ⟨q', hq', hg'⟩ := A.run_append_eq_some.1 hqa
    rw [hrun] at hq'
    cases hq'
    exact h g hg hpre qa ⟨q, rfl, liveRun_of_run hreach hg' hacc.coAcc⟩ hacc
  · rintro h g hg hpre a' ⟨a, rfl, hr⟩ hacc
    exact h g hg hpre ⟨by simp [hf], a', A.run_append_eq_some.2 ⟨a, hrun, hr.run⟩, hacc⟩

/-! ### The automaton -/

variable (A)

/-- The armed-run automaton as a marked graph. From `(c, S)` on `b` the armed set becomes
`S' = δ⁺(S, b)`, which must hold no accepting state; the current component, read from `q₀` at the
fresh boundary, moves by `δ⁺` to `q'`; the edge is marked exactly when it leaves the fresh boundary;
and the successor is `(q', S')` or, when `q'` accepts, `(⊥, S' ∪ {q'})`. The initial state is
`(⊥, ∅)` and the final states are the `(⊥, S)`. -/
def armed : MarkedGraph α Bool (ArmedState σ) where
  Edge s b m t :=
    (∀ a' ∈ A.armedRun s.2 [b], ¬ A.Accepting a') ∧
      ∃ q', A.step (s.1.getD A.init) b = some q' ∧ A.Live q' ∧ m = s.1.isNone ∧
        (t = (some q', A.armedRun s.2 [b]) ∨
          (A.Accepting q' ∧ t = (none, insert q' (A.armedRun s.2 [b]))))
  Init s := s = (none, ∅)
  Final s := s.1 = none

variable {A}

/-- The transition rule, written out. -/
theorem armed_edge_iff {c : Option σ} {S : Set σ} {b : α} {m : Bool} {t : ArmedState σ} :
    A.armed.Edge (c, S) b m t ↔
      (∀ a', A.Live a' → (∃ a ∈ S, A.step a b = some a') → ¬ A.Accepting a') ∧
        ∃ q', A.step (c.getD A.init) b = some q' ∧ A.Live q' ∧ m = c.isNone ∧
          (t = (some q', {a' | A.Live a' ∧ ∃ a ∈ S, A.step a b = some a'}) ∨
            (A.Accepting q' ∧
              t = (none, insert q' {a' | A.Live a' ∧ ∃ a ∈ S, A.step a b = some a'}))) := by
  change (∀ a' ∈ A.armedRun S [b], ¬ A.Accepting a') ∧ _ ↔ _
  rw [armedRun_singleton]
  exact and_congr_left fun _ ↦ ⟨fun h a' h₁ h₂ ↦ h a' ⟨h₁, h₂⟩, fun h a' ha' ↦ h a' ha'.1 ha'.2⟩

/-- A token read in one go: from `(c, S)`, a live run of the current component on a non-empty word
to an accepting state, with the armed runs quiet, is a path that is marked at its first byte exactly
when it leaves the fresh boundary, is unmarked after it, and ends at the fresh boundary with the
word's state armed. -/
theorem armed_path_token {c : Option σ} {S : Set σ} {b : α} {g : List α} {q₁ : σ}
    (hrun : A.LiveRun (c.getD A.init) (b :: g) q₁) (hacc : A.Accepting q₁)
    (hq : A.Quiet S (b :: g)) :
    A.armed.Path (c, S) (b :: g) (c.isNone :: List.replicate g.length false)
      (none, insert q₁ (A.armedRun S (b :: g))) := by
  induction g generalizing c S b with
  | nil =>
    obtain ⟨hstep, hlive⟩ := liveRun_singleton.1 hrun
    exact ⟨_, ⟨(quiet_cons.1 hq).1, q₁, hstep, hlive, rfl, Or.inr ⟨hacc, rfl⟩⟩, rfl⟩
  | cons b' g ih =>
    obtain ⟨r, hstep, hlive, hrest⟩ := hrun
    obtain ⟨hq₁, hq₂⟩ := quiet_cons.1 hq
    refine ⟨(some r, A.armedRun S [b]), ⟨hq₁, r, hstep, hlive, rfl, Or.inl rfl⟩, ?_⟩
    have := ih (c := some r) (S := A.armedRun S [b]) hrest hq₂
    rwa [← armedRun_cons] at this

/-- A path to the fresh boundary reads a token first: it is marked at its first byte exactly when it
leaves the fresh boundary, and for some `n` its first `n + 1` bytes are a live run of the current
component to an accepting state, with the armed runs quiet and the bytes after the first unmarked,
after which the path goes on from the fresh boundary with that state armed. -/
theorem armed_path_cons {c : Option σ} {S S' : Set σ} {b : α} {w : List α} {m : Bool}
    {ms : List Bool} (h : A.armed.Path (c, S) (b :: w) (m :: ms) (none, S')) :
    m = c.isNone ∧ ∃ n q₁, n ≤ w.length ∧
      A.LiveRun (c.getD A.init) (b :: w.take n) q₁ ∧ A.Accepting q₁ ∧
      A.Quiet S (b :: w.take n) ∧ ms.take n = List.replicate n false ∧
      A.armed.Path (none, insert q₁ (A.armedRun S (b :: w.take n)))
        (w.drop n) (ms.drop n) (none, S') := by
  induction w generalizing c S b m ms with
  | nil =>
    obtain ⟨r, ⟨hq, q', hstep, hlive, hm, hcase⟩, hr⟩ := h
    obtain ⟨rfl, rfl⟩ := path_nil_iff.1 hr
    rcases hcase with hcase | ⟨hacc, hcase⟩
    · exact absurd (congrArg Prod.fst hcase) (by simp)
    · refine ⟨hm, 0, q', Nat.le_refl _, liveRun_singleton.2 ⟨hstep, hlive⟩, hacc,
        quiet_cons.2 ⟨hq, quiet_nil _⟩,
        rfl, ?_⟩
      rw [hcase]
      rfl
  | cons b' w ih =>
    obtain ⟨r, ⟨hq, q', hstep, hlive, hm, hcase⟩, hr⟩ := h
    rcases hcase with rfl | ⟨hacc, rfl⟩
    · obtain ⟨m', ms', rfl⟩ : ∃ m' ms', ms = m' :: ms' := by
        cases ms with
        | nil => exact hr.elim
        | cons m' ms' => exact ⟨m', ms', rfl⟩
      obtain ⟨hm', n, q₁, hn, hrun, hacc, hquiet, htake, hpath⟩ := ih hr
      refine ⟨hm, n + 1, q₁, by simpa using hn, ⟨q', hstep, hlive, hrun⟩, hacc,
        quiet_cons.2 ⟨hq, hquiet⟩, ?_, ?_⟩
      · rw [List.take_succ_cons, htake, hm']
        rfl
      · rw [List.take_succ_cons, armedRun_cons]
        exact hpath
    · exact ⟨hm, 0, q', Nat.zero_le _, liveRun_singleton.2 ⟨hstep, hlive⟩, hacc,
        quiet_cons.2 ⟨hq, quiet_nil _⟩,
        rfl, hr⟩

/-! ### Soundness and completeness, with marks -/

/-- Soundness: a path from the fresh boundary to the fresh boundary spells a completely tokenizable
word on which the armed runs it starts with stay quiet, and its marks are the token starts of the
word. -/
theorem armed_path_sound {S S' : Set σ} {w : List α} {ms : List Bool}
    (h : A.armed.Path (none, S) w ms (none, S')) :
    A.Complete w ∧ A.Quiet S w ∧ ms = A.starts w := by
  induction hn : w.length using Nat.strong_induction_on generalizing S w ms with
  | _ N ih =>
    cases w with
    | nil =>
      obtain ⟨rfl, -⟩ := path_nil_iff.1 h
      exact ⟨by simp [Complete, con], quiet_nil S, rfl⟩
    | cons b w =>
      obtain ⟨m, ms, rfl⟩ : ∃ m ms', ms = m :: ms' := by
        cases ms with
        | nil => exact h.elim
        | cons m ms' => exact ⟨m, ms', rfl⟩
      have hlen : ms.length = w.length := by simpa using h.length_eq
      obtain ⟨hm, n, q₁, hnle, hrun, ⟨t, hacc⟩, hquiet, htake, hpath⟩ := armed_path_cons h
      have hsplit : b :: w = (b :: w.take n) ++ w.drop n := by simp
      obtain ⟨hc, hq, hms⟩ :=
        ih (w.drop n).length (by rw [← hn, List.length_drop, List.length_cons]; omega) hpath rfl
      have hflen : (b :: w.take n).length = n + 1 := by simp [hnle]
      have hmax : ∀ m' t', A.Match (b :: w) m' t' → m' ≤ n + 1 := by
        rw [hsplit, ← hflen]
        exact (quiet_singleton_iff (List.cons_ne_nil _ _) hrun.run).1 (hq.mono (by simp))
      have hl : A.LongestMatch (b :: w) (n + 1) t :=
        ⟨⟨Nat.succ_pos n, by simp; omega, q₁, by simpa using hrun.run, hacc⟩, hmax⟩
      have hdrop : (b :: w).drop (n + 1) = w.drop n := rfl
      refine ⟨?_, ?_, ?_⟩
      · have h1 := con_of_longestMatch hl
        rw [hdrop] at h1
        have h2 : A.con (w.drop n) = (w.drop n).length := hc
        rw [Complete, h1, h2]
        simp
        omega
      · rw [hsplit]
        exact quiet_append.2 ⟨hquiet, hq.mono (Set.subset_insert _ _)⟩
      · rw [starts, eq_startsAt_iff]
        refine ⟨by simp [hlen], fun g hg ↦ ?_⟩
        rw [Nat.zero_add]
        cases g with
        | zero =>
          rw [hm]
          simpa using boundary_zero (A := A) (b :: w)
        | succ g =>
          rw [List.getElem?_cons_succ, boundary_iff_zero_or_drop hl, hdrop]
          rcases Nat.lt_or_ge g n with hgn | hgn
          · have hf : ms[g]? = some false := by
              have h1 : (ms.take n)[g]? = ms[g]? := by simp [hgn]
              rw [← h1, htake]
              simp [hgn]
            rw [hf]
            constructor
            · intro h
              cases h
            · rintro (h | ⟨h, -⟩) <;> omega
          · have h1 : ms[g]? = (ms.drop n)[g - n]? := by
              rw [List.getElem?_drop]
              congr 1
              omega
            have h2 := (eq_startsAt_iff.1 hms).2 (g - n) (by simp at hg ⊢; omega)
            rw [Nat.zero_add] at h2
            rw [h1, h2, show g + 1 - (n + 1) = g - n by omega]
            constructor
            · exact fun h ↦ Or.inr ⟨by omega, h⟩
            · rintro (h | ⟨-, h⟩)
              · omega
              · exact h

/-- Completeness: from the fresh boundary, a completely tokenizable word on which the armed runs
stay quiet is spelled by a path to the fresh boundary. -/
theorem armed_path_complete {S : Set σ} {w : List α} (hc : A.Complete w) (hq : A.Quiet S w) :
    ∃ S', A.armed.Path (none, S) w (A.starts w) (none, S') := by
  suffices h : ∃ ms S', A.armed.Path (none, S) w ms (none, S') by
    obtain ⟨ms, S', hp⟩ := h
    exact ⟨S', (armed_path_sound hp).2.2 ▸ hp⟩
  induction hn : w.length using Nat.strong_induction_on generalizing S w with
  | _ N ih =>
    rcases A.tok_cases w with ⟨hnil, -⟩ | ⟨n, t, hl, -⟩
    · have h0 : w = [] := by
        rw [Complete, con_of_tok_nil hnil] at hc
        exact List.length_eq_zero_iff.1 hc.symm
      subst h0
      exact ⟨[], S, rfl⟩
    · obtain ⟨hpos, hle, q₁, hrun, hacc⟩ := hl.1
      have hsplit : w.take n ++ w.drop n = w := List.take_append_drop n w
      have hflen : (w.take n).length = n := by rw [List.length_take, Nat.min_eq_left hle]
      obtain ⟨b, g, hbg⟩ : ∃ b g, w.take n = b :: g := by
        cases hf : w.take n with
        | nil =>
          rw [hf] at hflen
          simp at hflen
          omega
        | cons b g => exact ⟨b, g, rfl⟩
      rw [← hsplit] at hq
      obtain ⟨hq₁, hq₂⟩ := quiet_append.1 hq
      have hlive : A.LiveRun A.init (w.take n) q₁ :=
        liveRun_of_run A.reachable_init hrun (Accepting.coAcc ⟨t, hacc⟩)
      have htok := armed_path_token (c := none) (S := S) (b := b) (g := g)
        (q₁ := q₁) (hbg ▸ hlive) ⟨t, hacc⟩
        (hbg ▸ hq₁)
      rw [← hbg] at htok
      have hc' : A.Complete (w.drop n) := by
        have h1 := con_of_longestMatch hl
        have h2 := con_le_length (A := A) (w.drop n)
        rw [Complete] at hc ⊢
        rw [List.length_drop] at h2 ⊢
        omega
      have hq' : A.Quiet (insert q₁ (A.armedRun S (w.take n))) (w.drop n) := by
        rw [Set.insert_eq, quiet_union]
        refine ⟨(quiet_singleton_iff (by rw [hbg]; exact List.cons_ne_nil _ _) hrun).2 ?_, hq₂⟩
        rw [hsplit, hflen]
        exact hl.2
      obtain ⟨ms, S', hp⟩ := ih (w.drop n).length (by rw [List.length_drop]; omega) hc' hq' rfl
      exact ⟨_, S', hsplit ▸ htok.append hp⟩

/-- The paths from the fresh boundary to the fresh boundary: they spell the completely tokenizable
words on which the armed runs stay quiet, with the token starts marked. -/
theorem armed_path_iff {S : Set σ} {w : List α} {ms : List Bool} :
    (∃ S', A.armed.Path (none, S) w ms (none, S')) ↔
      A.Complete w ∧ A.Quiet S w ∧ ms = A.starts w := by
  constructor
  · rintro ⟨S', h⟩
    exact armed_path_sound h
  · rintro ⟨hc, hq, rfl⟩
    exact armed_path_complete hc hq

/-- The armed-run automaton accepts `x` with the marks `ms` exactly when `x` is completely
tokenizable and `ms` marks the bytes at which the tokens of its scan begin. -/
theorem armed_accepts_iff {x : List α} {ms : List Bool} :
    A.armed.Accepts x ms ↔ A.Complete x ∧ ms = A.starts x := by
  constructor
  · rintro ⟨s, ⟨c, S'⟩, hs, ht, h⟩
    obtain rfl : s = (none, ∅) := hs
    obtain rfl : c = none := ht
    exact ⟨(armed_path_sound h).1, (armed_path_sound h).2.2⟩
  · rintro ⟨hc, rfl⟩
    obtain ⟨S', h⟩ := armed_path_complete hc (quiet_empty x)
    exact ⟨(none, ∅), (none, S'), rfl, rfl, h⟩

/-- The armed-run automaton recognizes exactly the completely tokenizable inputs. -/
theorem armed_acceptsWord_iff {x : List α} : A.armed.AcceptsWord x ↔ A.Complete x :=
  ⟨fun ⟨_, h⟩ ↦ (armed_accepts_iff.1 h).1, fun h ↦ ⟨_, armed_accepts_iff.2 ⟨h, rfl⟩⟩⟩

/-- The marks of an accepting path are determined by the word it spells. -/
theorem armed_accepts_unique {x : List α} {ms ms' : List Bool} (h : A.armed.Accepts x ms)
    (h' : A.armed.Accepts x ms') : ms = ms' :=
  (armed_accepts_iff.1 h).2.trans (armed_accepts_iff.1 h').2.symm

/-- The marks of an accepting path, read byte by byte: the edge at offset `i` is marked exactly when
`i` is a token boundary, that is, when a token of the scan begins at `i`. -/
theorem armed_accepts_iff_forall {x : List α} {ms : List Bool} :
    A.armed.Accepts x ms ↔
      A.Complete x ∧ ms.length = x.length ∧ ∀ i, i < x.length →
        (ms[i]? = some true ↔ A.Boundary x i) := by
  rw [armed_accepts_iff, starts, eq_startsAt_iff]
  simp only [Nat.zero_add]

/-- Along an accepting path, the current component is the fresh boundary exactly at the token
boundaries: after a prefix `p` of the input `p q` the path is in a state `(⊥, S)` exactly when `|p|`
is a boundary of the scan. -/
theorem armed_boundary_state {i f r : ArmedState σ} {p q : List α} {mp mq : List Bool}
    (hi : A.armed.Init i) (hf : A.armed.Final f) (hp : A.armed.Path i p mp r)
    (hq : A.armed.Path r q mq f) :
    r.1 = none ↔ A.Boundary (p ++ q) p.length := by
  obtain ⟨hc, hms⟩ := armed_accepts_iff.1 ⟨i, f, hi, hf, hp.append hq⟩
  cases q with
  | nil =>
    obtain ⟨-, rfl⟩ := path_nil_iff.1 hq
    rw [List.append_nil] at hc ⊢
    exact ⟨fun _ ↦ (boundary_length_iff p).2 hc, fun _ ↦ hf⟩
  | cons b q =>
    obtain ⟨m, mq', r', rfl, ⟨-, q', -, -, hm, -⟩, -⟩ := path_cons_iff.1 hq
    have h1 : (mp ++ m :: mq')[p.length]? = some m := by
      rw [← hp.length_eq, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      rfl
    have h2 := (eq_startsAt_iff.1 hms).2 p.length (by simp)
    rw [h1, Nat.zero_add, hm] at h2
    rw [← h2]
    simp

/-- The last marked edge of a path locates the start of the token covering the last byte it spells:
on an accepting path that spells `u W v`, with `W` non-empty, the marks of the sub-path over `W`
have origin `o` exactly when the token of the scan that covers the last byte of the occurrence
begins `o` bytes into it. -/
theorem armed_hasOrigin_iff {u W v : List α} {ms : List Bool} (h : A.armed.Accepts (u ++ W ++ v) ms)
    (hW : W ≠ []) (o : ℕ) :
    HasOrigin ((ms.drop u.length).take W.length) o ↔
      A.Covers (u ++ W ++ v) (u.length + o) (u.length + W.length - 1) := by
  obtain ⟨hc, rfl⟩ := armed_accepts_iff.1 h
  rw [starts, take_drop_startsAt _ (by simp)]
  exact hasOrigin_startsAt_iff hc (List.length_pos_iff.2 hW) (by simp)

/-! ### The states -/

variable (A)

/-- The states the armed-run automaton can enter: a live current state or the fresh boundary, with a
set of live armed states. -/
def armedStates : Set (ArmedState σ) :=
  {s | (∀ q, s.1 = some q → A.Live q) ∧ s.2 ⊆ {q | A.Live q}}

variable {A}

/-- The states the armed-run automaton can enter are exactly the pairs of `none` or `some q` with
`q` live, together with a set of live states. -/
theorem armedStates_eq :
    A.armedStates = (insert none (some '' {q | A.Live q})) ×ˢ 𝒫 {q | A.Live q} := by
  ext ⟨c, S⟩
  simp only [armedStates, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_insert_iff,
    Set.mem_image, Set.mem_powerset_iff,
    and_congr_left_iff]
  intro _
  cases c with
  | none => simp
  | some q => simp

/-- There are exactly `(n + 1) 2 ^ n` such states, for `n` live states. -/
theorem ncard_armedStates [Finite σ] :
    A.armedStates.ncard = ({q | A.Live q}.ncard + 1) * 2 ^ {q | A.Live q}.ncard := by
  rw [armedStates_eq, Set.ncard_prod, Set.ncard_powerset,
    Set.ncard_insert_of_notMem (by simp) (Set.toFinite _),
      Set.ncard_image_of_injective _ (Option.some_injective σ)]

/-- The initial state is one of them. -/
theorem armed_init_mem {s : ArmedState σ} (h : A.armed.Init s) : s ∈ A.armedStates := by
  obtain rfl : s = (none, ∅) := h
  exact ⟨fun q hq ↦ by simp at hq, Set.empty_subset _⟩

/-- Every edge enters one of them, whatever state it leaves. -/
theorem armed_edge_mem {s t : ArmedState σ} {b : α} {m : Bool} (h : A.armed.Edge s b m t) :
    t ∈ A.armedStates := by
  obtain ⟨-, q', -, hlive, -, rfl | ⟨-, rfl⟩⟩ := h
  · refine ⟨fun q hq ↦ ?_, fun a ha ↦ live_of_mem_armedRun ha (List.cons_ne_nil _ _)⟩
    obtain rfl : q' = q := by simpa using hq
    exact hlive
  · refine ⟨fun q hq ↦ by simp at hq, fun a ha ↦ ?_⟩
    rcases ha with rfl | ha
    · exact hlive
    · exact live_of_mem_armedRun ha (List.cons_ne_nil _ _)

/-- The set is closed under the edges. -/
theorem armedStates_closed ⦃s : ArmedState σ⦄ ⦃b : α⦄ ⦃m : Bool⦄ ⦃t : ArmedState σ⦄
    (_ : s ∈ A.armedStates) (h : A.armed.Edge s b m t) :
    t ∈ A.armedStates :=
  armed_edge_mem h

/-- Every state reached from the initial state is one of them. -/
theorem armed_reach_mem {s : ArmedState σ} (h : A.armed.Reach s) : s ∈ A.armedStates :=
  h.mem_of_closed (fun _ ↦ armed_init_mem) armedStates_closed

/-- The untrimmed automaton reaches at most `(n + 1) 2 ^ n` states, for `n` live states. -/
theorem ncard_armed_reach_le [Finite σ] :
    {s | A.armed.Reach s}.ncard ≤ ({q | A.Live q}.ncard + 1) * 2 ^ {q | A.Live q}.ncard :=
  (Set.ncard_le_ncard (fun _ ↦ armed_reach_mem) (Set.toFinite _)).trans ncard_armedStates.le

/-- The trimmed automaton `Z` has at most `(n + 1) 2 ^ n` states, for `n` live states. -/
theorem ncard_armed_retained_le [Finite σ] :
    {s | A.armed.Retained s}.ncard ≤ ({q | A.Live q}.ncard + 1) * 2 ^ {q | A.Live q}.ncard :=
  (Set.ncard_le_ncard
    (show {s | A.armed.Retained s} ⊆ A.armedStates from fun _ h ↦ armed_reach_mem h.1)
    (Set.toFinite _)).trans ncard_armedStates.le

/-- A shortest path repeats no state: two states joined by a path, the first a pair of a live state
or the fresh boundary with a set of live states, are joined by a path of fewer than `(n + 1) 2 ^ n`
bytes. -/
theorem armed_path_exists_length_lt [Finite σ] {s t : ArmedState σ} {W : List α} {ms : List Bool}
    (h : A.armed.Path s W ms t) (hs : s ∈ A.armedStates) :
    ∃ W' ms', A.armed.Path s W' ms' t ∧
      W'.length < ({q | A.Live q}.ncard + 1) * 2 ^ {q | A.Live q}.ncard := by
  obtain ⟨W', ms', h', hlen⟩ := h.exists_length_lt (Set.toFinite _) armedStates_closed hs
  exact ⟨W', ms', h', ncard_armedStates (A := A) ▸ hlen⟩

/-! ### Lemma 6 -/

/-- Lemma 6 with marks: a path of the trimmed automaton between retained states spells `W` with the
marks `ms` exactly when some completely tokenizable input `u W v` has the marks `ms` on the bytes of
the occurrence. -/
theorem armed_spelled_iff {W : List α} {ms : List Bool} :
    A.armed.Spelled W ms ↔
      ∃ u v : List α, A.Complete (u ++ W ++ v) ∧
        ms = A.startsAt (u ++ W ++ v) u.length W.length := by
  rw [spelled_iff]
  constructor
  · rintro ⟨u, v, mu, mv, hmu, hms, hacc⟩
    obtain ⟨hc, heq⟩ := armed_accepts_iff.1 hacc
    refine ⟨u, v, hc, ?_⟩
    have := congrArg (fun l ↦ (l.drop u.length).take W.length) heq
    rwa [← hmu, List.append_assoc, List.drop_left, ← hms, List.take_left, hmu, hms, starts,
      take_drop_startsAt _ (by simp)] at this
  · rintro ⟨u, v, hc, rfl⟩
    have hacc := armed_accepts_iff.2 ⟨hc, rfl⟩
    refine ⟨u, v, A.startsAt (u ++ W ++ v) 0 u.length,
      A.startsAt (u ++ W ++ v) (u.length + W.length) v.length, by simp, by simp, ?_⟩
    convert hacc using 1
    refine List.ext_getElem? fun g ↦ ?_
    simp only [starts, List.getElem?_append, length_startsAt, getElem?_startsAt, List.length_append]
    split_ifs <;> first | rfl | omega | (congr 3; omega)

/-- **Lemma 6** (Factors): `Fact(Z)` accepts exactly the factors of completely tokenizable inputs.
-/
theorem armed_fact_acceptsWord_iff {W : List α} : A.armed.fact.AcceptsWord W ↔ A.Occurs W := by
  rw [fact_acceptsWord_iff]
  simp only [armed_acceptsWord_iff, Occurs]

/-- Lemma 6 with marks, for `Fact(Z)`. -/
theorem armed_fact_accepts_iff {W : List α} {ms : List Bool} :
    A.armed.fact.Accepts W ms ↔
      ∃ u v : List α, A.Complete (u ++ W ++ v) ∧
        ms = A.startsAt (u ++ W ++ v) u.length W.length := by
  rw [fact_accepts, armed_spelled_iff]

/-- Lemma 6 with marks and with the two ends of the path: a path of the trimmed automaton spells `W`
with the marks `ms`, begins at a fresh-boundary state or not as `e₀` says and ends at one or not as
`e₁` says, exactly when some completely tokenizable input `u W v` has the marks `ms` on the
occurrence, has a boundary at the occurrence's start or not as `e₀` says, and has a boundary at its
end or not as `e₁` says. A boundary at the end means that a token begins just after the occurrence
or that the input ends there. -/
theorem armed_spelled_ends_iff {W : List α} {ms : List Bool} {e₀ e₁ : Bool} :
    (∃ s t, A.armed.Retained s ∧ A.armed.Retained t ∧ A.armed.Path s W ms t ∧ s.1.isNone = e₀ ∧
        t.1.isNone = e₁) ↔
      ∃ u v : List α, A.Complete (u ++ W ++ v) ∧ ms = A.startsAt (u ++ W ++ v) u.length W.length ∧
        (e₀ = true ↔ A.Boundary (u ++ W ++ v) u.length) ∧
        (e₁ = true ↔ A.Boundary (u ++ W ++ v) (u.length + W.length)) := by
  constructor
  · rintro ⟨s, t, hs, ht, hp, rfl, rfl⟩
    obtain ⟨i, f, u, mu, v, mv, hi, hf, hu, hv, hall⟩ := exists_stem_suffix hp hs.1 ht.2
    have hc' : A.Complete (u ++ W ++ v) := (armed_accepts_iff.1 ⟨i, f, hi, hf, hall⟩).1
    have hms' : ms = A.startsAt (u ++ W ++ v) u.length W.length := by
      have heq := (armed_accepts_iff.1 ⟨i, f, hi, hf, hall⟩).2
      have := congrArg (fun l ↦ (l.drop u.length).take W.length) heq
      rwa [← hu.length_eq, List.append_assoc, List.drop_left,
        ← hp.length_eq, List.take_left, hu.length_eq,
        hp.length_eq, starts, take_drop_startsAt _ (by simp)] at this
    refine ⟨u, v, hc', hms', ?_, ?_⟩
    · have := armed_boundary_state hi hf hu (hp.append hv)
      rw [← List.append_assoc] at this
      rw [Option.isNone_iff_eq_none, this]
    · have := armed_boundary_state hi hf (hu.append hp) hv
      rw [List.length_append] at this
      rw [Option.isNone_iff_eq_none, this]
  · rintro ⟨u, v, hc, rfl, h₀, h₁⟩
    obtain ⟨i, f, hi, hf, hall⟩ := armed_accepts_iff.2 ⟨hc, rfl⟩
    obtain ⟨s, t, hs, ht, hu, hW, hv⟩ := hall.split_middle hi hf
    rw [starts, take_drop_startsAt _ (by simp)] at hW
    refine ⟨s, t, hs, ht, hW, ?_, ?_⟩
    · have := armed_boundary_state hi hf hu (hW.append hv)
      rw [← List.append_assoc] at this
      rw [Bool.eq_iff_iff, h₀, Option.isNone_iff_eq_none, this]
    · have := armed_boundary_state hi hf (hu.append hW) hv
      rw [List.length_append] at this
      rw [Bool.eq_iff_iff, h₁, Option.isNone_iff_eq_none, this]

/-- Lemma 6 with marks and ends, with the marks read gap by gap: `ms` has one mark per byte of `W`,
and the mark at gap `g` is set exactly when `g` is a boundary at the occurrence. -/
theorem armed_spelled_ends_iff_forall {W : List α} {ms : List Bool} {e₀ e₁ : Bool} :
    (∃ s t, A.armed.Retained s ∧ A.armed.Retained t ∧ A.armed.Path s W ms t ∧ s.1.isNone = e₀ ∧
        t.1.isNone = e₁) ↔
      ∃ u v : List α, A.Complete (u ++ W ++ v) ∧
        (ms.length = W.length ∧ ∀ g, g < W.length →
          (ms[g]? = some true ↔ A.Boundary (u ++ W ++ v) (u.length + g))) ∧
        (e₀ = true ↔ A.Boundary (u ++ W ++ v) u.length) ∧
        (e₁ = true ↔ A.Boundary (u ++ W ++ v) (u.length + W.length)) := by
  simp only [armed_spelled_ends_iff, eq_startsAt_iff]

/-- Lemma 6 with marks, with the marks read gap by gap. -/
theorem armed_spelled_iff_forall {W : List α} {ms : List Bool} :
    A.armed.Spelled W ms ↔
      ∃ u v : List α, A.Complete (u ++ W ++ v) ∧ ms.length = W.length ∧
        ∀ g, g < W.length → (ms[g]? = some true ↔ A.Boundary (u ++ W ++ v) (u.length + g)) := by
  simp only [armed_spelled_iff, eq_startsAt_iff]

/-- The candidates of `Occ_Z` are the windows that occur, with an offset of the window. -/
theorem armed_occ_iff {W : List α} {o : ℕ} : A.armed.Occ W o ↔ o < W.length ∧ A.Occurs W := by
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨ms, h⟩
    obtain ⟨u, v, hc, -⟩ := armed_spelled_iff.1 h
    exact ⟨u, v, hc⟩
  · rintro ⟨u, v, hc⟩
    exact ⟨_, armed_spelled_iff.2 ⟨u, v, hc, rfl⟩⟩

/-- The candidates of `Bad_Z`: some completely tokenizable input holds the window at an occurrence
whose last byte is covered by a token that does not begin `o` bytes into it. -/
theorem armed_bad_iff {W : List α} {o : ℕ} :
    A.armed.Bad W o ↔ o < W.length ∧ ∃ u v : List α, A.Complete (u ++ W ++ v) ∧
      ¬ A.Covers (u ++ W ++ v) (u.length + o) (u.length + W.length - 1) := by
  refine and_congr_right fun ho ↦ ?_
  have hW : 0 < W.length := by omega
  constructor
  · rintro ⟨ms, h, hno⟩
    obtain ⟨u, v, hc, rfl⟩ := armed_spelled_iff.1 h
    exact ⟨u, v, hc, fun hcov ↦ hno ((hasOrigin_startsAt_iff hc hW (by simp)).2 hcov)⟩
  · rintro ⟨u, v, hc, hno⟩
    exact ⟨_, armed_spelled_iff.2 ⟨u, v, hc, rfl⟩, fun ho ↦
      hno ((hasOrigin_startsAt_iff hc hW (by simp)).1 ho)⟩

/-- A candidate is in `Occ_Z` and outside `Bad_Z` exactly when it is a witnessed certificate. -/
theorem armed_occ_and_not_bad_iff {W : List α} {o : ℕ} :
    A.armed.Occ W o ∧ ¬ A.armed.Bad W o ↔ A.Witnessed W o := by
  rw [armed_occ_iff, armed_bad_iff, Witnessed, CertifiedWindow]
  constructor
  · rintro ⟨⟨ho, hocc⟩, hbad⟩
    refine ⟨⟨ho, fun u v hc ↦ ?_⟩, hocc⟩
    by_contra hno
    exact hbad ⟨ho, u, v, hc, hno⟩
  · rintro ⟨⟨ho, hall⟩, hocc⟩
    exact ⟨⟨ho, hocc⟩, fun ⟨_, u, v, hc, hno⟩ ↦ hno (hall u v hc)⟩

end Automaton

end SplitPoints

namespace SplitWindows

namespace Examples

open SplitPoints SplitPoints.Automaton SplitPoints.MarkedGraph SplitWindows.Examples.Sym

/-! ### The automaton over `{a, ab, b}` and over `{0, 00, 01}` -/

/-- Over `{a, ab, b}` the input `ab` is read as one token: from `(⊥, ∅)` the marked edge on `a` and
the unmarked edge on `b` lead to `(⊥, {ab})`, the committed word's state armed. -/
theorem strictOne_armed_path :
    strictOne.armed.Path (none, ∅) [a, b] [true, false] (none, {[a, b]}) := by
  have hrun : strictOne.LiveRun strictOne.init [a, b] [a, b] :=
    liveRun_of_run strictOne.reachable_init (by decide)
      (Accepting.coAcc (trie_accepting.2 (by decide)))
  have h := armed_path_token (c := none) (S := ∅) hrun
    (trie_accepting.2 (by decide)) (quiet_empty _)
  rw [armedRun_empty, insert_empty_eq] at h
  exact h

/-- Over `{a, ab, b}`, once `a` is committed no edge reads `b`: the armed run of `a` would accept
`ab`. So the segmentation `a | b` of `ab` is not a path. -/
theorem strictOne_armed_blocked (m : Bool) (t : ArmedState (List Sym)) :
    ¬ strictOne.armed.Edge (none, {[a]}) b m t := by
  rintro ⟨hq, -⟩
  refine hq [a, b] (mem_armedRun_singleton.2 ⟨trie_live.2 (by decide), [a], rfl, by decide⟩) ?_
  exact trie_accepting.2 (by decide)

/-- Over `{a, ab, b}` the automaton accepts `ab` with its first byte marked and with no other marks,
and it accepts `ba` with both bytes marked. -/
theorem strictOne_armed_accepts :
    strictOne.armed.Accepts [a, b] [true, false] ∧ ¬ strictOne.armed.Accepts [a, b] [true, true] ∧
      strictOne.armed.Accepts [b, a] [true, true] := by
  refine ⟨armed_accepts_iff.2 (by decide), fun h ↦ ?_, armed_accepts_iff.2 (by decide)⟩
  exact absurd (armed_accepts_iff.1 h).2 (by decide)

/-- Over `{0, 00, 01}` the input `01001` is not completely tokenizable, and the automaton has no
accepting path on it. -/
theorem vacuous_armed_rejects : ¬ vacuous.armed.AcceptsWord [n0, n1, n0, n0, n1] := by
  rw [armed_acceptsWord_iff]
  decide

/-- `Fact(Z)` over `{0, 00, 01}` accepts the factor `1` of `01` and does not accept `1001`, which no
completely tokenizable input contains. -/
theorem vacuous_fact :
    vacuous.armed.fact.AcceptsWord [n1] ∧ ¬ vacuous.armed.fact.AcceptsWord [n1, n0, n0, n1] := by
  rw [armed_fact_acceptsWord_iff, armed_fact_acceptsWord_iff]
  exact ⟨⟨[n0], [], by decide⟩, vacuous_not_occurs⟩

/-- Over `{a, ab, b}` the window `ab` is spelled between retained states with its first byte marked
only, from a fresh-boundary state to a fresh-boundary state, and not with both bytes marked. -/
theorem strictOne_spelled :
    strictOne.armed.Spelled [a, b] [true, false] ∧ ¬ strictOne.armed.Spelled [a, b] [true, true] ∧
      strictOne.armed.Occ [a, b] 0 ∧ ¬ strictOne.armed.Bad [a, b] 0 := by
  have hw : strictOne.Witnessed [a, b] 0 := strictOne_witnessed
  refine ⟨armed_spelled_iff.2 ⟨[], [], by decide, by decide⟩, ?_,
    (armed_occ_and_not_bad_iff.2 hw).1,
    (armed_occ_and_not_bad_iff.2 hw).2⟩
  intro h
  have hbad : strictOne.armed.Bad [a, b] 0 := ⟨by decide, _, h, by decide⟩
  exact (armed_occ_and_not_bad_iff.2 hw).2 hbad

end Examples

end SplitWindows
