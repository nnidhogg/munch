module

public import SplitWindows.Tokens

/-!
# The model

The model of Section 3: the cloud of hypotheses `(q, ω)`, its two step rules with the rename, and
the certificate the model issues. The closed form `mem_cloud` reads a cloud without stepping through
it, and every later module uses the model through it.
-/

@[expose] public section

namespace SplitPoints

namespace Automaton

universe u v w

variable {α : Type u} {σ : Type v} {τ : Type w} (A : Automaton α σ τ)

/-- The initial cloud `C₀`: every live state paired with `before`, which is `none`. -/
def cloud₀ : Set (σ × Option ℕ) := {p | A.Live p.1 ∧ p.2 = none}

/-- The rename is in force at `q`: a pair stepping from `q₀` begins a token when `q₀` is not
re-entrant. -/
def Renames (q : σ) : Prop := q = A.init ∧ ¬ A.ReEntrant

/-- The acceptance gate of a cloud is open: some pair is accepting. -/
def Gate (C : Set (σ × Option ℕ)) : Prop := ∃ p ∈ C, A.Accepting p.1

/-- Reading byte `b` at offset `j`. The direct step moves a pair into a live state, with its origin
renamed to `j` when the rename is in force at its state and unchanged otherwise; a pair that cannot
move is dropped. The acceptance-gated seed adds `(δ(q₀, b), j)` when the gate is open and that
target is live. -/
def cloudStep (C : Set (σ × Option ℕ)) (b : α) (j : ℕ) : Set (σ × Option ℕ) :=
  {p | (∃ q ω, (q, ω) ∈ C ∧ A.step q b = some p.1 ∧ A.Live p.1 ∧
          ((A.Renames q ∧ p.2 = some j) ∨ (¬ A.Renames q ∧ p.2 = ω))) ∨
        (A.Gate C ∧ A.step A.init b = some p.1 ∧ A.Live p.1 ∧ p.2 = some j)}

/-- The cloud after reading a word from offset `j` on, starting from `C`. -/
def cloudAux : Set (σ × Option ℕ) → ℕ → List α → Set (σ × Option ℕ)
  | C, _, [] => C
  | C, j, b :: W => cloudAux (cloudStep A C b j) (j + 1) W

/-- `C_k`: the cloud after the window `W`. -/
def cloud (W : List α) : Set (σ × Option ℕ) := A.cloudAux A.cloud₀ 0 W

/-- The model certifies `W` at origin `o`: the cloud is non-empty and every pair carries the
in-window origin `o`. -/
def ModelCertifies (W : List α) (o : ℕ) : Prop :=
  (A.cloud W).Nonempty ∧ o < W.length ∧ ∀ p ∈ A.cloud W, p.2 = some o

variable {A}

/-- A pair is in the initial cloud exactly when its state is live and it carries `before`, which is
`none`. -/
theorem mem_cloud₀ {p : σ × Option ℕ} : p ∈ A.cloud₀ ↔ A.Live p.1 ∧ p.2 = none := Iff.rfl

/-- A pair is in the cloud stepped on `b` at offset `j` exactly when it comes from a pair of `C` by
a direct step into a live state, with its origin renamed to `j` when the rename is in force at the
old state and kept otherwise, or it is the seed: the gate of `C` is open and the pair is
`(δ(q₀, b), j)` with a live state. -/
theorem mem_cloudStep {C : Set (σ × Option ℕ)} {b : α} {j : ℕ} {p : σ × Option ℕ} :
    p ∈ A.cloudStep C b j ↔
      (∃ q ω, (q, ω) ∈ C ∧ A.step q b = some p.1 ∧ A.Live p.1 ∧
          ((A.Renames q ∧ p.2 = some j) ∨ (¬ A.Renames q ∧ p.2 = ω))) ∨
        (A.Gate C ∧ A.step A.init b = some p.1 ∧ A.Live p.1 ∧ p.2 = some j) := Iff.rfl

/-- The cloud after the empty window is `C₀`. -/
@[simp] theorem cloud_nil : A.cloud [] = A.cloud₀ := rfl

/-- The cloud after `W ++ V` from offset `j` on is the cloud after `V`, from offset `j + |W|` on, of
the cloud after `W`. -/
theorem cloudAux_append (C : Set (σ × Option ℕ)) (j : ℕ) (W V : List α) :
    A.cloudAux C j (W ++ V) = A.cloudAux (A.cloudAux C j W) (j + W.length) V := by
  induction W generalizing C j with
  | nil => rfl
  | cons b W ih =>
    rw [List.cons_append, cloudAux, ih, cloudAux, List.length_cons]
    congr 1
    omega

/-- The cloud is stepped one byte at a time, at the offset of the byte. -/
theorem cloud_snoc (W : List α) (b : α) :
    A.cloud (W ++ [b]) = A.cloudStep (A.cloud W) b W.length := by
  rw [cloud, cloudAux_append, Nat.zero_add]
  rfl

/-- The empty cloud is absorbing. -/
theorem cloudStep_empty (b : α) (j : ℕ) : A.cloudStep ∅ b j = ∅ := by
  ext p
  simp [mem_cloudStep, Gate]

/-! ### Runs in the live subautomaton -/

/-- A live run from `q` over `u ++ v` to `q'` is exactly a live run over `u` to some state `r`
followed by a live run from `r` over `v` to `q'`. -/
theorem liveRun_append_iff {q q' : σ} {u v : List α} :
    A.LiveRun q (u ++ v) q' ↔ ∃ r, A.LiveRun q u r ∧ A.LiveRun r v q' := by
  induction u generalizing q with
  | nil =>
    constructor
    · exact fun h ↦ ⟨q, rfl, h⟩
    · rintro ⟨r, hr, h⟩
      have : q = r := hr
      subst this
      exact h
  | cons a u ih =>
    constructor
    · rintro ⟨s, hs, hl, h⟩
      obtain ⟨r, hr, hrv⟩ := ih.1 h
      exact ⟨r, ⟨s, hs, hl, hr⟩, hrv⟩
    · rintro ⟨r, ⟨s, hs, hl, hr⟩, hrv⟩
      exact ⟨s, hs, hl, ih.2 ⟨r, hr, hrv⟩⟩

/-- A live run from `q` over one byte `b` to `q'` is exactly a transition `δ(q, b) = q'` into a live
state. -/
theorem liveRun_singleton {q q' : σ} {b : α} :
    A.LiveRun q [b] q' ↔ A.step q b = some q' ∧ A.Live q' := by
  constructor
  · rintro ⟨r, hr, hl, h⟩
    have : r = q' := h
    subst this
    exact ⟨hr, hl⟩
  · rintro ⟨hr, hl⟩
    exact ⟨q', hr, hl, rfl⟩

/-- A live run from a live state ends in a live state. -/
theorem LiveRun.live_end {q q' : σ} {u : List α} (h : A.LiveRun q u q') (hq : A.Live q) :
    A.Live q' := by
  induction u generalizing q with
  | nil =>
    have : q = q' := h
    exact this ▸ hq
  | cons a u ih =>
    obtain ⟨r, -, hl, hr⟩ := h
    exact ih hr hl

/-- A live run over a non-empty word ends in a live state. -/
theorem LiveRun.live_of_ne_nil {q q' : σ} {u : List α} (h : A.LiveRun q u q') (hu : u ≠ []) :
    A.Live q' := by
  cases u with
  | nil => exact absurd rfl hu
  | cons a u =>
    obtain ⟨r, -, hl, hr⟩ := h
    exact hr.live_end hl

/-- A non-empty live run that ends in `q₀` makes `q₀` re-entrant. -/
theorem reEntrant_of_liveRun {p : σ} {u : List α} (hp : A.Live p) (h : A.LiveRun p u A.init)
    (hu : u ≠ []) :
    A.ReEntrant := by
  obtain ⟨r, a, hr, hstep, hl⟩ := h.last_step hp hu
  exact reEntrant_iff_incoming.2 ⟨r, a, hr, hstep, hl⟩

/-- When some state is live, some live state is accepting. -/
theorem Live.exists_accepting {q : σ} (h : A.Live q) : ∃ qa, A.Live qa ∧ A.Accepting qa := by
  obtain ⟨hr, v, qa, hv, ha⟩ := h
  exact ⟨qa, ⟨hr.run hv, ha.coAcc⟩, ha⟩

/-- The gate of `C₀` is open as soon as some state is live. -/
theorem gate_cloud₀ {q : σ} (h : A.Live q) : A.Gate A.cloud₀ := by
  obtain ⟨qa, hl, ha⟩ := h.exists_accepting
  exact ⟨(qa, none), ⟨hl, rfl⟩, ha⟩

/-! ### The closed form of the cloud -/

/-- The cloud in closed form. A pair carries `before` when its state is reached through the whole
window from a live state, which is `q₀` only if `q₀` is re-entrant. A pair carries the origin `o`
when its state is reached from `q₀` through the window from offset `o` on, and the gate was open
when the byte at `o` was read. -/
theorem mem_cloud (W : List α) :
    (∀ q, (q, none) ∈ A.cloud W ↔
        ∃ p, A.Live p ∧ A.LiveRun p W q ∧ (W ≠ [] → p = A.init → A.ReEntrant)) ∧
      ∀ q o, (q, some o) ∈ A.cloud W ↔
        o < W.length ∧ A.LiveRun A.init (W.drop o) q ∧ A.Gate (A.cloud (W.take o)) := by
  induction W using List.reverseRecOn with
  | nil =>
    refine ⟨fun q ↦ ?_, fun q o ↦ ?_⟩
    · rw [cloud_nil, mem_cloud₀]
      constructor
      · rintro ⟨hq, -⟩
        exact ⟨q, hq, rfl, fun h ↦ absurd rfl h⟩
      · rintro ⟨p, hp, hrun, -⟩
        have : p = q := hrun
        exact ⟨this ▸ hp, rfl⟩
    · rw [cloud_nil, mem_cloud₀]
      constructor
      · rintro ⟨-, h⟩
        cases h
      · rintro ⟨h, -⟩
        exact absurd h (Nat.not_lt_zero _)
  | append_singleton W b ih =>
    obtain ⟨ihN, ihS⟩ := ih
    have hinit : ∀ ω, (A.init, ω) ∈ A.cloud W → W ≠ [] → A.ReEntrant := by
      intro ω hmem hW
      cases ω with
      | none =>
        obtain ⟨p, hp, hrun, -⟩ := (ihN _).1 hmem
        exact reEntrant_of_liveRun hp hrun hW
      | some o =>
        obtain ⟨ho, hrun, -⟩ := (ihS _ _).1 hmem
        have hne : W.drop o ≠ [] := by
          intro h
          have := congrArg List.length h
          simp at this
          omega
        exact reEntrant_of_liveRun (hrun.live_of_ne_nil hne) hrun hne
    refine ⟨fun q' ↦ ?_, fun q' o ↦ ?_⟩
    · rw [cloud_snoc, mem_cloudStep]
      constructor
      · rintro (⟨q, ω, hmem, hstep, hlq', ⟨-, h⟩ | ⟨hnr, h⟩⟩ | ⟨-, -, -, h⟩)
        · cases h
        · have hω : ω = none := h.symm
          subst hω
          obtain ⟨p, hp, hrun, hre⟩ := (ihN q).1 hmem
          refine ⟨p, hp, hrun.append (liveRun_singleton.2 ⟨hstep, hlq'⟩), fun _ hpi ↦ ?_⟩
          by_cases hW : W = []
          · subst hW
            have hpq : p = q := hrun
            by_contra hnre
            exact hnr ⟨hpq ▸ hpi, hnre⟩
          · exact hre hW hpi
        · cases h
      · rintro ⟨p, hp, hrun, hre⟩
        obtain ⟨q, hq, hlast⟩ := liveRun_append_iff.1 hrun
        obtain ⟨hstep, hlq'⟩ := liveRun_singleton.1 hlast
        refine Or.inl ⟨q, none, (ihN q).2 ⟨p, hp, hq, fun _ hpi ↦ hre (by simp) hpi⟩, hstep, hlq',
          Or.inr ⟨?_, rfl⟩⟩
        rintro ⟨hqi, hnre⟩
        subst hqi
        apply hnre
        by_cases hW : W = []
        · subst hW
          have hpq : p = A.init := hq
          exact hre (by simp) hpq
        · exact reEntrant_of_liveRun hp hq hW
    · rw [cloud_snoc, mem_cloudStep]
      constructor
      · rintro (⟨q, ω, hmem, hstep, hlq', ⟨⟨hqi, hnre⟩, h⟩ | ⟨hnr, h⟩⟩ | ⟨hgate, hstep, hlq', h⟩)
        · have ho : o = W.length := Option.some.inj h
          subst ho hqi
          have hW : W = [] := by
            by_contra hW
            exact hnre (hinit ω hmem hW)
          subst hW
          exact ⟨by simp, liveRun_singleton.2 ⟨hstep, hlq'⟩, gate_cloud₀ hlq'⟩
        · have hω : ω = some o := h.symm
          subst hω
          obtain ⟨ho, hrun, hgate⟩ := (ihS q o).1 hmem
          refine ⟨by simp; omega, ?_, ?_⟩
          · rw [List.drop_append_of_le_length (Nat.le_of_lt ho)]
            exact hrun.append (liveRun_singleton.2 ⟨hstep, hlq'⟩)
          · rwa [List.take_append_of_le_length (Nat.le_of_lt ho)]
        · have ho : o = W.length := Option.some.inj h
          subst ho
          refine ⟨by simp, ?_, ?_⟩
          · rw [List.drop_left]
            exact liveRun_singleton.2 ⟨hstep, hlq'⟩
          · rwa [List.take_left]
      · rintro ⟨ho, hrun, hgate⟩
        rw [List.length_append, List.length_singleton] at ho
        rcases Nat.lt_or_ge o W.length with hlt | hge
        · rw [List.drop_append_of_le_length (Nat.le_of_lt hlt)] at hrun
          rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at hgate
          obtain ⟨q, hq, hlast⟩ := liveRun_append_iff.1 hrun
          obtain ⟨hstep, hlq'⟩ := liveRun_singleton.1 hlast
          have hmem : (q, some o) ∈ A.cloud W := (ihS q o).2 ⟨hlt, hq, hgate⟩
          refine Or.inl ⟨q, some o, hmem, hstep, hlq', Or.inr ⟨?_, rfl⟩⟩
          rintro ⟨hqi, hnre⟩
          subst hqi
          exact hnre (hinit _ hmem (by rintro rfl; simp at hlt))
        · have ho' : o = W.length := by omega
          subst ho'
          rw [List.drop_left] at hrun
          rw [List.take_left] at hgate
          obtain ⟨hstep, hlq'⟩ := liveRun_singleton.1 hrun
          exact Or.inr ⟨hgate, hstep, hlq', rfl⟩

/-- A pair carries `before` in the cloud after `W` exactly when its state is reached through `W` by
a live run from a live state, which for non-empty `W` is `q₀` only if `q₀` is re-entrant. -/
theorem mem_cloud_none {W : List α} {q : σ} :
    (q, none) ∈ A.cloud W ↔ ∃ p, A.Live p ∧ A.LiveRun p W q ∧ (W ≠ [] → p = A.init → A.ReEntrant) :=
  (mem_cloud W).1 q

/-- A pair carries the origin `o` in the cloud after `W` exactly when `o` lies in the window, its
state is reached by a live run from `q₀` over `W` from offset `o` on, and the gate of the cloud
after the first `o` bytes is open. -/
theorem mem_cloud_some {W : List α} {q : σ} {o : ℕ} :
    (q, some o) ∈ A.cloud W ↔
      o < W.length ∧ A.LiveRun A.init (W.drop o) q ∧ A.Gate (A.cloud (W.take o)) :=
  (mem_cloud W).2 q o

/-- Every state of a cloud is live. -/
theorem live_of_mem_cloud {W : List α} {q : σ} {ω : Option ℕ} (h : (q, ω) ∈ A.cloud W) :
    A.Live q := by
  cases ω with
  | none =>
    obtain ⟨p, hp, hrun, -⟩ := mem_cloud_none.1 h
    exact hrun.live_end hp
  | some o =>
    obtain ⟨ho, hrun, -⟩ := mem_cloud_some.1 h
    refine hrun.live_of_ne_nil fun hnil ↦ ?_
    have := congrArg List.length hnil
    simp at this
    omega

/-- Every in-window origin of a cloud lies below the window's length. -/
theorem origin_lt_of_mem_cloud {W : List α} {q : σ} {o : ℕ} (h : (q, some o) ∈ A.cloud W) :
    o < W.length :=
  (mem_cloud_some.1 h).1

end Automaton

end SplitPoints
