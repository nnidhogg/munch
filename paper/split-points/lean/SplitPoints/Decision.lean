module

public import SplitPoints.KeptOutput

/-!
# Lemma 6 and the exact decision

Section 5.4, Lemma 6 (Chunk completeness) and the reduction in the proof of Theorem 5 (Exact
decision).

The products `P_L`, `P_R` and `P_O` are instances of one construction over the marked alphabet, with
`none` for `#`: a first automaton reads `u v` across the mark, a second reads `u` and is tested at
the mark, a third starts at the mark and reads `v`. The format of the marked inputs is the four
phases of the product state. A symbol `b` is safe modulo `I` exactly when `P_L` and `P_R` accept
nothing and every accepting path of `P_O` carries two equal outputs.
-/

@[expose] public section

namespace SplitPoints

universe u v w

/-- The marked input `u # v`, with `none` for `#`. -/
def marked {α : Type u} (u v : List α) : List (Option α) := u.map some ++ none :: v.map some

/-- Two marked inputs are equal only when their parts before the mark are equal and their parts
after it are equal. -/
theorem marked_inj {α : Type u} {u v u' v' : List α} (h : marked u v = marked u' v') :
    u = u' ∧ v = v' := by
  induction u generalizing u' with
  | nil =>
    cases u' with
    | nil => exact
      ⟨rfl, List.map_injective_iff.2 (fun _ _ h ↦ Option.some.inj h) (by simpa [marked] using h)⟩
    | cons c u' => simp [marked] at h
  | cons a u ih =>
    cases u' with
    | nil => simp [marked] at h
    | cons c u' =>
      simp only [marked, List.map_cons, List.cons_append, List.cons.injEq, Option.some.injEq] at h
      obtain ⟨rfl, hv⟩ := ih h.2
      exact ⟨by rw [h.1], hv⟩

/-- A transition relation read with trivial labels. -/
def Unlabeled {α : Type u} {S : Type v} (step : S → α → S → Prop) : S → α → Unit → S → Prop :=
  fun s a _ s' ↦ step s a s'

/-- A transition relation read with trivial labels has a labeled path from `s` to `s'` reading `w`
exactly when the relation has a path from `s` to `s'` reading `w`. -/
theorem lpath_unlabeled_iff {α : Type u} {S : Type v} {step : S → α → S → Prop} {s s' : S}
    {w : List α} :
    (∃ ls, LPath (Unlabeled step) s w ls s') ↔ ∃ tr, Path step s w tr s' := by
  constructor
  · rintro ⟨ls, h⟩
    induction h with
    | nil s => exact ⟨[], Path.nil s⟩
    | cons hs _ ih =>
      obtain ⟨tr, htr⟩ := ih
      exact ⟨_, Path.cons hs htr⟩
  · rintro ⟨tr, h⟩
    induction h with
    | nil s => exact ⟨[], LPath.nil s⟩
    | cons hs _ ih =>
      obtain ⟨ls, hls⟩ := ih
      exact ⟨() :: ls, LPath.cons hs hls⟩

/-- The automaton with one state that reads every word. -/
def Idle {α : Type u} : Unit → α → Unit → Unit → Prop := fun _ _ _ _ ↦ True

/-- The one-state automaton `Idle` reads every word. -/
theorem idle_path {α : Type u} (w : List α) : ∃ ls, LPath (Idle (α := α)) () w ls () := by
  induction w with
  | nil => exact ⟨[], LPath.nil _⟩
  | cons a w ih =>
    obtain ⟨ls, hls⟩ := ih
    exact ⟨() :: ls, LPath.cons trivial hls⟩

/-- The states of a product over the marked alphabet: before the mark, with the states of the first
two automata and whether a symbol has been read; just after the mark; and after the first symbol
behind the mark, both with the states of the first and the third automaton. -/
inductive MState (X : Type*) (Y : Type*) (Z : Type*)
  | left (x : X) (y : Y) (started : Bool)
  | mark (x : X) (z : Z)
  | right (x : X) (z : Z)

section Product

variable {α : Type u} {X Y Z LX LY : Type*}
  (sx : X → α → LX → X → Prop) (sy : Y → α → LY → Y → Prop)
  (sz : Z → α → LY → Z → Prop) (fy : Y → Prop) (z₀ : Z) (b : α) (ex : LX) (ey : LY)

/-- The transitions of the product over the marked alphabet. Before the mark the first two automata
read the same symbol. The mark is read only after at least one symbol and only when the second
automaton passes its test; it keeps the state of the first automaton and starts the third. The first
symbol after the mark must be `b`, and from there on the first and the third automaton read the same
symbol. Each transition carries the two labels of its components, and the mark carries `(ex, ey)`.
-/
inductive MStep : MState X Y Z → Option α → LX × LY → MState X Y Z → Prop
  | read {x x' : X} {y y' : Y} {st : Bool} {a : α} {lx : LX} {ly : LY} :
      sx x a lx x' → sy y a ly y' → MStep (.left x y st) (some a) (lx, ly) (.left x' y' true)
  | cut {x : X} {y : Y} : fy y → MStep (.left x y true) none (ex, ey) (.mark x z₀)
  | first {x x' : X} {z z' : Z} {lx : LX} {ly : LY} :
      sx x b lx x' → sz z b ly z' → MStep (.mark x z) (some b) (lx, ly) (.right x' z')
  | rest {x x' : X} {z z' : Z} {a : α} {lx : LX} {ly : LY} :
      sx x a lx x' → sz z a ly z' → MStep (.right x z) (some a) (lx, ly) (.right x' z')

variable {sx sy sz fy z₀ b ex ey}

/-- A path of the product from a state after the first symbol behind the mark reads a word without
marks, ends in such a state, and projects to paths of the first and the third automaton reading that
word, with the components of its labels. -/
theorem MStep.of_right {x : X} {z : Z} {m : List (Option α)} {ls : List (LX × LY)}
    {s : MState X Y Z} (h : LPath (MStep sx sy sz fy z₀ b ex ey) (.right x z) m ls s) :
    ∃ v x' z', m = v.map some ∧ s = .right x' z' ∧ LPath sx x v (ls.map Prod.fst) x' ∧
      LPath sz z v (ls.map Prod.snd) z' := by
  induction m generalizing x z ls with
  | nil =>
    obtain ⟨rfl, rfl⟩ := LPath.nil_iff.1 h
    exact ⟨[], x, z, rfl, rfl, LPath.nil _, LPath.nil _⟩
  | cons c m ih =>
    obtain ⟨mid, l, ls', rfl, hstep, hrest⟩ := LPath.cons_iff.1 h
    cases hstep with
    | @rest _ _ _ _ a _ _ hx hz =>
      obtain ⟨v, x'', z'', rfl, rfl, hpx, hpz⟩ := ih hrest
      exact ⟨a :: v, x'', z'', rfl, rfl, LPath.cons hx hpx, LPath.cons hz hpz⟩

/-- Paths of the first and the third automaton reading `v` combine to a path of the product reading
`v` among the states after the first symbol behind the mark, whose labels have them as
components. -/
theorem MStep.right_path {x x' : X} {z z' : Z} {v : List α} {lsx : List LX} {lsz : List LY}
    (hx : LPath sx x v lsx x') (hz : LPath sz z v lsz z') :
    ∃ ls, LPath (MStep sx sy sz fy z₀ b ex ey) (.right x z) (v.map some) ls (.right x' z') ∧
      ls.map Prod.fst = lsx ∧ ls.map Prod.snd = lsz := by
  induction v generalizing x z lsx lsz with
  | nil =>
    obtain ⟨rfl, rfl⟩ := LPath.nil_iff.1 hx
    obtain ⟨rfl, rfl⟩ := LPath.nil_iff.1 hz
    exact ⟨[], LPath.nil _, rfl, rfl⟩
  | cons a v ih =>
    obtain ⟨x₁, lx, lsx', rfl, hsx, hx'⟩ := LPath.cons_iff.1 hx
    obtain ⟨z₁, lz, lsz', rfl, hsz, hz'⟩ := LPath.cons_iff.1 hz
    obtain ⟨ls, hls, rfl, rfl⟩ := ih hx' hz'
    exact ⟨(lx, lz) :: ls, LPath.cons (MStep.rest hsx hsz) hls, rfl, rfl⟩

/-- Paths of the first two automata reading `u` combine to a path of the product reading `u` before
the mark and ending with a symbol read, provided a symbol has been read already or `u` is nonempty;
its labels have them as components. -/
theorem MStep.left_path {x xm : X} {y ym : Y} {st : Bool} {u : List α} {lsx : List LX}
    {lsy : List LY} (hx : LPath sx x u lsx xm) (hy : LPath sy y u lsy ym)
    (hst : st = true ∨ u ≠ []) :
    ∃ ls, LPath (MStep sx sy sz fy z₀ b ex ey) (.left x y st) (u.map some) ls (.left xm ym true) ∧
      ls.map Prod.fst = lsx ∧ ls.map Prod.snd = lsy := by
  induction u generalizing x y st lsx lsy with
  | nil =>
    obtain ⟨rfl, rfl⟩ := LPath.nil_iff.1 hx
    obtain ⟨rfl, rfl⟩ := LPath.nil_iff.1 hy
    obtain rfl : st = true := hst.resolve_right fun h ↦ h rfl
    exact ⟨[], LPath.nil _, rfl, rfl⟩
  | cons a u ih =>
    obtain ⟨x₁, lx, lsx', rfl, hsx, hx'⟩ := LPath.cons_iff.1 hx
    obtain ⟨y₁, ly, lsy', rfl, hsy, hy'⟩ := LPath.cons_iff.1 hy
    obtain ⟨ls, hls, rfl, rfl⟩ := ih hx' hy' (Or.inl rfl)
    exact ⟨(lx, ly) :: ls, LPath.cons (MStep.read hsx hsy) hls, rfl, rfl⟩

/-- A path of the product from a state before the mark to a state after it reads a marked input
`u # v` with `v` beginning with `b`, and consists of a path of the first automaton on `u v`, a path
of the second on `u` that passes the test, and a path of the third on `v`. -/
theorem MStep.of_left {x x' : X} {y : Y} {z' : Z} {st : Bool} {m : List (Option α)}
    {ls : List (LX × LY)}
    (h : LPath (MStep sx sy sz fy z₀ b ex ey) (.left x y st) m ls (.right x' z')) :
    ∃ u v xm ym lsx₁ lsx₂ lsy lsz, m = marked u v ∧ (st = true ∨ u ≠ []) ∧ v.head? = some b ∧
      LPath sx x u lsx₁ xm ∧ LPath sx xm v lsx₂ x' ∧ LPath sy y u lsy ym ∧
        fy ym ∧ LPath sz z₀ v lsz z' ∧
      ls.map Prod.fst = lsx₁ ++ ex :: lsx₂ ∧ ls.map Prod.snd = lsy ++ ey :: lsz := by
  induction m generalizing x y st ls with
  | nil =>
    have := (LPath.nil_iff.1 h).2
    cases this
  | cons c m ih =>
    obtain ⟨mid, l, ls', rfl, hstep, hrest⟩ := LPath.cons_iff.1 h
    cases hstep with
    | @read _ _ _ _ _ a _ _ hx hy =>
      obtain ⟨u, v, xm, ym, lsx₁, lsx₂, lsy, lsz, rfl, -, hb, hx₁, hx₂,
        hy₁, hf, hz, h₁, h₂⟩ := ih hrest
      exact ⟨a :: u, v, xm, ym, _ :: lsx₁, lsx₂, _ :: lsy, lsz, rfl,
        Or.inr (by simp), hb, LPath.cons hx hx₁,
        hx₂, LPath.cons hy hy₁, hf, hz, by simp [h₁], by simp [h₂]⟩
    | cut hf =>
      cases m with
      | nil =>
        have := (LPath.nil_iff.1 hrest).2
        cases this
      | cons c' m =>
        obtain ⟨mid', l', ls'', rfl, hstep', hrest'⟩ := LPath.cons_iff.1 hrest
        cases hstep' with
        | first hx hz =>
          obtain ⟨v, x'', z'', rfl, hs, hpx, hpz⟩ := MStep.of_right hrest'
          cases hs
          exact ⟨[], b :: v, _, _, [], _ :: _, [], _ :: _, rfl, Or.inl rfl, rfl, LPath.nil _,
            LPath.cons hx hpx, LPath.nil _, hf, LPath.cons hz hpz, rfl, rfl⟩

/-- Conversely the three component paths assemble into a path of the product on `u # v`. -/
theorem MStep.exists_path {x xm x' : X} {y ym : Y} {z' : Z} {u v : List α} {lsx₁ lsx₂ : List LX}
    {lsy lsz : List LY} (hu : u ≠ []) (hb : v.head? = some b) (hx₁ : LPath sx x u lsx₁ xm)
    (hx₂ : LPath sx xm v lsx₂ x') (hy : LPath sy y u lsy ym) (hf : fy ym)
    (hz : LPath sz z₀ v lsz z') :
    ∃ ls, LPath (MStep sx sy sz fy z₀ b ex ey) (.left x y false) (marked u v) ls (.right x' z') ∧
      ls.map Prod.fst = lsx₁ ++ ex :: lsx₂ ∧ ls.map Prod.snd = lsy ++ ey :: lsz := by
  cases v with
  | nil => simp at hb
  | cons c v =>
    obtain rfl : c = b := by simpa using hb
    obtain ⟨x₁, lx, lsx', rfl, hsx, hx'⟩ := LPath.cons_iff.1 hx₂
    obtain ⟨z₁, lz, lsz', rfl, hsz, hz'⟩ := LPath.cons_iff.1 hz
    obtain ⟨ls₁, hls₁, rfl, rfl⟩ :=
      MStep.left_path (sz := sz) (fy := fy) (z₀ := z₀) (b := c)
        (ex := ex) (ey := ey) hx₁ hy (Or.inr hu)
    obtain ⟨ls₂, hls₂, rfl, rfl⟩ :=
      MStep.right_path (sy := sy) (fy := fy) (z₀ := z₀) (b := c) (ex := ex) (ey := ey) hx' hz'
    exact ⟨_, LPath.append hls₁ (LPath.cons (MStep.cut hf) (LPath.cons (MStep.first hsx hsz) hls₂)),
      by simp, by simp⟩

end Product

/-- The inputs and cuts of Definition 5 are the marked inputs: `u` nonempty and `v` beginning with
`b`. -/
theorem cut_of_marked {α : Type u} {u v : List α} {b : α} (hu : u ≠ []) (hb : v.head? = some b) :
    0 < u.length ∧ u.length < (u ++ v).length ∧ (u ++ v)[u.length]? = some b ∧
      (u ++ v).take u.length = u ∧ (u ++ v).drop u.length = v := by
  cases v with
  | nil => simp at hb
  | cons c v =>
    obtain rfl : c = b := by simpa using hb
    exact ⟨List.length_pos_of_ne_nil hu, by simp, by simp, by simp, by simp⟩

/-- An offset `0 < c < |w|` holding `b` splits `w` into a nonempty left part and a right part that
begins with `b`. -/
theorem marked_of_cut {α : Type u} {w : List α} {c : ℕ} {b : α} (hc : 0 < c) (hlt : c < w.length)
    (hb : w[c]? = some b) : w.take c ≠ [] ∧ (w.drop c).head? = some b := by
  refine ⟨fun h ↦ ?_, by rw [List.head?_drop, hb]⟩
  have := congrArg List.length h
  rw [List.length_take, List.length_nil] at this
  omega

namespace Automaton

section Products

variable {α : Type u} {σ : Type v} {τ : Type w} (A : Automaton α σ τ) (I : τ → Prop) (b : α)

/-- `P_L`: `S` on `u v`, carrying its state across `#`, beside `F` on `u`, which must be in a
failure state at `#`; `v` is ignored by the second component. -/
abbrev PLStep : MState (Set σ × Option σ) (FState σ) Unit → Option α → Unit × Unit →
    MState (Set σ × Option σ) (FState σ) Unit → Prop :=
  MStep (Unlabeled A.SStep) (Unlabeled A.FStep) Idle (fun f ↦ ∃ O q, f = .fail O q) () b () ()

/-- `P_L` accepts a word over the marked alphabet: a path from the initial states ends after the
mark with `S` in a fresh state. -/
def PLAccepts (m : List (Option α)) : Prop :=
  ∃ ls O, LPath (A.PLStep b) (.left (∅, none) (.scan (∅, none)) false) m ls (.right (O, none) ())

/-- `P_R`: `S` on `u v`, carrying its state across `#`, beside `F` started afresh at `#` and run on
`v`. -/
abbrev PRStep : MState (Set σ × Option σ) Unit (FState σ) → Option α → Unit × Unit →
    MState (Set σ × Option σ) Unit (FState σ) → Prop :=
  MStep (Unlabeled A.SStep) Idle (Unlabeled A.FStep) (fun _ ↦ True) (.scan (∅, none)) b () ()

/-- `P_R` accepts a word over the marked alphabet: a path from the initial states ends after the
mark with `S` in a fresh state and `F` in a failure state. -/
def PRAccepts (m : List (Option α)) : Prop :=
  ∃ ls O O' q, LPath (A.PRStep b) (.left (∅, none) () false) m ls (.right (O, none) (.fail O' q))

/-- `P_O`: `S_out` on `u v` across `#`, beside a second copy that runs on `u`, must be fresh at `#`,
restarts there in the initial state and runs on `v`. Each transition carries the output `h` of the
whole scan and the output `g` of the split one; the mark carries two empty outputs. -/
abbrev POStep :
    MState (Set σ × Option (σ × Bool)) (Set σ × Option (σ × Bool)) (Set σ × Option (σ × Bool)) →
      Option α → List (Out τ) × List (Out τ) →
      MState (Set σ × Option (σ × Bool)) (Set σ × Option (σ × Bool))
      (Set σ × Option (σ × Bool)) → Prop :=
  MStep (A.OStep I) (A.OStep I) (A.OStep I) (fun s ↦ s.2 = none) (∅, none) b [] []

/-- An accepting path of `P_O`: from the initial states to a state after the mark with both copies
fresh. -/
def POPath (m : List (Option α)) (ls : List (List (Out τ) × List (Out τ))) : Prop :=
  ∃ O O', LPath (A.POStep I b) (.left (∅, none) (∅, none) false) m ls (.right (O, none) (O', none))

variable {A I b}

/-- A word that `S`, read with trivial labels, takes from `(∅, fresh)` to a fresh state is
completely tokenizable. -/
theorem sAccepts_of_lpath {w : List α} {ls : List Unit} {O : Set σ}
    (h : LPath (Unlabeled A.SStep) (∅, none) w ls (O, none)) : A.Complete w := by
  obtain ⟨tr, hp⟩ := lpath_unlabeled_iff.1 ⟨ls, h⟩
  exact (complete_scans A w).1.1 ⟨tr, O, hp⟩

/-- When `u ++ v` is completely tokenizable, `S` read with trivial labels takes `u` from
`(∅, fresh)` to some state and `v` from there to a fresh state. -/
theorem exists_lpath_of_complete {u v : List α} (h : A.Complete (u ++ v)) :
    ∃ ls₁ ls₂ xm O, LPath (Unlabeled A.SStep) (∅, none) u ls₁ xm ∧
      LPath (Unlabeled A.SStep) xm v ls₂ (O, none) := by
  obtain ⟨tr, O, hp⟩ := (complete_scans A (u ++ v)).1.2 h
  obtain ⟨ls, hls⟩ := lpath_unlabeled_iff.2 ⟨tr, hp⟩
  obtain ⟨ls₁, ls₂, xm, -, h₁, h₂⟩ := hls.of_append
  exact ⟨ls₁, ls₂, xm, O, h₁, h₂⟩

/-- A word that `F`, read with trivial labels, takes from the state `(∅, fresh)` of `S` to a failure
state is not completely tokenizable. -/
theorem not_complete_of_lpath {w : List α} {ls : List Unit} {O : Set σ} {q : Option σ}
    (h : LPath (Unlabeled A.FStep) (.scan (∅, none)) w ls (.fail O q)) : ¬ A.Complete w := by
  obtain ⟨tr, hp⟩ := lpath_unlabeled_iff.1 ⟨ls, h⟩
  exact (fAccepts_iff_not_complete A w).1 ⟨tr, O, q, hp⟩

/-- When `w` is not completely tokenizable, `F` read with trivial labels takes `w` from the state
`(∅, fresh)` of `S` to some failure state. -/
theorem exists_lpath_of_not_complete {w : List α} (h : ¬ A.Complete w) :
    ∃ ls O q, LPath (Unlabeled A.FStep) (.scan (∅, none)) w ls (.fail O q) := by
  obtain ⟨tr, O, q, hp⟩ := (fAccepts_iff_not_complete A w).2 h
  obtain ⟨ls, hls⟩ := lpath_unlabeled_iff.2 ⟨tr, hp⟩
  exact ⟨ls, O, q, hls⟩

/-- `P_L` accepts exactly the marked inputs `u # v` with `u v` completely tokenizable and `u` not.
-/
theorem plAccepts_iff {m : List (Option α)} :
    A.PLAccepts b m ↔
      ∃ u v, m = marked u v ∧ u ≠ [] ∧ v.head? = some b ∧ A.Complete (u ++ v) ∧ ¬ A.Complete u := by
  constructor
  · rintro ⟨ls, O, h⟩
    obtain ⟨u, v, xm, ym, lsx₁, lsx₂, lsy, lsz, rfl, hst, hb, hx₁,
      hx₂, hy, ⟨O', q, rfl⟩, -, -, -⟩ :=
      MStep.of_left h
    exact ⟨u, v, rfl, hst.resolve_left (by simp), hb, sAccepts_of_lpath (hx₁.append hx₂),
      not_complete_of_lpath hy⟩
  · rintro ⟨u, v, rfl, hu, hb, hc, hnc⟩
    obtain ⟨ls₁, ls₂, xm, O, h₁, h₂⟩ := exists_lpath_of_complete hc
    obtain ⟨lsy, O', q, hy⟩ := exists_lpath_of_not_complete hnc
    obtain ⟨lsz, hz⟩ := idle_path v
    obtain ⟨ls, hls, -, -⟩ := MStep.exists_path
      (fy := fun f : FState σ ↦ ∃ O q, f = .fail O q) (ex := ())
      (ey := ()) hu hb h₁ h₂ hy ⟨O', q, rfl⟩ hz
    exact ⟨ls, O, hls⟩

/-- `P_R` accepts exactly the marked inputs `u # v` with `u v` completely tokenizable and `v` not.
-/
theorem prAccepts_iff {m : List (Option α)} :
    A.PRAccepts b m ↔
      ∃ u v, m = marked u v ∧ u ≠ [] ∧ v.head? = some b ∧ A.Complete (u ++ v) ∧ ¬ A.Complete v := by
  constructor
  · rintro ⟨ls, O, O', q, h⟩
    obtain ⟨u, v, xm, ym, lsx₁, lsx₂, lsy, lsz, rfl, hst, hb, hx₁, hx₂, -,
      -, hz, -, -⟩ := MStep.of_left h
    exact ⟨u, v, rfl, hst.resolve_left (by simp), hb, sAccepts_of_lpath (hx₁.append hx₂),
      not_complete_of_lpath hz⟩
  · rintro ⟨u, v, rfl, hu, hb, hc, hnc⟩
    obtain ⟨ls₁, ls₂, xm, O, h₁, h₂⟩ := exists_lpath_of_complete hc
    obtain ⟨lsz, O', q, hz⟩ := exists_lpath_of_not_complete hnc
    obtain ⟨lsy, hy⟩ := idle_path u
    obtain ⟨ls, hls, -, -⟩ :=
      MStep.exists_path (fy := fun _ ↦ True) (ex := ()) (ey := ()) hu hb h₁ h₂ hy trivial hz
    exact ⟨ls, O, O', q, hls⟩

/-- **Lemma 6** (Chunk completeness). `P_L` accepts `u # v`, with `u` nonempty and `v` beginning
with `b`, exactly when `u v` is completely tokenizable and `u` is not, and `P_R` exactly when `u v`
is and `v` is not. Hence both chunks of every cut before `b` are completely tokenizable if and only
if both products accept nothing. -/
theorem chunk_completeness (A : Automaton α σ τ) (b : α) :
    (∀ u v, u ≠ [] → v.head? = some b →
      (A.PLAccepts b (marked u v) ↔ A.Complete (u ++ v) ∧ ¬ A.Complete u) ∧
      (A.PRAccepts b (marked u v) ↔ A.Complete (u ++ v) ∧ ¬ A.Complete v)) ∧
    ((∀ w, A.Complete w → ∀ c, 0 < c → c < w.length → w[c]? = some b →
        A.Complete (w.take c) ∧ A.Complete (w.drop c)) ↔
      (∀ m, ¬ A.PLAccepts b m) ∧ ∀ m, ¬ A.PRAccepts b m) := by
  refine ⟨fun u v hu hb ↦ ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [plAccepts_iff]
    constructor
    · rintro ⟨u', v', hm, -, -, hc, hnc⟩
      obtain ⟨rfl, rfl⟩ := marked_inj hm
      exact ⟨hc, hnc⟩
    · exact fun ⟨hc, hnc⟩ ↦ ⟨u, v, rfl, hu, hb, hc, hnc⟩
  · rw [prAccepts_iff]
    constructor
    · rintro ⟨u', v', hm, -, -, hc, hnc⟩
      obtain ⟨rfl, rfl⟩ := marked_inj hm
      exact ⟨hc, hnc⟩
    · exact fun ⟨hc, hnc⟩ ↦ ⟨u, v, rfl, hu, hb, hc, hnc⟩
  · intro h
    constructor
    · intro m hm
      obtain ⟨u, v, rfl, hu, hb, hc, hnc⟩ := plAccepts_iff.1 hm
      obtain ⟨h₀, h₁, h₂, h₃, -⟩ := cut_of_marked hu hb
      exact hnc (h₃ ▸ (h _ hc _ h₀ h₁ h₂).1)
    · intro m hm
      obtain ⟨u, v, rfl, hu, hb, hc, hnc⟩ := prAccepts_iff.1 hm
      obtain ⟨h₀, h₁, h₂, -, h₃⟩ := cut_of_marked hu hb
      exact hnc (h₃ ▸ (h _ hc _ h₀ h₁ h₂).2)
  · rintro ⟨hL, hR⟩ w hc c h₀ h₁ h₂
    obtain ⟨hu, hb⟩ := marked_of_cut h₀ h₁ h₂
    have hw : A.Complete (w.take c ++ w.drop c) := by rwa [List.take_append_drop]
    constructor
    · by_contra hnc
      exact hL _ (plAccepts_iff.2 ⟨_, _, rfl, hu, hb, hw, hnc⟩)
    · by_contra hnc
      exact hR _ (prAccepts_iff.2 ⟨_, _, rfl, hu, hb, hw, hnc⟩)

variable [DecidablePred I]

/-- An accepting path of `P_O` reads a marked input `u # v` whose whole and whose two chunks are
completely tokenizable; its first output is the code of the kept stream of `u v` and its second the
codes of the kept streams of `u` and of `v`, one after the other. -/
theorem POPath.spec {m : List (Option α)} {ls : List (List (Out τ) × List (Out τ))}
    (h : A.POPath I b m ls) :
    ∃ u v, m = marked u v ∧ u ≠ [] ∧ v.head? = some b ∧
      A.Complete (u ++ v) ∧ A.Complete u ∧ A.Complete v ∧
      (ls.map Prod.fst).flatten = code (kept I (A.tok (u ++ v))) ∧
      (ls.map Prod.snd).flatten = code (kept I (A.tok u)) ++ code (kept I (A.tok v)) := by
  obtain ⟨O, O', h⟩ := h
  obtain ⟨u, v, xm, ⟨Oy, cy⟩, lsx₁, lsx₂, lsy, lsz, rfl, hst, hb, hx₁, hx₂, hy, hf,
    hz, h₁, h₂⟩ := MStep.of_left h
  obtain rfl : cy = none := hf
  have hx := hx₁.append hx₂
  refine ⟨u, v, rfl, hst.resolve_left (by simp), hb, (kept_output A I _).1.1 ⟨_, O, hx⟩,
    (kept_output A I _).1.1 ⟨_, Oy, hy⟩, (kept_output A I _).1.1 ⟨_, O', hz⟩, ?_, ?_⟩
  · rw [h₁, ← (kept_output A I _).2 _ O hx]
    simp
  · rw [h₂, ← (kept_output A I _).2 _ Oy hy, ← (kept_output A I _).2 _ O' hz]
    simp

omit [DecidablePred I] in
/-- Every input and cut whose whole and whose two chunks are completely tokenizable is read by an
accepting path of `P_O`. -/
theorem exists_poPath {u v : List α} (hu : u ≠ []) (hb : v.head? = some b)
    (hc : A.Complete (u ++ v)) (hcu : A.Complete u) (hcv : A.Complete v) :
    ∃ ls, A.POPath I b (marked u v) ls := by
  classical
  obtain ⟨lsx, O, hx⟩ := (kept_output A I _).1.2 hc
  obtain ⟨lsx₁, lsx₂, xm, -, hx₁, hx₂⟩ := hx.of_append
  obtain ⟨lsy, Oy, hy⟩ := (kept_output A I _).1.2 hcu
  obtain ⟨lsz, Oz, hz⟩ := (kept_output A I _).1.2 hcv
  obtain ⟨ls, hls, -, -⟩ := MStep.exists_path (fy := fun s : Set σ × Option (σ × Bool) ↦ s.2 = none)
    (ex := ([] : List (Out τ))) (ey := ([] : List (Out τ))) hu hb hx₁ hx₂ hy rfl hz
  exact ⟨ls, O, Oz, hls⟩

/-- **Theorem 5** (Exact decision), the reduction its proof rests on: `b` is safe modulo `I` exactly
when `P_L` and `P_R` accept nothing and every accepting path of `P_O` has equal outputs `h` and `g`.
-/
theorem safeMod_iff_products (A : Automaton α σ τ) (I : τ → Prop) [DecidablePred I] (b : α) :
    A.SafeMod I b ↔
      (∀ m, ¬ A.PLAccepts b m) ∧ (∀ m, ¬ A.PRAccepts b m) ∧
        ∀ m ls, A.POPath I b m ls → (ls.map Prod.fst).flatten = (ls.map Prod.snd).flatten := by
  have hchunks := (chunk_completeness A b).2
  constructor
  · intro hsafe
    obtain ⟨hL, hR⟩ := hchunks.1 fun w hc c h₀ h₁ h₂ ↦
      ⟨(hsafe w hc c h₀ h₁ h₂).1, (hsafe w hc c h₀ h₁ h₂).2.1⟩
    refine ⟨hL, hR, fun m ls hp ↦ ?_⟩
    obtain ⟨u, v, rfl, hu, hb, hc, -, -, hh, hg⟩ := hp.spec
    obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := cut_of_marked hu hb
    have := (hsafe _ hc _ h₀ h₁ h₂).2.2
    rw [h₃, h₄] at this
    rw [hh, hg, this, code_append]
  · rintro ⟨hL, hR, hO⟩ w hc c h₀ h₁ h₂
    obtain ⟨hcu, hcv⟩ := hchunks.2 ⟨hL, hR⟩ w hc c h₀ h₁ h₂
    refine ⟨hcu, hcv, ?_⟩
    obtain ⟨hu, hb⟩ := marked_of_cut h₀ h₁ h₂
    have hw : A.Complete (w.take c ++ w.drop c) := by rwa [List.take_append_drop]
    obtain ⟨ls, hp⟩ := exists_poPath (I := I) hu hb hw hcu hcv
    obtain ⟨u, v, hm, -, -, -, -, -, hh, hg⟩ := hp.spec
    obtain ⟨rfl, rfl⟩ := marked_inj hm
    have := hO _ ls hp
    rw [hh, hg, ← code_append, List.take_append_drop] at this
    exact code_injective this

end Products

/-!
### The token set `a`, `ab`, `b`, with `b` discarded

Cutting `ab` before `b` leaves two completely tokenizable chunks, so `P_L` and `P_R` reject the
marked input, and `P_O` reads it with two different outputs: `b` is not safe.
-/

namespace AB

open Examples Examples.Sym

/-- For the automaton of `a`, `ab` and `b` and the symbol `b`, neither `P_L` nor `P_R` accepts the
marked input `a # b`. -/
theorem products_reject :
    ¬ aut.PLAccepts b (marked [a] [b]) ∧ ¬ aut.PRAccepts b (marked [a] [b]) := by
  obtain ⟨hL, hR⟩ := (chunk_completeness aut b).1 [a] [b] (by simp) rfl
  exact ⟨fun h ↦ (hL.1 h).2 (by decide : aut.con [a] = 1), fun h ↦
    (hR.1 h).2 (by decide : aut.con [b] = 1)⟩

/-- `P_O` has an accepting path on `a # b` whose outputs are `z z K₂` for the whole scan and `z K₁`
for the split one. -/
theorem po_unequal :
    ∃ ls, aut.POPath Disc b (marked [a] [b]) ls ∧ (ls.map Prod.fst).flatten = [.z, .z, .K 2] ∧
      (ls.map Prod.snd).flatten = [.z, .K 1] := by
  obtain ⟨ls, hp⟩ := exists_poPath (A := aut) (I := Disc) (b := b)
    (u := [a]) (v := [b]) (by simp) rfl
    (by decide : aut.con [a, b] = 2) (by decide : aut.con [a] = 1) (by decide : aut.con [b] = 1)
  obtain ⟨u, v, hm, -, -, -, -, -, hh, hg⟩ := hp.spec
  obtain ⟨rfl, rfl⟩ := marked_inj hm
  refine ⟨ls, hp, ?_, ?_⟩
  · rw [hh]
    decide
  · rw [hg]
    decide

/-- The symbol `b` is not safe modulo the discarded `b`. -/
theorem not_safe_b : ¬ aut.SafeMod Disc b := by
  intro h
  obtain ⟨-, -, hO⟩ := (safeMod_iff_products aut Disc b).1 h
  obtain ⟨ls, hp, h₁, h₂⟩ := po_unequal
  have := hO _ ls hp
  rw [h₁, h₂] at this
  exact absurd this (by decide)

end AB

/-!
### The single token `ab`

Cutting `ab` before `b` leaves two chunks neither of which tokenizes: both products accept `a # b`.
-/

namespace Single

open Examples Examples.Sym

/-- The automaton of the single token `ab`. -/
def aut : Automaton Sym (Fin 3) ℕ where
  init := 0
  step
    | 0, a => some 1
    | 1, b => some 2
    | _, _ => none
  accept
    | 2 => some 1
    | _ => none

/-- For the automaton of the single token `ab` and the symbol `b`, both `P_L` and `P_R` accept the
marked input `a # b`. -/
theorem products_accept : aut.PLAccepts b (marked [a] [b]) ∧ aut.PRAccepts b (marked [a] [b]) := by
  obtain ⟨hL, hR⟩ := (chunk_completeness aut b).1 [a] [b] (by simp) rfl
  exact ⟨hL.2 ⟨(by decide : aut.con [a, b] = 2), (by decide : aut.con [a] ≠ 1)⟩,
    hR.2 ⟨(by decide : aut.con [a, b] = 2), (by decide : aut.con [b] ≠ 1)⟩⟩

/-- `P_L` reads only marked inputs: it rejects `ab` without a mark. -/
theorem pl_rejects_unmarked : ¬ aut.PLAccepts b [some a, some b] := by
  intro h
  obtain ⟨u, v, hm, -⟩ := plAccepts_iff.1 h
  have : none ∈ [some a, some b] := by
    rw [hm]
    simp [marked]
  simp at this

end Single

end Automaton

end SplitPoints
