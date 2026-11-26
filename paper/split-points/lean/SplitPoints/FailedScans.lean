module

public import SplitPoints.CompleteScans

/-!
# Lemma 5, the failed scans

Section 5.4, Lemma 5 (Failed scans): the automaton `F` that follows `S` up to a guessed last token
boundary and then checks, along the rest of the input, that the scanner finds no further token. It
accepts exactly the words the scanner does not tokenize completely.
-/

@[expose] public section

namespace SplitPoints

universe u v w

/-- The states of `F`: the states of `S`, and the failure states `(O, q, fail)` with `none` for `⊥`.
-/
inductive FState (σ : Type v)
  | scan (s : Set σ × Option σ)
  | fail (O : Set σ) (q : Option σ)

namespace Automaton

variable {α : Type u} {σ : Type v} {τ : Type w} (A : Automaton α σ τ)

/-- The token component of a failure successor on `a`: `⊥` when `δ⁺(q, a)` is undefined, with `⊥`
fixed, and `δ⁺(q, a)` when it is defined and does not accept. When it accepts there is no successor.
-/
def FailNext (q : Option σ) (a : α) (q' : Option σ) : Prop :=
  (q' = none ∧ ∀ p, q = some p → ¬ A.LiveDefined p a) ∨
    ∃ p r, q = some p ∧ A.step p a = some r ∧ A.Live r ∧ ¬ A.Accepting r ∧ q' = some r

/-- The transitions of `F`: those of `S` among the states of `S`; from `(O, fresh)` into failure,
reading from `q₀`; and among the failure states. In the last two no member of `O'` may accept. -/
def FStep : FState σ → α → FState σ → Prop
  | .scan s, a, .scan s' => A.SStep s a s'
  | .scan s, a, .fail O' q' =>
    s.2 = none ∧ (∀ r ∈ A.oblStep s.1 a, ¬ A.Accepting r) ∧
      O' = A.oblStep s.1 a ∧ A.FailNext (some A.init) a q'
  | .fail O q, a, .fail O' q' =>
    (∀ r ∈ A.oblStep O a, ¬ A.Accepting r) ∧ O' = A.oblStep O a ∧ A.FailNext q a q'
  | .fail _ _, _, .scan _ => False

/-- A run of `F` with the states it enters. -/
abbrev FPath (f : FState σ) (w : List α) (tr : List (FState σ)) (f' : FState σ) : Prop :=
  Path A.FStep f w tr f'

/-- `F` accepts `w`: a run from `(∅, fresh)` ends in a failure state. -/
def FAccepts (w : List α) : Prop := ∃ tr O q, A.FPath (.scan (∅, none)) w tr (.fail O q)

variable {A}

/-- Every failure state `F` enters has `q ∈ Q⁺` non-accepting or `q = ⊥`. -/
theorem FStep.fail_state {f : FState σ} {a : α} {O : Set σ} {q : σ}
    (h : A.FStep f a (.fail O (some q))) :
    A.Live q ∧ ¬ A.Accepting q := by
  have key : ∀ q₀ : Option σ, A.FailNext q₀ a (some q) → A.Live q ∧ ¬ A.Accepting q := by
    rintro q₀ (⟨h, -⟩ | ⟨p, r, -, -, hl, hn, h⟩)
    · cases h
    · cases h
      exact ⟨hl, hn⟩
  cases f with
  | scan s => exact key _ h.2.2.2
  | fail O₀ q₀ => exact key _ h.2.2

/-- When `q'` is a failure successor of `q` on `a` and is `⊥` or quiet along `x`, then `q` is `⊥` or
quiet along `a :: x`. -/
theorem FailNext.quiet {q q' : Option σ} {a : α} {x : List α} (h : A.FailNext q a q')
    (hq : ∀ r, q' = some r → A.Quiet r x) : ∀ p, q = some p → A.Quiet p (a :: x) := by
  rintro p rfl
  rw [quiet_cons_iff]
  intro r hr hlive
  rcases h with ⟨-, h⟩ | ⟨p', r', hp, hr', -, hn, rfl⟩
  · exact absurd ⟨r, hr, hlive⟩ (h p rfl)
  · cases hp
    rw [hr] at hr'
    cases hr'
    exact ⟨hn, hq r rfl⟩

/-- When `q` is `⊥` or quiet along `a :: x`, it has a failure successor on `a` that is `⊥` or quiet
along `x`. -/
theorem exists_failNext {q : Option σ} {a : α} {x : List α}
    (hq : ∀ p, q = some p → A.Quiet p (a :: x)) :
    ∃ q', A.FailNext q a q' ∧ ∀ r, q' = some r → A.Quiet r x := by
  by_cases h : ∃ p, q = some p ∧ A.LiveDefined p a
  · obtain ⟨p, rfl, r, hr, hlive⟩ := h
    obtain ⟨hn, hx⟩ := quiet_cons_iff.1 (hq p rfl) r hr hlive
    refine ⟨some r, Or.inr ⟨p, r, rfl, hr, hlive, hn, rfl⟩, fun r' hr' ↦ ?_⟩
    cases hr'
    exact hx
  · exact ⟨none, Or.inl ⟨rfl, fun p hp hd ↦ h ⟨p, hp, hd⟩⟩, fun r hr ↦ by cases hr⟩

/-- The scanner halts at once on `x` exactly when no run in `A⁺` from `q₀` accepts along `x`. -/
theorem quiet_init_iff {x : List α} : A.Quiet A.init x ↔ ∀ n t, ¬ A.Match x n t := by
  constructor
  · rintro h n t ⟨hn, hlen, qa, hrun, hacc⟩
    refine h _ (List.take_prefix n x) ?_ qa
      (liveRun_of_run A.reachable_init hrun (Accepting.coAcc ⟨t, hacc⟩)) ⟨t, hacc⟩
    intro h0
    have := congrArg List.length h0
    rw [List.length_take, List.length_nil] at this
    omega
  · rintro h y hy hne r hr ⟨t, ht⟩
    refine h y.length t ⟨List.length_pos_of_ne_nil hne, hy.length_le, r, ?_, ht⟩
    rw [← List.prefix_iff_eq_take.1 hy]
    exact hr.run

/-- A run among the failure states ends in a failure state, and along it neither an obligation nor
the failure path accepts. -/
theorem FPath.of_fail {v : List α} {O : Set σ} {q : Option σ} {tr : List (FState σ)} {f : FState σ}
    (h : A.FPath (.fail O q) v tr f) :
    (∃ O' q', f = .fail O' q') ∧ (∀ o ∈ O, A.Quiet o v) ∧ ∀ p, q = some p → A.Quiet p v := by
  induction v generalizing O q tr with
  | nil =>
    obtain ⟨-, rfl⟩ := Path.nil_iff.1 h
    exact ⟨⟨O, q, rfl⟩, fun o _ ↦ quiet_nil o, fun p _ ↦ quiet_nil p⟩
  | cons a v ih =>
    obtain ⟨m, tr', rfl, hstep, hrest⟩ := Path.cons_iff.1 h
    cases m with
    | scan s => exact hstep.elim
    | fail O₂ q₂ =>
      obtain ⟨hprov, rfl, hnext⟩ := hstep
      obtain ⟨hf, hO, hq⟩ := ih hrest
      exact ⟨hf, quiet_of_oblStep hprov hO, hnext.quiet hq⟩

/-- A run of `F` into a failure state follows `S` to a fresh state, enters failure on the next
symbol and stays among the failure states. -/
theorem FPath.split {w : List α} {s : Set σ × Option σ} {tr : List (FState σ)} {O' : Set σ}
    {q' : Option σ} (h : A.FPath (.scan s) w tr (.fail O' q')) :
    ∃ u a v trS O Of qf tr₂, w = u ++ a :: v ∧ A.SPath s u trS (O, none) ∧
      A.FStep (.scan (O, none)) a (.fail Of qf) ∧ A.FPath (.fail Of qf) v tr₂ (.fail O' q') := by
  induction w generalizing s tr with
  | nil =>
    have := (Path.nil_iff.1 h).2
    cases this
  | cons a w ih =>
    obtain ⟨m, tr', rfl, hstep, hrest⟩ := Path.cons_iff.1 h
    cases m with
    | scan s₂ =>
      obtain ⟨u, c, v, trS, O, Of, qf, tr₂, rfl, hp, he, hf⟩ := ih hrest
      exact ⟨a :: u, c, v, s₂ :: trS, O, Of, qf, tr₂, rfl, Path.cons hstep hp, he, hf⟩
    | fail Of qf =>
      obtain ⟨O, q⟩ := s
      obtain rfl : q = none := hstep.1
      exact ⟨[], a, w, [], O, Of, qf, tr', rfl, Path.nil _, hstep, hrest⟩

/-- A run of `S` is a run of `F` among the states of `S`. -/
theorem FPath.of_spath {s s' : Set σ × Option σ} {u : List α} {tr : List (Set σ × Option σ)}
    (h : A.SPath s u tr s') : A.FPath (.scan s) u (tr.map .scan) (.scan s') := by
  induction h with
  | nil s => exact Path.nil _
  | cons hstep _ ih => exact Path.cons hstep ih

/-- Failure states continue along any word on which neither the obligations nor the failure path
accept. -/
theorem exists_fail_path (v : List α) : ∀ (O : Set σ) (q : Option σ), (∀ o ∈ O, A.Quiet o v) →
    (∀ p, q = some p → A.Quiet p v) → ∃ tr O' q', A.FPath (.fail O q) v tr (.fail O' q') := by
  induction v with
  | nil => exact fun O q _ _ ↦ ⟨[], O, q, Path.nil _⟩
  | cons a v ih =>
    intro O q hO hq
    obtain ⟨q₂, hnext, hq₂⟩ := exists_failNext hq
    have hobl : ∀ r ∈ A.oblStep O a, ¬ A.Accepting r ∧ A.Quiet r v := by
      rintro r ⟨o, ho, hr, hrl⟩
      exact quiet_cons_iff.1 (hO o ho) r hr hrl
    obtain ⟨tr, O', q', hp⟩ := ih (A.oblStep O a) q₂ (fun r hr ↦ (hobl r hr).2) hq₂
    have hstep : A.FStep (.fail O q) a (.fail (A.oblStep O a) q₂) :=
      ⟨fun r hr ↦ (hobl r hr).1, rfl, hnext⟩
    exact ⟨_, O', q', Path.cons hstep hp⟩

/-- **Lemma 5** (Failed scans). `F` accepts exactly the words the scanner does not tokenize
completely. -/
theorem failed_scans (A : Automaton α σ τ) (w : List α) : A.FAccepts w ↔ A.con w < w.length := by
  constructor
  · rintro ⟨tr, O', q', h⟩
    obtain ⟨u, a, v, trS, O, Of, qf, tr₂, rfl, hp, ⟨-, hprov, rfl, hnext⟩, hf⟩ := FPath.split h
    obtain ⟨-, hO, hq⟩ := FPath.of_fail hf
    obtain ⟨htok, hc, -⟩ := SPath.sound u (a :: v) hp (quiet_of_oblStep hprov hO)
    have hnil : A.tok (a :: v) = [] :=
      tok_of_no_match (quiet_init_iff.1 (hnext.quiet hq A.init rfl))
    have hcu : A.con u = u.length := hc
    rw [con, htok, hnil, List.append_nil, ← con, hcu]
    simp
  · intro hlt
    have hle := con_le_length (A := A) w
    have hulen : (w.take (A.con w)).length = A.con w := by rw [List.length_take]; omega
    have htu : A.tok (w.take (A.con w)) = A.tok w :=
      tok_prefix_of_con_le (List.take_prefix _ _) (by omega)
    have htv : A.tok (w.drop (A.con w)) = [] := by
      have := tok_drop (A := A) w (A.tok w).length
      rw [offs_length, List.drop_length] at this
      exact this.symm
    have hc : A.Complete (w.take (A.con w)) := by rw [Complete, con, htu, ← con, hulen]
    obtain ⟨trS, O₁, hp, hO₁⟩ := exists_spath (w.drop (A.con w)) (w.take (A.con w)) ∅ hc
      (by rw [List.take_append_drop, htu, htv, List.append_nil])
        (fun o ho ↦ absurd ho (Set.notMem_empty o))
    have hinit : A.Quiet A.init (w.drop (A.con w)) := quiet_init_iff.2 (tok_eq_nil_iff.1 htv)
    obtain ⟨a, v, hv⟩ : ∃ a v, w.drop (A.con w) = a :: v := by
      cases hd : w.drop (A.con w) with
      | nil =>
        have := congrArg List.length hd
        rw [List.length_drop, List.length_nil] at this
        omega
      | cons a v => exact ⟨a, v, rfl⟩
    rw [hv] at hO₁ hinit
    obtain ⟨q₂, hnext, hq₂⟩ :=
      exists_failNext (q := some A.init) (fun p hp ↦ Option.some.inj hp ▸ hinit)
    have hobl : ∀ r ∈ A.oblStep O₁ a, ¬ A.Accepting r ∧ A.Quiet r v := by
      rintro r ⟨o, ho, hr, hrl⟩
      exact quiet_cons_iff.1 (hO₁ o ho) r hr hrl
    obtain ⟨tr₂, O', q', hf⟩ :=
      exists_fail_path v (A.oblStep O₁ a) q₂ (fun r hr ↦ (hobl r hr).2) hq₂
    have hstep : A.FStep (.scan (O₁, none)) a (.fail (A.oblStep O₁ a) q₂) :=
      ⟨rfl, fun r hr ↦ (hobl r hr).1, rfl, hnext⟩
    have hpath := Path.append (FPath.of_spath hp) (Path.cons hstep hf)
    rw [← hv, List.take_append_drop] at hpath
    exact ⟨_, O', q', hpath⟩

/-- `F` accepts exactly the complement of what `S` accepts. -/
theorem fAccepts_iff_not_complete (A : Automaton α σ τ) (w : List α) :
    A.FAccepts w ↔ ¬ A.Complete w := by
  have := con_le_length (A := A) w
  rw [failed_scans, Complete]
  omega

/-! ### The token set `a`, `ab`, `b` -/

namespace AB

open Examples Examples.Sym

/-- `F` enters failure on `c` at once, since `δ(q₀, c)` is undefined. -/
theorem enter_failure_c : aut.FStep (.scan (∅, none)) c (.fail (aut.oblStep ∅ c) none) :=
  ⟨rfl, oblStep_empty c, rfl, Or.inl ⟨rfl, fun p hp ⟨r, hr, _⟩ ↦ by cases hp; cases hr⟩⟩

/-- `F` has no failure successor on `a` from the initial state, since `δ⁺(q₀, a)` accepts. -/
theorem no_failure_a (O : Set Q) (q : Option Q) : ¬ aut.FStep (.scan (∅, none)) a (.fail O q) := by
  rintro ⟨-, -, -, ⟨-, h⟩ | ⟨p, r, hp, hr, -, hn, -⟩⟩
  · exact h .q0 rfl ⟨.qa, rfl, live_qa⟩
  · cases hp
    cases hr
    exact hn ⟨1, rfl⟩

/-- `F` accepts `c` and `ac`, on which the scanner halts early, and rejects `ab`, `ba` and the empty
word. -/
theorem accepts_and_rejects :
    aut.FAccepts [c] ∧ aut.FAccepts [a, c] ∧ ¬ aut.FAccepts [a, b] ∧
      ¬ aut.FAccepts [b, a] ∧ ¬ aut.FAccepts [] :=
  ⟨⟨_, _, _, Path.cons enter_failure_c (Path.nil _)⟩,
    (failed_scans aut [a, c]).2 (by decide : aut.con [a, c] < 2),
    fun h ↦ absurd ((failed_scans aut [a, b]).1 h) (by decide : ¬ aut.con [a, b] < 2),
    fun h ↦ absurd ((failed_scans aut [b, a]).1 h) (by decide : ¬ aut.con [b, a] < 2),
    fun h ↦ absurd ((failed_scans aut []).1 h) (by decide : ¬ aut.con [] < 0)⟩

end AB

end Automaton

end SplitPoints
