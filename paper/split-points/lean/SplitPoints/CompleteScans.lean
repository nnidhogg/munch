module

public import Mathlib.Data.Set.Insert
public import SplitPoints.Examples

/-!
# Lemma 4, the complete scans

Section 5.4, Lemma 4 (Complete scans): the nondeterministic automaton `S` that guesses where each
token ends and keeps the match path of every committed token as an obligation. It accepts exactly
the completely tokenizable words, and an accepting run moves to fresh exactly at the positive token
boundaries.

The automaton is relational: a step relation on states `(O, q)` and paths over a word that record
the states entered. The obligations are an arbitrary set of states, so nothing here uses finiteness.
-/

@[expose] public section

namespace SplitPoints

universe u v w x

/-- A path of a transition relation from `s` to `s'` reading `w`; `tr` lists the states entered, one
per symbol, so that `tr[i]` is the state after `i + 1` symbols. -/
inductive Path {α : Type u} {S : Type x} (step : S → α → S → Prop) : S → List α → List S → S → Prop
  | nil (s : S) : Path step s [] [] s
  | cons {s m s' : S} {a : α} {w : List α} {tr : List S} :
      step s a m → Path step m w tr s' → Path step s (a :: w) (m :: tr) s'

namespace Path

variable {α : Type u} {S : Type x} {step : S → α → S → Prop}

/-- A path lists one entered state per symbol read. -/
theorem length_eq {s s' : S} {w : List α} {tr : List S} (h : Path step s w tr s') :
    tr.length = w.length := by
  induction h with
  | nil s => rfl
  | cons _ _ ih => simp [ih]

/-- A path reading the empty word enters no state and ends where it starts. -/
theorem nil_iff {s s' : S} {tr : List S} : Path step s ([] : List α) tr s' ↔ tr = [] ∧ s = s' :=
  ⟨fun h ↦ by cases h; exact ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ Path.nil s⟩

/-- A path from `s` reading `a :: w` is a step from `s` on `a` into some `m`, the first state
entered, followed by a path from `m` reading `w`. -/
theorem cons_iff {s s' : S} {a : α} {w : List α} {tr : List S} :
    Path step s (a :: w) tr s' ↔ ∃ m tr', tr = m :: tr' ∧ step s a m ∧ Path step m w tr' s' :=
  ⟨fun h ↦ by cases h with | cons h1 h2 => exact ⟨_, _, rfl, h1, h2⟩,
    fun ⟨_, _, h, h1, h2⟩ ↦ h ▸ Path.cons h1 h2⟩

/-- A path reading `u` from `s` to `m` and a path reading `v` from `m` to `s'` compose to a path
reading `u ++ v` from `s` to `s'` that enters the states of both. -/
theorem append {s m s' : S} {u v : List α} {tr₁ tr₂ : List S} (h₁ : Path step s u tr₁ m)
    (h₂ : Path step m v tr₂ s') : Path step s (u ++ v) (tr₁ ++ tr₂) s' := by
  induction h₁ with
  | nil s => exact h₂
  | cons hs _ ih => exact Path.cons hs (ih h₂)

/-- A path reading `u ++ v` splits into a path reading `u` and a path reading `v` from where the
first ends, with its entered states split accordingly. -/
theorem of_append {s s' : S} {u v : List α} {tr : List S} (h : Path step s (u ++ v) tr s') :
    ∃ tr₁ tr₂ m, tr = tr₁ ++ tr₂ ∧ Path step s u tr₁ m ∧ Path step m v tr₂ s' := by
  induction u generalizing s tr with
  | nil => exact ⟨[], tr, s, rfl, Path.nil s, h⟩
  | cons a u ih =>
    obtain ⟨m, tr', rfl, hs, h'⟩ := cons_iff.1 h
    obtain ⟨tr₁, tr₂, m', rfl, h₁, h₂⟩ := ih h'
    exact ⟨m :: tr₁, tr₂, m', rfl, Path.cons hs h₁, h₂⟩

/-- The last state of the trace is the end of the path. -/
theorem getElem?_last {s s' : S} {w : List α} {tr : List S} (h : Path step s w tr s') :
    (s :: tr)[w.length]? = some s' := by
  induction h with
  | nil s => rfl
  | cons _ _ ih => simpa using ih

end Path

namespace Automaton

variable {α : Type u} {σ : Type v} {τ : Type w} (A : Automaton α σ τ)

/-- `O'`: the images of the obligations under `δ⁺` on `a`, where defined. -/
def oblStep (O : Set σ) (a : α) : Set σ := {r | ∃ o ∈ O, A.step o a = some r ∧ A.Live r}

/-- No run in `A⁺` from `p` along a nonempty prefix of `x` ends in an accepting state. -/
def Quiet (p : σ) (x : List α) : Prop :=
  ∀ y, y <+: x → y ≠ [] → ∀ r, A.LiveRun p y r → ¬ A.Accepting r

/-- The transitions of `S` on `a` from `(O, q)`, with `none` for fresh: no member of `O'` accepts,
`p` is `q₀` when `q` is fresh and `q` otherwise, `q' = δ⁺(p, a)` is defined, and the successor is
`(O', q')` or, when `τ(q')` is defined, `(O' ∪ {q'}, fresh)`. -/
def SStep (s : Set σ × Option σ) (a : α) (s' : Set σ × Option σ) : Prop :=
  (∀ r ∈ A.oblStep s.1 a, ¬ A.Accepting r) ∧
    ∃ q', A.step (s.2.getD A.init) a = some q' ∧ A.Live q' ∧
      (s' = (A.oblStep s.1 a, some q') ∨ A.Accepting q' ∧ s' = (insert q' (A.oblStep s.1 a), none))

/-- A run of `S` with the states it enters. -/
abbrev SPath (s : Set σ × Option σ) (w : List α) (tr : List (Set σ × Option σ))
    (s' : Set σ × Option σ) :
    Prop :=
  Path A.SStep s w tr s'

/-- `S` accepts `w`: a run from `(∅, fresh)` ends in a fresh state. -/
def SAccepts (w : List α) : Prop := ∃ tr O, A.SPath (∅, none) w tr (O, none)

variable {A}

/-- Every state is quiet along the empty word. -/
theorem quiet_nil (p : σ) : A.Quiet p [] := fun _ hy hne ↦ absurd (List.prefix_nil.1 hy) hne

/-- A state `p` is quiet along `a :: x` exactly when every live target `r` of the transition from
`p` on `a` is not accepting and is quiet along `x`. -/
theorem quiet_cons_iff {p : σ} {a : α} {x : List α} :
    A.Quiet p (a :: x) ↔ ∀ r, A.step p a = some r → A.Live r → ¬ A.Accepting r ∧ A.Quiet r x := by
  constructor
  · intro h r hr hlive
    refine ⟨h [a] ⟨x, rfl⟩ (by simp) r ⟨r, hr, hlive, rfl⟩, fun y hy hne r' hr' ↦ ?_⟩
    exact h (a :: y) ((List.prefix_cons_inj a).2 hy) (by simp) r' ⟨r, hr, hlive, hr'⟩
  · intro h y hy hne r hr
    cases y with
    | nil => exact absurd rfl hne
    | cons c y =>
      obtain ⟨rfl, hy'⟩ := List.cons_prefix_cons.1 hy
      obtain ⟨r₁, hr₁, hlive, hrun⟩ := hr
      rcases eq_or_ne y [] with rfl | hne'
      · obtain rfl : r₁ = r := hrun
        exact (h r₁ hr₁ hlive).1
      · exact (h r₁ hr₁ hlive).2 y hy' hne' r hrun

/-- When no member of `O'`, the image of `O` on `a`, accepts and every member of `O'` is quiet along
`x`, every member of `O` is quiet along `a :: x`. -/
theorem quiet_of_oblStep {O : Set σ} {a : α} {x : List α}
    (hprov : ∀ r ∈ A.oblStep O a, ¬ A.Accepting r) (hq : ∀ r ∈ A.oblStep O a, A.Quiet r x) :
    ∀ o ∈ O, A.Quiet o (a :: x) := fun o ho ↦
  quiet_cons_iff.2 fun r hr hlive ↦ ⟨hprov r ⟨o, ho, hr, hlive⟩, hq r ⟨o, ho, hr, hlive⟩⟩

/-- A transition of `S` carries quiet obligations backwards: if the obligations after it never
accept along `x`, those before it never accept along `a :: x`. -/
theorem SStep.quiet {s s' : Set σ × Option σ} {a : α} {x : List α} (h : A.SStep s a s')
    (hq : ∀ o ∈ s'.1, A.Quiet o x) : ∀ o ∈ s.1, A.Quiet o (a :: x) := by
  obtain ⟨hprov, q', -, -, hs⟩ := h
  refine quiet_of_oblStep hprov fun r hr ↦ hq r ?_
  rcases hs with rfl | ⟨-, rfl⟩
  · exact hr
  · exact Set.mem_insert_of_mem _ hr

/-- Along a run of `S` no obligation accepts after a further symbol, and the obligations are carried
to its end. -/
theorem SPath.quiet {s s' : Set σ × Option σ} {u v : List α} {tr : List (Set σ × Option σ)}
    (h : A.SPath s u tr s') (hq : ∀ o ∈ s'.1, A.Quiet o v) : ∀ o ∈ s.1, A.Quiet o (u ++ v) := by
  induction h with
  | nil s => exact hq
  | cons hstep _ ih => exact SStep.quiet hstep (ih hq)

/-- An accepted prefix whose end state never accepts again along the rest of the input is the
longest match. -/
theorem longestMatch_of_quiet {u x : List α} {qa : σ} {t : τ} (hu : u ≠ [])
    (hrun : A.run A.init u = some qa) (hacc : A.accept qa = some t) (hq : A.Quiet qa x) :
    A.LongestMatch (u ++ x) u.length t := by
  refine ⟨⟨List.length_pos_of_ne_nil hu, by simp, qa, by simpa using hrun, hacc⟩, fun m t' hm ↦ ?_⟩
  by_contra hlt
  obtain ⟨_, hmlen, qa', hrun', hacc'⟩ := hm
  have htake : (u ++ x).take m = u ++ x.take (m - u.length) := by
    rw [List.take_append, List.take_of_length_le (by omega)]
  rw [htake] at hrun'
  obtain ⟨r, hr, hr'⟩ := A.run_append_eq_some.1 hrun'
  rw [hrun] at hr
  cases hr
  have hne : x.take (m - u.length) ≠ [] := by
    intro h
    have := congrArg List.length h
    rw [List.length_take, List.length_nil] at this
    rw [List.length_append] at hmlen
    omega
  exact hq _ (List.take_prefix _ _) hne qa'
    (liveRun_of_run ⟨u, hrun⟩ hr' (Accepting.coAcc ⟨t', hacc'⟩)) ⟨t', hacc'⟩

/-- The end state of a longest match never accepts again along the rest of the input. -/
theorem quiet_of_longestMatch {w : List α} {n : ℕ} {t : τ} {qa : σ} (hl : A.LongestMatch w n t)
    (hrun : A.run A.init (w.take n) = some qa) : A.Quiet qa (w.drop n) := by
  rintro y ⟨s, hs⟩ hne r hr ⟨t', ht'⟩
  have hn := hl.1.le_length
  have hpos := hl.1.pos
  have hw : w = (w.take n ++ y) ++ s := by rw [List.append_assoc, hs, List.take_append_drop]
  have hlen := congrArg List.length hw
  simp only [List.length_append, List.length_take] at hlen
  have hm : A.Match w (n + y.length) t' := by
    refine ⟨by omega, by omega, r, ?_, ht'⟩
    rw [hw, List.take_left' (by simp [hn])]
    exact A.run_append_eq_some.2 ⟨qa, hrun, hr.run⟩
  have := hl.2 _ _ hm
  have := List.length_pos_of_ne_nil hne
  omega

/-- When the scanner's first token on `w` is `(t, n)`, the longest match at the start of `w` has
length `n` and kind `t`, and the remaining tokens are those of `w` with its first `n` symbols
dropped. -/
theorem longestMatch_of_tok_cons {w : List α} {n : ℕ} {t : τ} {ts : List (τ × ℕ)}
    (h : A.tok w = (t, n) :: ts) :
    A.LongestMatch w n t ∧ ts = A.tok (w.drop n) := by
  rcases A.tok_cases w with ⟨htok, _⟩ | ⟨n', t', hl, htok⟩
  · rw [htok] at h
    cases h
  · rw [htok] at h
    cases h
    exact ⟨hl, rfl⟩

/-- The boundaries of a scan that starts with a token of length `n` are `0` and the boundaries of
the rest, shifted by `n`. -/
theorem boundary_iff_of_longestMatch {w : List α} {n : ℕ} {t : τ} (hl : A.LongestMatch w n t)
    (j : ℕ) :
    A.Boundary w j ↔ j = 0 ∨ ∃ s, A.Boundary (w.drop n) s ∧ j = n + s := by
  constructor
  · rintro ⟨k, rfl⟩
    cases k with
    | zero => exact Or.inl (offs_zero w)
    | succ k => exact Or.inr ⟨_, ⟨k, rfl⟩, offs_succ hl k⟩
  · rintro (rfl | ⟨s, hs, rfl⟩)
    · exact boundary_zero w
    · exact hs.shift hl

/-- A run of `S` that ends fresh on a nonempty word splits at its first move to fresh: before it the
run stays inside one token, whose match path ends in an accepting state that joins the obligations.
-/
theorem SPath.first_fresh {u : List α} {O O' : Set σ} {q : Option σ} {tr : List (Set σ × Option σ)}
    (h : A.SPath (O, q) u tr (O', none)) (hne : u ≠ []) :
    ∃ u₁ u₂ tr₁ tr₂ Om qa, u = u₁ ++ u₂ ∧ tr = tr₁ ++ tr₂ ∧ u₁ ≠ [] ∧
      A.SPath (O, q) u₁ tr₁ (Om, none) ∧
      (∀ i, i + 1 < u₁.length → ∀ O'', tr₁[i]? ≠ some (O'', none)) ∧
      A.run (q.getD A.init) u₁ = some qa ∧ A.Accepting qa ∧ qa ∈ Om ∧
        A.SPath (Om, none) u₂ tr₂ (O', none) := by
  induction u generalizing O q tr with
  | nil => exact absurd rfl hne
  | cons a u ih =>
    obtain ⟨m, tr', rfl, hstep, hrest⟩ := Path.cons_iff.1 h
    obtain ⟨hprov, q', hq', hlive, hm⟩ := hstep
    rcases hm with rfl | ⟨hacc, rfl⟩
    · rcases eq_or_ne u [] with rfl | hne'
      · have := (Path.nil_iff.1 hrest).2
        cases this
      · obtain ⟨u₁, u₂, tr₁, tr₂, Om, qa, rfl, rfl, -, hp₁, hnf, hrun,
          hacc, hmem, hp₂⟩ := ih hrest hne'
        refine ⟨a :: u₁, u₂, _ :: tr₁, tr₂, Om, qa, rfl, rfl, by simp,
          Path.cons ⟨hprov, q', hq', hlive, Or.inl rfl⟩ hp₁, ?_, ?_, hacc, hmem, hp₂⟩
        · intro i hi O''
          cases i with
          | zero => simp
          | succ i =>
            rw [List.getElem?_cons_succ]
            exact hnf i (by simpa using hi) O''
        · exact A.run_cons_eq_some.2 ⟨q', hq', hrun⟩
    · refine ⟨[a], u, [_], tr', _, q', rfl, rfl, by simp,
        Path.cons ⟨hprov, q', hq', hlive, Or.inr ⟨hacc, rfl⟩⟩ (Path.nil _), ?_, ?_, hacc,
        Set.mem_insert _ _, hrest⟩
      · intro i hi
        simp at hi
      · exact A.run_cons_eq_some.2 ⟨q', hq', rfl⟩

/-- Soundness of `S`, in the form that also serves the failed scans: a run between fresh states on
`u` whose final obligations never accept along `v` commits exactly the tokens the scanner emits on
`u` inside `u ++ v`, and it moves to fresh exactly at the positive boundaries of `u`. -/
theorem SPath.sound (u : List α) {O O' : Set σ} {tr : List (Set σ × Option σ)} (v : List α)
    (hp : A.SPath (O, none) u tr (O', none)) (hq : ∀ o ∈ O', A.Quiet o v) :
    A.tok (u ++ v) = A.tok u ++ A.tok v ∧ A.Complete u ∧
      ∀ i, (∃ O'', tr[i]? = some (O'', none)) ↔ A.Boundary u (i + 1) := by
  induction hlen : u.length using Nat.strongRecOn generalizing u O tr with
  | _ len ih =>
    rcases eq_or_ne u [] with rfl | hne
    · obtain ⟨rfl, -⟩ := Path.nil_iff.1 hp
      refine ⟨by simp, by simp [Complete, con], fun i ↦ ⟨?_, fun h ↦ ?_⟩⟩
      · rintro ⟨_, h⟩
        simp at h
      · have := h.le_con
        simp [con] at this
    · obtain ⟨u₁, u₂, tr₁, tr₂, Om, qa, rfl, rfl, hne₁, hp₁, hnf, hrun, ⟨t, hacc⟩, hmem, hp₂⟩ :=
        SPath.first_fresh hp hne
      have hpos := List.length_pos_of_ne_nil hne₁
      have hl : A.LongestMatch (u₁ ++ (u₂ ++ v)) u₁.length t :=
        longestMatch_of_quiet hne₁ hrun hacc (SPath.quiet hp₂ hq qa hmem)
      have hl' : A.LongestMatch (u₁ ++ u₂) u₁.length t :=
        hl.to_prefix ⟨v, by simp⟩ (by simp)
      obtain ⟨ih₁, ih₂, ih₃⟩ := ih u₂.length (by simp at hlen; omega) u₂ hp₂ rfl
      have htok : A.tok (u₁ ++ u₂) = (t, u₁.length) :: A.tok u₂ := by
        rw [tok_of_longestMatch hl', List.drop_left]
      refine ⟨?_, ?_, fun i ↦ ?_⟩
      · rw [List.append_assoc, tok_of_longestMatch hl, List.drop_left, ih₁, htok, List.cons_append]
      · have h₂ : A.con u₂ = u₂.length := ih₂
        rw [Complete, con, htok, lens_cons, List.length_append]
        exact congrArg (u₁.length + ·) h₂
      · rw [boundary_iff_of_longestMatch hl', List.drop_left]
        have hl₁ := Path.length_eq hp₁
        rcases Nat.lt_trichotomy (i + 1) u₁.length with h | h | h
        · rw [List.getElem?_append_left (by omega)]
          constructor
          · rintro ⟨O'', h'⟩
            exact absurd h' (hnf i h O'')
          · rintro (h0 | ⟨s, -, hs⟩) <;> omega
        · have hlast := Path.getElem?_last hp₁
          rw [← h, List.getElem?_cons_succ] at hlast
          rw [List.getElem?_append_left (by omega), hlast]
          exact ⟨fun _ ↦ Or.inr ⟨0, boundary_zero _, by omega⟩, fun _ ↦ ⟨Om, rfl⟩⟩
        · rw [List.getElem?_append_right (by omega), hl₁, ih₃ (i - u₁.length)]
          constructor
          · intro hb
            exact Or.inr ⟨_, hb, by omega⟩
          · rintro (h0 | ⟨s, hs, hs'⟩)
            · omega
            · have : s = i - u₁.length + 1 := by omega
              exact this ▸ hs

/-- A run of `S` inside one token: along an accepted nonempty word `u` whose end state never accepts
along `x`, with obligations that never accept along `u ++ x`, the run continues inside the token and
moves to fresh at its end, and the obligations it ends with never accept along `x`. -/
theorem exists_token_path (x : List α) (qa : σ) (hacc : A.Accepting qa) (hqa : A.Quiet qa x) :
    ∀ (u : List α) (O : Set σ) (q : Option σ), u ≠ [] → A.Reachable (q.getD A.init) →
      A.run (q.getD A.init) u = some qa → (∀ o ∈ O, A.Quiet o (u ++ x)) →
      ∃ tr O₁, A.SPath (O, q) u tr (O₁, none) ∧ ∀ o ∈ O₁, A.Quiet o x := by
  intro u
  induction u with
  | nil => exact fun _ _ h ↦ absurd rfl h
  | cons a u ih =>
    intro O q _ hreach hrun hO
    obtain ⟨q₁, hstep, hrun'⟩ := A.run_cons_eq_some.1 hrun
    have hlive : A.Live q₁ := ⟨hreach.step hstep, CoAcc.of_run hrun' hacc.coAcc⟩
    have hobl : ∀ r ∈ A.oblStep O a, ¬ A.Accepting r ∧ A.Quiet r (u ++ x) := by
      rintro r ⟨o, ho, hr, hrl⟩
      exact quiet_cons_iff.1 (hO o ho) r hr hrl
    rcases eq_or_ne u [] with rfl | hne
    · obtain rfl : q₁ = qa := Option.some.inj hrun'
      refine ⟨_, _,
        Path.cons ⟨fun r hr ↦ (hobl r hr).1, q₁, hstep, hlive, Or.inr ⟨hacc, rfl⟩⟩ (Path.nil _), ?_⟩
      rintro o (rfl | ho)
      · exact hqa
      · exact (hobl o ho).2
    · obtain ⟨tr, O₁, hp, hq⟩ := ih (A.oblStep O a) (some q₁) hne (hreach.step hstep) hrun'
        fun r hr ↦ (hobl r hr).2
      exact ⟨_, O₁, Path.cons ⟨fun r hr ↦ (hobl r hr).1, q₁, hstep, hlive, Or.inl rfl⟩ hp, hq⟩

/-- Completeness of `S`, in the form that also serves the failed scans: if `u` is completely
tokenizable, the scan of `u ++ v` splits at the end of `u`, and the obligations in `O` never accept
along `u ++ v`, then `S` has a run on `u` from `(O, fresh)` to a fresh state whose obligations never
accept along `v`. -/
theorem exists_spath (v : List α) (u : List α) :
    ∀ O : Set σ, A.Complete u → A.tok (u ++ v) = A.tok u ++ A.tok v →
      (∀ o ∈ O, A.Quiet o (u ++ v)) →
      ∃ tr O₁, A.SPath (O, none) u tr (O₁, none) ∧ ∀ o ∈ O₁, A.Quiet o v := by
  induction u using tok_induction (A := A) with
  | halt u _ htok =>
    intro O hc _ hO
    have hu : u = [] := List.eq_nil_of_length_eq_zero (by rw [← hc, con_of_tok_nil htok])
    subst hu
    exact ⟨[], O, Path.nil _, hO⟩
  | emit u n t hl htok ih =>
    intro O hc hsplit hO
    have hn := hl.1.le_length
    have hpos := hl.1.pos
    obtain ⟨_, _, qa, hrun, hacc⟩ := hl.1
    rw [htok, List.cons_append] at hsplit
    obtain ⟨hlv, hrest⟩ := longestMatch_of_tok_cons hsplit
    rw [List.drop_append_of_le_length hn] at hrest
    have hqa : A.Quiet qa (u.drop n ++ v) := by
      have := quiet_of_longestMatch hlv (by rwa [List.take_append_of_le_length hn])
      rwa [List.drop_append_of_le_length hn] at this
    have hc' : A.Complete (u.drop n) := by
      have h₁ : A.con u = u.length := hc
      rw [con_of_longestMatch hl] at h₁
      rw [Complete, List.length_drop]
      omega
    have hu : u.take n ++ (u.drop n ++ v) = u ++ v := by
      rw [← List.append_assoc, List.take_append_drop]
    obtain ⟨tr₁, Om, hp₁, hOm⟩ := exists_token_path (u.drop n ++ v) qa
      ⟨t, hacc⟩ hqa (u.take n) O none
      (by
        intro h
        have := congrArg List.length h
        rw [List.length_take, List.length_nil] at this
        omega)
      A.reachable_init hrun (by rwa [hu])
    obtain ⟨tr₂, O₁, hp₂, hO₁⟩ := ih Om hc' hrest.symm hOm
    have hp := Path.append hp₁ hp₂
    rw [List.take_append_drop] at hp
    exact ⟨_, O₁, hp, hO₁⟩

/-- **Lemma 4** (Complete scans). `S` accepts exactly the completely tokenizable words, and on every
accepting run the positions at which the run moves to fresh are exactly the positive token
boundaries of the scan: the state after `i > 0` symbols, `tr[i - 1]`, is fresh exactly when `i` is a
boundary. -/
theorem complete_scans (A : Automaton α σ τ) (w : List α) :
    (A.SAccepts w ↔ A.Complete w) ∧
      ∀ tr O, A.SPath (∅, none) w tr (O, none) →
        ∀ i, 0 < i → ((∃ O', tr[i - 1]? = some (O', none)) ↔ A.Boundary w i) := by
  refine ⟨⟨?_, fun hc ↦ ?_⟩, fun tr O hp i hi ↦ ?_⟩
  · rintro ⟨tr, O, hp⟩
    exact (SPath.sound w [] hp fun o _ ↦ quiet_nil o).2.1
  · obtain ⟨tr, O, hp, -⟩ :=
      exists_spath [] w ∅ hc (by simp) (fun o ho ↦ absurd ho (Set.notMem_empty o))
    exact ⟨tr, O, hp⟩
  · have := (SPath.sound w [] hp fun o _ ↦ quiet_nil o).2.2 (i - 1)
    rwa [Nat.sub_add_cancel hi] at this

/-!
### The token set `a`, `ab`, `b`

The guess that `ab` scans as `a` then `b` commits `a`; the path of `a` accepts again at the next
symbol, so the run has no continuation. The run that stays inside the token accepts.
-/

namespace AB

open Examples Examples.Sym

/-- The states of the automaton compiled from `a`, `ab` and `b`. -/
inductive Q
  | q0 | qa | qab | qb
  deriving DecidableEq

/-- The automaton compiled from the tokens `a`, `ab` and `b`, numbered `1`, `2`, `3`. -/
def aut : Automaton Sym Q ℕ where
  init := .q0
  step
    | .q0, a => some .qa
    | .qa, b => some .qab
    | .q0, b => some .qb
    | _, _ => none
  accept
    | .qa => some 1
    | .qab => some 2
    | .qb => some 3
    | .q0 => none

/-- The state `qa` is live. -/
theorem live_qa : aut.Live .qa := live_of_runs [a] [] (by decide) (by decide)

/-- The state `qab` is live. -/
theorem live_qab : aut.Live .qab := live_of_runs [a, b] [] (by decide) (by decide)

/-- From no obligations, no successor obligation on any symbol is accepting. -/
theorem oblStep_empty (x : Sym) : ∀ r ∈ aut.oblStep ∅ x, ¬ aut.Accepting r := by
  rintro r ⟨o, ho, -⟩
  exact absurd ho (Set.notMem_empty o)

/-- The guess commits `a`: from the initial state `S` may move to fresh on `a`, with the obligation
`qa`. -/
theorem commit_a : aut.SStep (∅, none) a (insert .qa (aut.oblStep ∅ a), none) :=
  ⟨oblStep_empty a, .qa, rfl, live_qa, Or.inr ⟨⟨1, rfl⟩, rfl⟩⟩

/-- The guess is rejected: once `a` is committed there is no transition on `b`, since the obligation
accepts. -/
theorem guess_rejected (s' : Set Q × Option Q) :
    ¬ aut.SStep (insert .qa (aut.oblStep ∅ a), none) b s' :=
  fun h ↦ h.1 .qab ⟨.qa, Set.mem_insert _ _, rfl, live_qab⟩ ⟨2, rfl⟩

/-- No accepting run on `ab` moves to fresh after `a`. -/
theorem no_run_commits_a {tr : List (Set Q × Option Q)} {O O' : Set Q}
    (h : aut.SPath (∅, none) [a, b] tr (O, none)) : tr[0]? ≠ some (O', none) := by
  intro h0
  have hb := ((complete_scans aut [a, b]).2 tr O h 1 Nat.one_pos).1 ⟨O', h0⟩
  have hl : aut.LongestMatch [a, b] 2 2 := (longestMatch_of_tok_cons (ts := []) (by decide)).1
  rcases (boundary_iff_of_longestMatch hl 1).1 hb with h | ⟨s, -, h⟩ <;> omega

/-- The other run accepts `ab`: it stays inside the token on `a` and moves to fresh on `b`. -/
theorem accepts_ab : aut.SAccepts [a, b] :=
  ⟨_, _, Path.cons ⟨oblStep_empty a, .qa, rfl, live_qa, Or.inl rfl⟩
    (Path.cons ⟨by
        rintro r ⟨o, ⟨o', ho', -⟩, -⟩
        exact absurd ho' (Set.notMem_empty o'), .qab, rfl, live_qab,
          Or.inr ⟨⟨2, rfl⟩, rfl⟩⟩ (Path.nil _))⟩

/-- `S` rejects `c`, which no token contains, and `ba` scans as two tokens. -/
theorem rejects_c : ¬ aut.SAccepts [c] ∧ aut.SAccepts [b, a] :=
  ⟨fun h ↦ absurd ((complete_scans aut [c]).1.1 h) (by decide : aut.con [c] ≠ 1),
    (complete_scans aut [b, a]).1.2 (by decide : aut.con [b, a] = 2)⟩

end AB

end Automaton

end SplitPoints
