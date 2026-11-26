module

public import SplitPoints.FailedScans
public import SplitPoints.Modulo

/-!
# Lemma 7, the kept output

Section 5.4, Lemma 7 (Kept output): the output alphabet `Γ`, the code of a kept stream and its
injectivity, and the automaton `S_out`, which is `S` with a guess of whether the current token is
kept. It has an accepting run on exactly the completely tokenizable words, and every accepting run
emits the code of the kept stream.
-/

@[expose] public section

namespace SplitPoints

universe u v w x y

/-- A path of a transition relation whose transitions carry labels; `ls` lists the labels, one per
symbol. -/
inductive LPath {α : Type u} {S : Type x} {L : Type y} (step : S → α → L → S → Prop) :
    S → List α → List L → S → Prop
  | nil (s : S) : LPath step s [] [] s
  | cons {s m s' : S} {a : α} {l : L} {w : List α} {ls : List L} :
      step s a l m → LPath step m w ls s' → LPath step s (a :: w) (l :: ls) s'

namespace LPath

variable {α : Type u} {S : Type x} {L : Type y} {step : S → α → L → S → Prop}

/-- A labeled path carries one label per symbol read. -/
theorem length_eq {s s' : S} {w : List α} {ls : List L} (h : LPath step s w ls s') :
    ls.length = w.length := by
  induction h with
  | nil s => rfl
  | cons _ _ ih => simp [ih]

/-- A labeled path reading the empty word carries no labels and ends where it starts. -/
theorem nil_iff {s s' : S} {ls : List L} : LPath step s ([] : List α) ls s' ↔ ls = [] ∧ s = s' :=
  ⟨fun h ↦ by cases h; exact ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ LPath.nil s⟩

/-- A labeled path from `s` reading `a :: w` is a transition from `s` on `a` with some label `l`
into some `m`, followed by a labeled path from `m` reading `w`, with `l` its first label. -/
theorem cons_iff {s s' : S} {a : α} {w : List α} {ls : List L} :
    LPath step s (a :: w) ls s' ↔ ∃ m l ls', ls = l :: ls' ∧ step s a l m ∧ LPath step m w ls' s' :=
  ⟨fun h ↦ by cases h with | cons h1 h2 => exact ⟨_, _, _, rfl, h1, h2⟩,
    fun ⟨_, _, _, h, h1, h2⟩ ↦ h ▸ LPath.cons h1 h2⟩

/-- A labeled path reading `u` from `s` to `m` and one reading `v` from `m` to `s'` compose to a
labeled path reading `u ++ v` from `s` to `s'` that carries the labels of both. -/
theorem append {s m s' : S} {u v : List α} {ls₁ ls₂ : List L} (h₁ : LPath step s u ls₁ m)
    (h₂ : LPath step m v ls₂ s') : LPath step s (u ++ v) (ls₁ ++ ls₂) s' := by
  induction h₁ with
  | nil s => exact h₂
  | cons hs _ ih => exact LPath.cons hs (ih h₂)

/-- A labeled path reading `u ++ v` splits into a labeled path reading `u` and one reading `v` from
where the first ends, with its labels split accordingly. -/
theorem of_append {s s' : S} {u v : List α} {ls : List L} (h : LPath step s (u ++ v) ls s') :
    ∃ ls₁ ls₂ m, ls = ls₁ ++ ls₂ ∧ LPath step s u ls₁ m ∧ LPath step m v ls₂ s' := by
  induction u generalizing s ls with
  | nil => exact ⟨[], ls, s, rfl, LPath.nil s, h⟩
  | cons a u ih =>
    obtain ⟨m, l, ls', rfl, hs, h'⟩ := cons_iff.1 h
    obtain ⟨ls₁, ls₂, m', rfl, h₁, h₂⟩ := ih h'
    exact ⟨l :: ls₁, ls₂, m', rfl, LPath.cons hs h₁, h₂⟩

end LPath

/-- The output alphabet `Γ = {z} ∪ {K_t}`. The automata below emit `K_t` only for kept `t`. -/
inductive Out (τ : Type w)
  | z
  | K (t : τ)
  deriving DecidableEq

section Code

variable {τ : Type w}

/-- The code of a stream: each token `(t, ℓ)` is `z^ℓ K_t`. It is read on kept streams,
`code (kept I ts)`. -/
def code (ts : List (τ × ℕ)) : List (Out τ) := ts.flatMap fun p ↦ List.replicate p.2 .z ++ [.K p.1]

/-- The code of the empty stream is empty. -/
@[simp] theorem code_nil : code ([] : List (τ × ℕ)) = [] := rfl

/-- The code of `(t, ℓ) :: ts` is `z^ℓ K_t` followed by the code of `ts`. -/
@[simp] theorem code_cons (p : τ × ℕ) (ts : List (τ × ℕ)) :
    code (p :: ts) = List.replicate p.2 .z ++ .K p.1 :: code ts := by
  simp [code]

/-- The code of a concatenation of streams is the concatenation of their codes. -/
@[simp] theorem code_append (ts ts' : List (τ × ℕ)) : code (ts ++ ts') = code ts ++ code ts' := by
  simp [code]

/-- Encoding a kept token as `z^ℓ K_t` and a discarded token as the empty word is the code of the
image under `π_I`. -/
theorem flatMap_eq_code_kept (I : τ → Prop) [DecidablePred I] (ts : List (τ × ℕ)) :
    (ts.flatMap fun p ↦ if I p.1 then [] else
      List.replicate p.2 Out.z ++ [Out.K p.1]) = code (kept I ts) := by
  induction ts with
  | nil => rfl
  | cons p ts ih =>
    rw [List.flatMap_cons, ih]
    by_cases h : I p.1
    · simp [h, kept_cons_of_mem I h]
    · simp [h, kept_cons_of_not_mem I h]

/-- Words `z^n K_t r` and `z^{n'} K_{t'} r'` are equal only when `n = n'`, `t = t'` and `r = r'`. -/
theorem code_head_inj {n n' : ℕ} {t t' : τ} {r r' : List (Out τ)}
    (h : List.replicate n Out.z ++ Out.K t :: r = List.replicate n' Out.z ++ Out.K t' :: r') :
    n = n' ∧ t = t' ∧ r = r' := by
  induction n generalizing n' with
  | zero =>
    cases n' with
    | zero =>
      simp only [List.replicate_zero, List.nil_append, List.cons.injEq, Out.K.injEq] at h
      exact ⟨rfl, h.1, h.2⟩
    | succ n' => simp [List.replicate_succ] at h
  | succ n ih =>
    cases n' with
    | zero => simp [List.replicate_succ] at h
    | succ n' =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨rfl, ht, hr⟩ := ih h
      exact ⟨rfl, ht, hr⟩

/-- The code is injective: every `K_t` ends exactly one unary length. -/
theorem code_injective : Function.Injective (code : List (τ × ℕ) → List (Out τ)) := by
  intro ts ts' h
  induction ts generalizing ts' with
  | nil =>
    cases ts' with
    | nil => rfl
    | cons p ts' => simp at h
  | cons p ts ih =>
    cases ts' with
    | nil => simp at h
    | cons p' ts' =>
      rw [code_cons, code_cons] at h
      obtain ⟨hn, ht, hr⟩ := code_head_inj h
      rw [Prod.ext ht hn, ih hr]

/-- Equality of codes is equality of the images under `π_I`, lengths included. -/
theorem code_kept_eq_iff (I : τ → Prop) [DecidablePred I] {ts ts' : List (τ × ℕ)} :
    code (kept I ts) = code (kept I ts') ↔ kept I ts = kept I ts' :=
  code_injective.eq_iff

end Code

namespace Automaton

variable {α : Type u} {σ : Type v} {τ : Type w} (A : Automaton α σ τ) (I : τ → Prop)

/-- The transitions of `S_out`. A state is `(O, fresh)` or `(O, q, κ)` with `κ` true for keep, so
that the guess is absent exactly at fresh. From a fresh state the transition guesses `κ`, inside a
token it keeps it; it emits `z` when `κ` is keep. A move to fresh at `q'` needs `κ` to be keep
exactly if `τ(q') ∉ I`, and then also emits `K_{τ(q')}` when kept. -/
def OStep (s : Set σ × Option (σ × Bool)) (a : α) (o : List (Out τ))
    (s' : Set σ × Option (σ × Bool)) :
    Prop :=
  (∀ r ∈ A.oblStep s.1 a, ¬ A.Accepting r) ∧
    ∃ q' k, A.step ((s.2.map Prod.fst).getD A.init) a = some q' ∧ A.Live q' ∧
      (∀ c, s.2 = some c → k = c.2) ∧
      ((s' = (A.oblStep s.1 a, some (q', k)) ∧ o = if k then [.z] else []) ∨
        ∃ t, A.accept q' = some t ∧ (k = true ↔ ¬ I t) ∧ s' = (insert q' (A.oblStep s.1 a), none) ∧
          o = if k then [.z, .K t] else [])

/-- A run of `S_out` with the words its transitions emit. -/
abbrev OutPath (s : Set σ × Option (σ × Bool)) (w : List α) (ls : List (List (Out τ)))
    (s' : Set σ × Option (σ × Bool)) : Prop :=
  LPath (A.OStep I) s w ls s'

variable {A I}

/-- Forgetting the guess and the output turns a transition of `S_out` into one of `S`. -/
theorem OStep.sstep {s s' : Set σ × Option (σ × Bool)} {a : α} {o : List (Out τ)}
    (h : A.OStep I s a o s') :
    A.SStep (s.1, s.2.map Prod.fst) a (s'.1, s'.2.map Prod.fst) := by
  obtain ⟨hprov, q', k, hq', hlive, -, hs⟩ := h
  refine ⟨hprov, q', hq', hlive, ?_⟩
  rcases hs with ⟨rfl, -⟩ | ⟨t, ht, -, rfl, -⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨⟨t, ht⟩, rfl⟩

/-- A run of `S_out` gives a run of `S` reading the same word between the states with the flags
forgotten. -/
theorem OutPath.spath {s s' : Set σ × Option (σ × Bool)} {w : List α} {ls : List (List (Out τ))}
    (h : A.OutPath I s w ls s') :
    ∃ tr, A.SPath (s.1, s.2.map Prod.fst) w tr (s'.1, s'.2.map Prod.fst) := by
  induction h with
  | nil s => exact ⟨[], Path.nil _⟩
  | cons hstep _ ih =>
    obtain ⟨tr, htr⟩ := ih
    exact ⟨_, Path.cons hstep.sstep htr⟩

/-- A run of `S_out` that ends fresh on a nonempty word splits at its first move to fresh: the first
part reads one accepted word, with the guess fixed and checked at its end, and emits the code of
that token or nothing. -/
theorem OutPath.first_fresh {u : List α} {O O' : Set σ} {c : Option (σ × Bool)}
    {ls : List (List (Out τ))} (h : A.OutPath I (O, c) u ls (O', none)) (hne : u ≠ []) :
    ∃ u₁ u₂ ls₂ Om qa t k, u = u₁ ++ u₂ ∧ u₁ ≠ [] ∧
      ls.flatten = (if k then List.replicate u₁.length Out.z ++ [Out.K t] else []) ++ ls₂.flatten ∧
      (∀ c₀, c = some c₀ → k = c₀.2) ∧ A.run ((c.map Prod.fst).getD A.init) u₁ = some qa ∧
      A.accept qa = some t ∧ (k = true ↔ ¬ I t) ∧ qa ∈ Om ∧
        A.OutPath I (Om, none) u₂ ls₂ (O', none) := by
  induction u generalizing O c ls with
  | nil => exact absurd rfl hne
  | cons a u ih =>
    obtain ⟨m, l, ls', rfl, hstep, hrest⟩ := LPath.cons_iff.1 h
    obtain ⟨hprov, q', k, hq', hlive, hk, hm⟩ := hstep
    rcases hm with ⟨rfl, rfl⟩ | ⟨t, ht, hkt, rfl, rfl⟩
    · rcases eq_or_ne u [] with rfl | hne'
      · have := (LPath.nil_iff.1 hrest).2
        cases this
      · obtain ⟨u₁, u₂, ls₂, Om, qa, t, k', rfl, -, hflat, hk', hrun, hacc,
          hkt, hmem, hp₂⟩ := ih hrest hne'
        obtain rfl : k' = k := hk' (q', k) rfl
        refine ⟨a :: u₁, u₂, ls₂, Om, qa, t, k', rfl, by simp, ?_, hk,
          A.run_cons_eq_some.2 ⟨q', hq', hrun⟩, hacc, hkt, hmem, hp₂⟩
        rw [List.flatten_cons, hflat]
        cases k' <;> simp [List.replicate_succ]
    · refine ⟨[a], u, ls', _, q', t, k, rfl, by simp, ?_, hk,
        A.run_cons_eq_some.2 ⟨q', hq', rfl⟩, ht, hkt,
        Set.mem_insert _ _, hrest⟩
      cases k <;> simp

/-- A run of `S_out` between fresh states emits the code of the kept stream of the word it reads. -/
theorem OutPath.emits [DecidablePred I] (u : List α) {O O' : Set σ} {ls : List (List (Out τ))}
    (hp : A.OutPath I (O, none) u ls (O', none)) : ls.flatten = code (kept I (A.tok u)) := by
  induction hlen : u.length using Nat.strongRecOn generalizing u O ls with
  | _ len ih =>
    rcases eq_or_ne u [] with rfl | hne
    · obtain ⟨rfl, -⟩ := LPath.nil_iff.1 hp
      simp
    · obtain ⟨u₁, u₂, ls₂, Om, qa, t, k, rfl, hne₁, hflat, -, hrun, hacc, hkt, hmem, hp₂⟩ :=
        OutPath.first_fresh hp hne
      have hpos := List.length_pos_of_ne_nil hne₁
      obtain ⟨tr, hsp⟩ := hp₂.spath
      have hq : A.Quiet qa (u₂ ++ []) := SPath.quiet hsp (fun o _ ↦ quiet_nil o) qa hmem
      rw [List.append_nil] at hq
      have hl : A.LongestMatch (u₁ ++ u₂) u₁.length t := longestMatch_of_quiet hne₁ hrun hacc hq
      have ih₂ := ih u₂.length (by simp at hlen; omega) u₂ hp₂ rfl
      rw [hflat, ih₂, tok_of_longestMatch hl, List.drop_left]
      by_cases hI : I t
      · have hk : k = false := by
          cases k with
          | false => rfl
          | true => exact absurd hI (hkt.1 rfl)
        rw [hk, kept_cons_of_mem I (p := (t, u₁.length)) hI]
        rfl
      · rw [hkt.2 hI, kept_cons_of_not_mem I (p := (t, u₁.length)) hI, code_cons]
        simp

/-- A run of `S` inside one token lifts to `S_out` with the guess the end of the token confirms. -/
theorem exists_outPath_token {t : τ} {k : Bool} (hk : k = true ↔ ¬ I t) {qa : σ}
    (hacc : A.accept qa = some t) :
    ∀ (u : List α) (O Om : Set σ) (c : Option (σ × Bool)) (tr : List (Set σ × Option σ)),
      A.SPath (O, c.map Prod.fst) u tr (Om, none) → u ≠ [] →
      (∀ i, i + 1 < u.length → ∀ O'', tr[i]? ≠ some (O'', none)) →
      A.run ((c.map Prod.fst).getD A.init) u = some qa → (∀ c₀, c = some c₀ → k = c₀.2) →
      ∃ ls, A.OutPath I (O, c) u ls (Om, none) := by
  intro u
  induction u with
  | nil => exact fun _ _ _ _ _ h ↦ absurd rfl h
  | cons a u ih =>
    intro O Om c tr hp _ hnf hrun hkc
    obtain ⟨m, tr', rfl, hstep, hrest⟩ := Path.cons_iff.1 hp
    obtain ⟨hprov, q', hq', hlive, hm⟩ := hstep
    obtain ⟨q₁, hq₁, hrun'⟩ := A.run_cons_eq_some.1 hrun
    obtain rfl : q' = q₁ := Option.some.inj (hq'.symm.trans hq₁)
    rcases hm with rfl | ⟨-, rfl⟩
    · rcases eq_or_ne u [] with rfl | hne'
      · have := (Path.nil_iff.1 hrest).2
        cases this
      · obtain ⟨ls, hls⟩ := ih (A.oblStep O a) Om (some (q', k)) tr' hrest hne'
          (fun i hi O'' ↦ by simpa using hnf (i + 1) (by simpa using hi) O'') hrun'
          (fun c₀ h ↦ by cases h; rfl)
        exact ⟨_, LPath.cons ⟨hprov, q', k, hq', hlive, hkc, Or.inl ⟨rfl, rfl⟩⟩ hls⟩
    · rcases eq_or_ne u [] with rfl | hne'
      · obtain ⟨-, hm⟩ := Path.nil_iff.1 hrest
        obtain rfl : insert q' (A.oblStep O a) = Om := congrArg Prod.fst hm
        obtain rfl : q' = qa := Option.some.inj hrun'
        exact ⟨_, LPath.cons
          ⟨hprov, q', k, hq', hlive, hkc, Or.inr ⟨t, hacc, hk, rfl, rfl⟩⟩ (LPath.nil _)⟩
      · have hpos := List.length_pos_of_ne_nil hne'
        exact absurd rfl (hnf 0 (by simp; omega) _)

/-- Every run of `S` between fresh states lifts to a run of `S_out` with the right guesses. -/
theorem exists_outPath (u : List α) {O O' : Set σ} {tr : List (Set σ × Option σ)}
    (hp : A.SPath (O, none) u tr (O', none)) : ∃ ls, A.OutPath I (O, none) u ls (O', none) := by
  induction hlen : u.length using Nat.strongRecOn generalizing u O tr with
  | _ len ih =>
    rcases eq_or_ne u [] with rfl | hne
    · obtain ⟨-, h⟩ := Path.nil_iff.1 hp
      obtain rfl : O = O' := congrArg Prod.fst h
      exact ⟨[], LPath.nil _⟩
    · obtain ⟨u₁, u₂, tr₁, tr₂, Om, qa, rfl, rfl, hne₁, hp₁, hnf, hrun, ⟨t, hacc⟩, -, hp₂⟩ :=
        SPath.first_fresh hp hne
      have hpos := List.length_pos_of_ne_nil hne₁
      obtain ⟨k, hk⟩ : ∃ k : Bool, k = true ↔ ¬ I t := by
        by_cases hI : I t
        · exact ⟨false, by simp [hI]⟩
        · exact ⟨true, by simp [hI]⟩
      obtain ⟨ls₁, hls₁⟩ := exists_outPath_token hk hacc u₁ O Om none tr₁ hp₁ hne₁ hnf hrun
        (fun c₀ h ↦ by cases h)
      obtain ⟨ls₂, hls₂⟩ := ih u₂.length (by simp at hlen; omega) u₂ hp₂ rfl
      exact ⟨_, LPath.append hls₁ hls₂⟩

/-- **Lemma 7** (Kept output). `S_out` has an accepting run on `w` exactly when `w` is completely
tokenizable, and every accepting run emits `code(π_I(tok(w)))`. -/
theorem kept_output (A : Automaton α σ τ) (I : τ → Prop) [DecidablePred I] (w : List α) :
    ((∃ ls O, A.OutPath I (∅, none) w ls (O, none)) ↔ A.Complete w) ∧
      ∀ ls O, A.OutPath I (∅, none) w ls (O, none) → ls.flatten = code (kept I (A.tok w)) := by
  refine ⟨⟨?_, fun hc ↦ ?_⟩, fun ls O hp ↦ OutPath.emits w hp⟩
  · rintro ⟨ls, O, hp⟩
    obtain ⟨tr, hsp⟩ := hp.spath
    exact (complete_scans A w).1.1 ⟨tr, O, hsp⟩
  · obtain ⟨tr, O, hsp⟩ := (complete_scans A w).1.2 hc
    obtain ⟨ls, hls⟩ := exists_outPath (I := I) w hsp
    exact ⟨ls, O, hls⟩

/-! ### The token set `a`, `ab`, `b`, with `b` discarded -/

namespace AB

open Examples Examples.Sym

/-- The token `b`, numbered `3`, is discarded. -/
abbrev Disc (t : ℕ) : Prop := t = 3

/-- On `ab` the run that guesses keep emits `z z K₂`, the code of the one kept token `ab`. -/
theorem emits_ab : ∃ O, aut.OutPath Disc (∅, none) [a, b] [[.z], [.z, .K 2]] (O, none) :=
  ⟨_, LPath.cons
    ⟨oblStep_empty a, .qa, true, rfl, live_qa, fun c h ↦ (by cases h), Or.inl ⟨rfl, rfl⟩⟩
    (LPath.cons ⟨by
        rintro r ⟨o, ⟨o', ho', -⟩, -⟩
        exact absurd ho' (Set.notMem_empty o'), .qab, true, rfl,
          live_qab, fun c h ↦ (by cases h; rfl),
      Or.inr ⟨2, rfl, by decide, rfl, rfl⟩⟩ (LPath.nil _))⟩

/-- A wrong guess has no accepting continuation: after guessing discard on `a`, the move to fresh at
the end of the kept token `ab` is not permitted. -/
theorem wrong_guess_rejected (O O' : Set Q) (o : List (Out ℕ)) :
    ¬ aut.OStep Disc (O, some (.qa, false)) b o (O', none) := by
  rintro ⟨-, q', k, hq', -, hk, h | ⟨t, ht, hkt, -, -⟩⟩
  · cases h.1
  · obtain rfl : k = false := hk _ rfl
    cases hq'
    cases ht
    exact absurd (hkt.2 (by decide)) (by decide)

/-- Every accepting run on `ba` emits `z K₁`: the discarded `b` contributes nothing. -/
theorem emits_ba {ls : List (List (Out ℕ))} {O : Set Q}
    (h : aut.OutPath Disc (∅, none) [b, a] ls (O, none)) :
    ls.flatten = [.z, .K 1] := by
  rw [(kept_output aut Disc [b, a]).2 ls O h]
  decide

end AB

end Automaton

end SplitPoints
