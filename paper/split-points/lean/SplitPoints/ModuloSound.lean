module

public import SplitPoints.Modulo
public import SplitPoints.Split

/-!
# Soundness modulo discarded tokens

Section 5, soundness: a cut inside a token, the reduction of safety modulo `I` to such cuts,
Theorems 3 and 4, and Propositions 2 and 3 with the inclusion of Proposition 4.
-/

@[expose] public section

namespace SplitPoints

universe u v w

variable {α : Type u} {σ : Type v} {τ : Type w}

namespace Automaton

variable {A : Automaton α σ τ} {I : τ → Prop}

/-! ### The token that contains an offset -/

/-- Every offset below the committed offset lies in an emitted token, which is the longest match at
the boundary where it starts. -/
theorem exists_token_at {w : List α} {i : ℕ} (hi : i < A.con w) :
    ∃ k n t, A.offs w k ≤ i ∧ i < A.offs w k + n ∧ A.LongestMatch (w.drop (A.offs w k)) n t ∧
      A.tok (w.drop (A.offs w k)) = (t, n) :: A.tok (w.drop (A.offs w k + n)) := by
  refine tok_induction (A := A) (P := fun w ↦ ∀ i, i < A.con w → ∃ k n t, A.offs w k ≤ i ∧
    i < A.offs w k + n ∧ A.LongestMatch (w.drop (A.offs w k)) n t ∧
      A.tok (w.drop (A.offs w k)) = (t, n) :: A.tok (w.drop (A.offs w k + n))) ?_ ?_ w i hi
  · intro w _ htok i hi
    rw [con_of_tok_nil htok] at hi
    omega
  · intro w n t hl htok ih i hi
    by_cases h : i < n
    · exact ⟨0, n, t, by simp, by simpa using h, by simpa using hl, by simpa using htok⟩
    · rw [con_of_longestMatch hl] at hi
      obtain ⟨k, n', t', h1, h2, h3, h4⟩ := ih (i - n) (by omega)
      refine ⟨k + 1, n', t', ?_, ?_, ?_, ?_⟩
      · rw [offs_succ hl k]
        omega
      · rw [offs_succ hl k]
        omega
      · rw [offs_succ hl k, ← List.drop_drop]
        exact h3
      · rw [offs_succ hl k, ← List.drop_drop, h4, List.drop_drop, Nat.add_assoc]

/-- A cut at a token boundary: both chunks are completely tokenizable and the scan splits there. -/
theorem cut_at_boundary {w : List α} (hw : A.Complete w) {c : ℕ} (hc : A.Boundary w c) :
    A.Complete (w.take c) ∧ A.Complete (w.drop c) ∧
      A.tok w = A.tok (w.take c) ++ A.tok (w.drop c) := by
  have hcl : c ≤ w.length := hw ▸ hc.le_con
  have hlen : (w.take c).length = c := by simp [hcl]
  have hb : A.Boundary (w.take c ++ w.drop c) (w.take c).length := by
    rw [List.take_append_drop, hlen]
    exact hc
  obtain ⟨htok, hx⟩ := tok_append_of_boundary hb
  rw [List.take_append_drop] at htok
  refine ⟨hx, ?_, htok⟩
  rw [Complete, con, htok, lens_append] at hw
  rw [Complete, con] at hx ⊢
  rw [hlen] at hx
  rw [List.length_drop]
  omega

/-- The accepting positions of `u b v` beyond `b`, when `u` leads to `q` and `b` leads on to `p`,
are the accepting positions of the run from `p` on `v`. -/
theorem match_append_cons {u v : List α} {b : α} {q p : σ} (hu : A.run A.init u = some q)
    (hs : A.step q b = some p) {m : ℕ} {t : τ} :
    A.Match (u ++ b :: v) (u.length + 1 + m) t ↔
      m ≤ v.length ∧ ∃ qa, A.run p (v.take m) = some qa ∧ A.accept qa = some t := by
  have htake : (u ++ b :: v).take (u.length + 1 + m) = u ++ b :: v.take m := by
    rw [List.take_append, List.take_of_length_le (by omega)]
    congr 1
    rw [show u.length + 1 + m - u.length = m + 1 by omega, List.take_succ_cons]
  have hrun : ∀ qa, A.run A.init (u ++ b :: v.take m) = some qa ↔ A.run p (v.take m) = some qa := by
    intro qa
    rw [run_append_eq_some]
    constructor
    · rintro ⟨r, hr, hrun⟩
      rw [hu] at hr
      cases hr
      obtain ⟨r', hr', hrun'⟩ := A.run_cons_eq_some.1 hrun
      rw [hs] at hr'
      cases hr'
      exact hrun'
    · intro h
      exact ⟨q, hu, A.run_cons_eq_some.2 ⟨p, hs, h⟩⟩
  simp only [Match, MatchFrom, htake, hrun, List.length_append, List.length_cons]
  constructor
  · rintro ⟨_, h, hq⟩
    exact ⟨by omega, hq⟩
  · rintro ⟨h, hq⟩
    exact ⟨by omega, by omega, hq⟩

/-! ### Safety from cuts inside a token -/

/-- Safety modulo `I` reduces to cuts strictly inside a token. Let the token `u b v[0, m)` be
emitted at the start of `u b v`, with `u` nonempty, and let the rest `v[m, |v|)` be completely
tokenizable. It suffices that `u` is completely tokenizable and that the scan of `b v` rejoins the
scan of the rest at some `m' ≥ m`, with the tokens before the rejoining point having equal images
under `π_I` on the two sides. -/
theorem safeMod_of_cut [DecidablePred I] {b : α}
    (h : ∀ (u v : List α) (m : ℕ) (t : τ), u ≠ [] →
    A.LongestMatch (u ++ b :: v) (u.length + 1 + m) t →
      A.Complete (v.drop m) →
        A.Complete u ∧ ∃ ds es m', m ≤ m' ∧ A.tok (b :: v) = ds ++ A.tok (v.drop m') ∧
        A.tok (v.drop m) = es ++ A.tok (v.drop m') ∧ lens ds = 1 + m' ∧ lens es = m' - m ∧
          kept I (A.tok u) ++ kept I ds = kept I ((t, u.length + 1 + m) :: es)) :
    A.SafeMod I b := by
  intro w hw c hc0 hcw hwc
  by_cases hbd : A.Boundary w c
  · obtain ⟨h1, h2, h3⟩ := cut_at_boundary hw hbd
    exact ⟨h1, h2, by rw [h3, kept_append]⟩
  · obtain ⟨k, n, t, hsc, hcn, hl, htok⟩ :=
      exists_token_at (A := A) (w := w) (i := c) (by rw [hw]; exact hcw)
    have hsc' : A.offs w k < c := by
      rcases Nat.lt_or_ge (A.offs w k) c with h' | h'
      · exact h'
      · exact absurd ⟨k, by omega⟩ hbd
    generalize hs : A.offs w k = s at hsc hcn hl htok hsc'
    -- the input from `s` on is `u b v`
    have hdrop : w.drop c = b :: w.drop (c + 1) := by
      rw [List.drop_eq_getElem_cons hcw]
      congr 1
      rw [List.getElem?_eq_getElem hcw] at hwc
      exact Option.some.inj hwc
    have hsplit : w.drop s = (w.drop s).take (c - s) ++ b :: w.drop (c + 1) := by
      conv_lhs => rw [← List.take_append_drop (c - s) (w.drop s)]
      rw [List.drop_drop, show s + (c - s) = c by omega, hdrop]
    have hulen : ((w.drop s).take (c - s)).length = c - s := by
      rw [List.length_take, List.length_drop]
      omega
    have hune : (w.drop s).take (c - s) ≠ [] := by
      intro h0
      rw [h0] at hulen
      simp at hulen
      omega
    obtain ⟨m, hm⟩ : ∃ m, n = (c - s) + 1 + m := ⟨n - (c - s) - 1, by omega⟩
    have hrest : (w.drop s).drop n = (w.drop (c + 1)).drop m := by
      rw [List.drop_drop, List.drop_drop]
      congr 1
      omega
    have hl' : A.LongestMatch ((w.drop s).take (c - s) ++ b :: w.drop (c + 1))
        (((w.drop s).take (c - s)).length + 1 + m) t := by
      rw [← hsplit, hulen, ← hm]
      exact hl
    -- the scan of `w` from `s`
    have htokw : A.tok w = (A.tok w).take k ++ (t, n) :: A.tok ((w.drop (c + 1)).drop m) := by
      conv_lhs => rw [← List.take_append_drop k (A.tok w)]
      rw [tok_drop, hs, htok, ← List.drop_drop, hrest]
    have hlenk : lens ((A.tok w).take k) = s := hs
    have hcompl : A.Complete ((w.drop (c + 1)).drop m) := by
      have h1 := hw
      rw [Complete, con, htokw, lens_append, lens_cons, hlenk] at h1
      rw [Complete, con, List.length_drop, List.length_drop]
      simp only at h1
      omega
    obtain ⟨hu, ds, es, m', hmm', hds, hes, hlds, hles, hkept⟩ := h _ _ m t hune hl' hcompl
    -- the scan of the left chunk
    have htokl : A.tok (w.take c) = (A.tok w).take k ++ A.tok ((w.drop s).take (c - s)) := by
      have := tok_prefix (A := A) (List.take_prefix c w) k (by rw [hs, List.length_take]; omega)
      rw [hs, List.drop_take] at this
      exact this
    have hconu : lens (A.tok ((w.drop s).take (c - s))) = c - s := by
      have := hu
      rwa [Complete, con, hulen] at this
    have hnle : n ≤ w.length - s := by
      have := hl.1.le_length
      rwa [List.length_drop] at this
    have hconm : lens (A.tok ((w.drop (c + 1)).drop m)) = w.length - (c + 1) - m := by
      have := hcompl
      rwa [Complete, con, List.length_drop, List.length_drop] at this
    have hconr : lens (A.tok ((w.drop (c + 1)).drop m')) + (m' - m) = w.length - (c + 1) - m := by
      rw [← hconm, hes, lens_append, hles]
      omega
    refine ⟨?_, ?_, ?_⟩
    · rw [Complete, con, htokl, lens_append, hlenk, hconu, List.length_take]
      omega
    · rw [Complete, con, hdrop, hds, lens_append, hlds, List.length_cons, List.length_drop]
      omega
    · rw [htokw, htokl, hdrop, hds, hes]
      simp only [kept_append]
      rw [List.append_assoc, ← List.append_assoc (kept I (A.tok _)) (kept I ds), hulen] at *
      rw [hkept, hm]
      have : kept I ((t, c - s + 1 + m) :: (es ++ A.tok ((w.drop (c + 1)).drop m'))) =
          kept I ((t, c - s + 1 + m) :: es) ++ kept I (A.tok ((w.drop (c + 1)).drop m')) := by
        rw [← List.cons_append, kept_append]
      rw [this]

/-! ### The coalesced test is sound -/

/-- The observation at `q` is reject exactly when `τ` is undefined at `q`. -/
theorem obs_eq_reject [DecidablePred I] {q : σ} : A.obs I q = .reject ↔ A.accept q = none := by
  unfold obs
  cases A.accept q with
  | none => simp
  | some t => by_cases h : I t <;> simp [h]

/-- A state with the observation of a state accepting `t` accepts some `t'` that lies in `I` exactly
when `t` does. -/
theorem obs_eq_of_accept [DecidablePred I] {q q' : σ} {t : τ} (hq : A.accept q = some t)
    (h : A.obs I q' = A.obs I q) : ∃ t', A.accept q' = some t' ∧ (I t ↔ I t') := by
  unfold obs at h
  rw [hq] at h
  cases hq' : A.accept q' with
  | none => by_cases ht : I t <;> simp [hq', ht] at h
  | some t' =>
    refine ⟨t', rfl, ?_⟩
    by_cases ht : I t <;> by_cases ht' : I t' <;> simp [hq', ht, ht'] at h ⊢

/-- Every state is equivalent to itself under `≡_I`. -/
theorem EquivMod.refl [DecidablePred I] (p : σ) : A.EquivMod I p p := fun _ _ ↦ Iff.rfl

/-- The relation `≡_I` is symmetric. -/
theorem EquivMod.symm [DecidablePred I] {p r : σ} (h : A.EquivMod I p r) : A.EquivMod I r p :=
  fun z o ↦ (h z o).symm

/-- Equivalent states accept after the same words, with tokens that are both discarded or both kept.
-/
theorem EquivMod.accepting [DecidablePred I] {p r : σ} (h : A.EquivMod I p r) (hp : A.Live p)
    {z : List α} {s : σ} {t : τ} (hrun : A.run p z = some s) (hacc : A.accept s = some t) :
    ∃ s' t', A.run r z = some s' ∧ A.accept s' = some t' ∧ (I t ↔ I t') := by
  have hl : A.LiveRun p z s := liveRun_of_run hp.1 hrun (Accepting.coAcc ⟨t, hacc⟩)
  rcases (h z (A.obs I s)).1 (Or.inl ⟨s, hl, rfl⟩) with ⟨s', hl', ho⟩ | ⟨_, ho⟩
  · obtain ⟨t', ht', hiff⟩ := obs_eq_of_accept hacc ho
    exact ⟨s', t', hl'.run, ht', hiff⟩
  · rw [obs_eq_reject, hacc] at ho
    cases ho

theorem match_cons_of_step {v : List α} {b : α} {p : σ} (hs : A.step A.init b = some p) {m : ℕ}
    {t : τ} :
    A.Match (b :: v) (1 + m) t ↔
      m ≤ v.length ∧ ∃ qa, A.run p (v.take m) = some qa ∧ A.accept qa = some t := by
  have := match_append_cons (A := A) (u := []) (v := v) (m := m) (t := t) rfl hs
  simpa using this

/-- A cut inside a token at a symbol that the coalesced test admits: the token and both of its
pieces are discarded, the left piece is one token, and the right piece is one token that ends where
the severed token ends. -/
theorem CertifiedCo.cut_token [DecidablePred I] {b : α} (hb : A.CertifiedCo I b) {u v : List α}
    {m : ℕ} {t : τ} (hu : u ≠ []) (hl : A.LongestMatch (u ++ b :: v) (u.length + 1 + m) t) :
    I t ∧ (∃ t', I t' ∧ A.tok u = [(t', u.length)]) ∧
      ∃ t'', I t'' ∧ A.tok (b :: v) = (t'', 1 + m) :: A.tok (v.drop m) := by
  obtain ⟨_, _, qa, hrun, hacc⟩ := hl.1
  have htake : (u ++ b :: v).take (u.length + 1 + m) = u ++ b :: v.take m := by
    rw [List.take_append, List.take_of_length_le (by omega)]
    congr 1
    rw [show u.length + 1 + m - u.length = m + 1 by omega, List.take_succ_cons]
  rw [htake] at hrun
  obtain ⟨q, p, hq, hs, hz, hlq, hlp⟩ := live_of_accepting_run hrun ⟨t, hacc⟩
  rcases hb q hlq ⟨p, hs, hlp⟩ with ⟨rfl, hre⟩ |
    ⟨⟨t', ht', hIt'⟩, ⟨p₀, p', hlp₀, hs₀, _, hs', heq⟩, h3⟩
  · exact absurd ⟨u, hu, liveRun_of_run A.reachable_init hq hlq.2⟩ hre
  · have hpp : p' = p := Option.some.inj (hs'.symm.trans hs)
    rw [hpp] at heq
    have hIt : I t := h3 p hs t ⟨_, qa, liveRun_of_run hlp.1 hz (Accepting.coAcc ⟨t, hacc⟩), hacc⟩
    refine ⟨hIt, ⟨t', hIt', tok_single hu hq ht'⟩, ?_⟩
    obtain ⟨hm, qa', hrun', hacc'⟩ := (match_append_cons hq hs).1 hl.1
    obtain ⟨s'', t'', hrun'', hacc'', hiff⟩ := heq.symm.accepting hlp hrun' hacc'
    refine ⟨t'', hiff.1 hIt, ?_⟩
    have hlm : A.LongestMatch (b :: v) (1 + m) t'' := by
      refine ⟨(match_cons_of_step hs₀).2 ⟨hm, s'', hrun'', hacc''⟩, fun m₁ t₁ hm₁ ↦ ?_⟩
      obtain ⟨m₂, rfl⟩ : ∃ m₂, m₁ = 1 + m₂ := ⟨m₁ - 1, by have := hm₁.pos; omega⟩
      obtain ⟨hm₂, r, hr, hracc⟩ := (match_cons_of_step hs₀).1 hm₁
      obtain ⟨r', t₃, hr', hracc', _⟩ := heq.accepting hlp₀ hr hracc
      have := hl.2 _ _ ((match_append_cons hq hs).2 ⟨hm₂, r', hr', hracc'⟩)
      omega
    rw [tok_of_longestMatch hlm, Nat.add_comm 1 m, List.drop_succ_cons]

/-- Every symbol the coalesced test admits is safe modulo `I`. -/
theorem CertifiedCo.safeMod [DecidablePred I] {b : α} (hb : A.CertifiedCo I b) : A.SafeMod I b := by
  refine safeMod_of_cut fun u v m t hu hl _ ↦ ?_
  obtain ⟨hIt, ⟨t', hIt', htu⟩, t'', hIt'', htv⟩ := hb.cut_token hu hl
  refine ⟨by simp [Complete, con, htu], [(t'', 1 + m)], [], m, Nat.le_refl m,
    by simp [htv], by simp, by simp, by simp,
    ?_⟩
  rw [htu, kept_cons_of_mem I hIt', kept_cons_of_mem I hIt'', kept_cons_of_mem I hIt]
  rfl

/-! ### The inclusions -/

/-- When `τ(q) = t`, the token `t` lies in `T(q)`. -/
theorem tokens_self {q : σ} {t : τ} (h : A.accept q = some t) : A.Tokens q t := ⟨[], q, rfl, h⟩

/-- When `b` leads `q` to a live state `p`, every token in `T(p)` lies in `T(q)`. -/
theorem Tokens.of_step {q p : σ} {b : α} {t : τ} (hs : A.step q b = some p) (hp : A.Live p)
    (h : A.Tokens p t) : A.Tokens q t := by
  obtain ⟨v, r, hr, hacc⟩ := h
  exact ⟨b :: v, r, ⟨p, hs, hp, hr⟩, hacc⟩

/-- `C(q)` implies `C'(q)`. -/
theorem RelaxedAlt.coalescedAlt [DecidablePred I] {b : α} {q : σ} (h : A.RelaxedAlt I b q) :
    A.CoalescedAlt I b q := by
  obtain ⟨⟨t, ht⟩, ⟨p, hp, hs₀, hs⟩, h3⟩ := h
  refine ⟨⟨t, ht, h3 t (tokens_self ht)⟩,
    ⟨p, p, hp, hs₀, hp, hs, EquivMod.refl p⟩, fun p' hs' t' ht' ↦ ?_⟩
  obtain rfl : p' = p := Option.some.inj (hs'.symm.trans hs)
  exact h3 t' (ht'.of_step hs hp)

/-- Proposition 4, the inclusion: every symbol certified by Definition 3 is certified by Definition
4. -/
theorem CertifiedMod.certifiedCo [DecidablePred I] {b : α} (h : A.CertifiedMod I b) :
    A.CertifiedCo I b :=
  fun q hq hd ↦ (h q hq hd).imp id RelaxedAlt.coalescedAlt

/-- Every symbol certified modulo `I` is safe modulo `I`. -/
theorem CertifiedMod.safeMod [DecidablePred I] {b : α} (h : A.CertifiedMod I b) : A.SafeMod I b :=
  h.certifiedCo.safeMod

/-- Proposition 3, the inclusion: every certified symbol is certified modulo `I`, for every `I`. -/
theorem Certified.certifiedMod {b : α} (h : A.Certified b) (I : τ → Prop) : A.CertifiedMod I b :=
  fun q hq hd ↦ Or.inl ⟨h.1 q hq hd, fun hre ↦ h.2 (h.1 q hq hd ▸ hd) hre⟩

/-- Setting `I = ∅` recovers Definition 2 exactly. -/
theorem certifiedMod_empty_iff {b : α} : A.CertifiedMod (fun _ ↦ False) b ↔ A.Certified b := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.certifiedMod _⟩
  have key : ∀ q, A.Live q → A.LiveDefined q b → A.ExactAlt q := by
    intro q hq hd
    rcases h q hq hd with h' | ⟨⟨t, ht⟩, _, h3⟩
    · exact h'
    · exact (h3 t (tokens_self ht)).elim
  exact ⟨fun q hq hd ↦ (key q hq hd).1, fun hd ↦ (key A.init hd.live_init hd).2⟩

/-- A symbol no live state consumes is certified modulo `I` for every `I`. -/
theorem Vacuous.certifiedMod {b : α} (h : A.Vacuous b) (I : τ → Prop) : A.CertifiedMod I b :=
  fun q hq hd ↦ absurd hd (h q hq)

/-- Proposition 2, third claim: a symbol certified modulo `I` is non-vacuous exactly when
`δ⁺(q₀, b)` is defined. -/
theorem CertifiedMod.not_vacuous_iff {b : α} (h : A.CertifiedMod I b) :
    (∃ q, A.Live q ∧ A.LiveDefined q b) ↔ A.LiveDefined A.init b := by
  constructor
  · rintro ⟨q, hq, hd⟩
    rcases h q hq hd with ⟨rfl, _⟩ | ⟨_, ⟨p, hp, hs₀, _⟩, _⟩
    · exact hd
    · exact ⟨p, hs₀, hp⟩
  · exact fun hd ↦ ⟨A.init, hd.live_init, hd⟩

/-- The same for the coalesced test. -/
theorem CertifiedCo.not_vacuous_iff [DecidablePred I] {b : α} (h : A.CertifiedCo I b) :
    (∃ q, A.Live q ∧ A.LiveDefined q b) ↔ A.LiveDefined A.init b := by
  constructor
  · rintro ⟨q, hq, hd⟩
    rcases h q hq hd with ⟨rfl, _⟩ | ⟨_, ⟨p₀, _, hp₀, hs₀, _⟩, _⟩
    · exact hd
    · exact ⟨p₀, hs₀, hp₀⟩
  · exact fun hd ↦ ⟨A.init, hd.live_init, hd⟩

/-- A symbol that satisfies the hypothesis of Proposition 1 is certified modulo `I` under the
coalesced test. -/
theorem Vacuous.certifiedCo [DecidablePred I] {b : α} (h : A.Vacuous b) : A.CertifiedCo I b :=
  fun q hq hd ↦ absurd hd (h q hq)

/-! ### One cut is enough -/

/-- Safety at the head of every chunk after the first: every chunk is completely tokenizable and the
images under `π_I` concatenate. -/
theorem kept_chunks [DecidablePred I] (x : List α) (rest : List (List α))
    (hsafe : ∀ y ∈ rest, ∃ b, y.head? = some b ∧ A.SafeMod I b)
    (hw : A.Complete (x ++ rest.flatten)) :
    A.Complete x ∧ (∀ y ∈ rest, A.Complete y) ∧
      kept I (A.tok (x ++ rest.flatten)) =
        kept I (A.tok x) ++ (rest.map fun y ↦ kept I (A.tok y)).flatten := by
  induction rest generalizing x with
  | nil => simpa using hw
  | cons y rest ih =>
    obtain ⟨b, hhead, hb⟩ := hsafe y (List.mem_cons_self ..)
    have hrest : ∀ z ∈ rest, ∃ b, z.head? = some b ∧ A.SafeMod I b :=
      fun z hz ↦ hsafe z (List.mem_cons_of_mem _ hz)
    by_cases hx : x = []
    · subst hx
      rw [List.nil_append, List.flatten_cons] at hw ⊢
      obtain ⟨h1, h2, h3⟩ := ih y hrest hw
      refine ⟨by simp [Complete, con], ?_, by simpa using h3⟩
      intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact h1
      · exact h2 z hz
    · obtain ⟨y', rfl⟩ := List.head?_eq_some_iff.1 hhead
      have hpos : 0 < x.length := List.length_pos_iff.2 hx
      obtain ⟨h1, h2, h3⟩ := hb _ hw x.length hpos (by simp) (getElem?_append_flatten_cons hhead)
      rw [List.take_left' rfl] at h1 h3
      rw [List.drop_left' rfl, List.flatten_cons] at h2 h3
      obtain ⟨h4, h5, h6⟩ := ih _ hrest h2
      refine ⟨h1, ?_, ?_⟩
      · intro z hz
        rcases List.mem_cons.1 hz with rfl | hz
        · exact h4
        · exact h5 z hz
      · rw [List.flatten_cons, h3, h6]
        simp

end Automaton

/-- When the offsets `b :: cs` strictly increase and every one of them but the last holds a symbol
satisfying `P`, every chunk they cut begins with a symbol satisfying `P`. -/
theorem slices_head (P : α → Prop) (w : List α) (b : ℕ) (cs : List ℕ)
    (hlt : (b :: cs).Pairwise (· < ·)) (hP : ∀ c ∈ (b :: cs).dropLast, ∃ s, w[c]? = some s ∧ P s) :
    ∀ y ∈ slices w (b :: cs), ∃ s, y.head? = some s ∧ P s := by
  induction cs generalizing b with
  | nil => simp [slices]
  | cons c cs ih =>
    have hbc : b < c := (List.pairwise_cons.1 hlt).1 c (List.mem_cons_self ..)
    intro y hy
    rw [slices] at hy
    rcases List.mem_cons.1 hy with rfl | hy
    · obtain ⟨s, hs, hcs⟩ := hP b (by simp [List.dropLast])
      refine ⟨s, ?_, hcs⟩
      have hne : c - b ≠ 0 := by omega
      simp [List.head?_take, hne, hs]
    · exact ih c (List.pairwise_cons.1 hlt).2 (fun c' hc' ↦ hP c' (by
        rw [List.dropLast_cons_cons]
        exact List.mem_cons_of_mem _ hc')) y hy

/-- A partition whose interior offsets hold symbols with a property gives a first chunk followed by
chunks that each begin with such a symbol. -/
theorem slices_spec_of (P : α → Prop) {w : List α} {cs : List ℕ} (hcs : IsPartition w cs)
    (hP : ∀ c ∈ cs.tail.dropLast, ∃ s, w[c]? = some s ∧ P s) :
    (w = [] ∧ slices w cs = []) ∨
      ∃ x rest, slices w cs = x :: rest ∧ x ++ rest.flatten = w ∧ ∀ y ∈ rest,
        ∃ s, y.head? = some s ∧ P s := by
  obtain ⟨hlt, hhead, hlast⟩ := hcs
  cases cs with
  | nil => simp at hhead
  | cons a cs =>
    obtain rfl : a = 0 := by simpa using hhead
    cases cs with
    | nil =>
      left
      have : w.length = 0 := by simpa using hlast.symm
      exact ⟨List.eq_nil_of_length_eq_zero this, rfl⟩
    | cons b cs =>
      right
      refine ⟨_, _, rfl, ?_, slices_head P w b cs (List.pairwise_cons.1 hlt).2 hP⟩
      have := slices_flatten w 0 (b :: cs) hlt hlast
      rwa [slices, List.flatten_cons, List.drop_zero] at this

namespace Automaton

variable {A : Automaton α σ τ} {I : τ → Prop}

/-- The conclusion of Theorem 3 for any partition at safe symbols: the images under `π_I` of the
scan of the whole and of the concatenated scans of the slices coincide, and every slice is
completely tokenizable. -/
theorem split_invariance_safe [DecidablePred I] {w : List α} (hw : A.Complete w) {cs : List ℕ}
    (hcs : IsPartition w cs) (hsafe : ∀ c ∈ cs.tail.dropLast, ∃ b, w[c]? = some b ∧ A.SafeMod I b) :
    kept I (A.tok w) = kept I ((slices w cs).map A.tok).flatten ∧
      ∀ y ∈ slices w cs, A.Complete y := by
  rcases slices_spec_of (A.SafeMod I) hcs hsafe with ⟨rfl, hs⟩ | ⟨x, rest, hs, rfl, hrest⟩
  · simp [hs]
  · obtain ⟨h1, h2, h3⟩ := kept_chunks x rest hrest hw
    rw [hs]
    refine ⟨?_, ?_⟩
    · rw [h3, List.map_cons, List.flatten_cons, kept_append, kept_flatten, List.map_map]
      rfl
    · intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact h1
      · exact h2 y hy

end Automaton

end SplitPoints
