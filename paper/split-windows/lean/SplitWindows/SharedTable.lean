module

public import SplitWindows.GapReduction
public import SplitWindows.Semantics

/-!
# The shared-table variant of the reduction

The shared-table variant of the reduction of Section 6.3, from the proof of Theorem 6 (Long
windows). When the sources have the same transitions and the same accepting state,
`A_i = (Q, δ, s_i, {f})`, the token automaton of Table 1 can hold `Q` once in place of its `m`
copies. That automaton has `|Q| + 2m + 6` states and accepts the words the automaton of the
reduction accepts over these sources, so the model has the same certificates and the scan the same
tokens: Lemmas 4 and 5, Corollary 2 and the correctness of the reduction hold for it, with a common
word read as a word that sends every `s_i` to `f`. Every state is live when the table is strongly
connected. The existence of tables whose shortest such words are exponentially long is a cited
result and is not part of this file.
-/

@[expose] public section

namespace SplitWindows

namespace Reduction

open SplitPoints SplitPoints.Automaton

/-- The states of the token automaton that holds the table once: the root, `E`, `G`, `Y`, the
timers, the headers, and the states of `Q`. -/
inductive TSt (Q : Type) (m : ℕ) where
  /-- The root `q₀`. -/
  | root
  /-- The error state. -/
  | E
  /-- The guard. -/
  | G
  /-- The result state. -/
  | Y
  /-- The timer `T j`. -/
  | T (j : Fin (m + 1))
  /-- The header `H j`. -/
  | H (j : Fin (m + 1))
  /-- The state `q` of the shared table. -/
  | N (q : Q)

variable {Q : Type} {m : ℕ} (δ : Q → Bool → Q) (s : Fin m → Q) (f : Q)

open Classical in
/-- The transitions of Table 1 with the rows of the source copies replaced by one row for each state
`q` of `Q`: `#` is undefined at `f` alone, and `t` leads from the header `H i` to `s i`. -/
noncomputable def tstep : TSt Q m → Sym → Option (TSt Q m)
  | .root, .r => some (.H 0)
  | .root, .hash => some .Y
  | .root, .t => none
  | .root, .x _ => none
  | .E, .r => some (.T (Fin.last m))
  | .E, .t => some .E
  | .E, .hash => some .E
  | .E, .x _ => some .E
  | .G, .r => some (.T (Fin.last m))
  | .G, .t => some .E
  | .G, .hash => none
  | .G, .x _ => some .G
  | .Y, .r => some (.T (Fin.last m))
  | .Y, .t => some .E
  | .Y, .hash => some .E
  | .Y, .x _ => some .E
  | .T j, .r => some (.T ⟨j - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩)
  | .T j, .t => if (j : ℕ) = 0 then some .G else some .E
  | .T _, .hash => some .E
  | .T _, .x _ => some .E
  | .H j, .r => some (.H ⟨min (j + 1) m, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)
  | .H j, .t => if h : (j : ℕ) < m then some (.N (s ⟨j, h⟩)) else some .G
  | .H _, .hash => some .E
  | .H _, .x _ => some .E
  | .N _, .r => some (.T (Fin.last m))
  | .N _, .t => some .E
  | .N q, .hash => if q = f then none else some .E
  | .N q, .x c => some (.N (δ q c))

/-- The token automaton that holds the table once, with one token kind. The root is the only state
that does not accept. -/
noncomputable def taut : Automaton Sym (TSt Q m) Unit where
  step := tstep δ s f
  init := .root
  accept
    | .root => none
    | _ => some ()

/-- The map that merges the `m` copies of the table. -/
def tmerge : St (shared δ s f) → TSt Q m
  | .root => .root
  | .E => .E
  | .G => .G
  | .Y => .Y
  | .T j => .T j
  | .H j => .H j
  | .C _ q => .N q

open Classical in
/-- Merging the copies commutes with the transitions: the transition of the merge of `p` on `c` is
the merge of the transition of `p` on `c`. -/
theorem tmerge_step (p : St (shared δ s f)) (c : Sym) :
    (taut δ s f).step (tmerge δ s f p) c = ((aut (shared δ s f)).step p c).map (tmerge δ s f) := by
  cases p with
  | root => cases c <;> rfl
  | E => cases c <;> rfl
  | G => cases c <;> rfl
  | Y => cases c <;> rfl
  | T j =>
    cases c with
    | x c => rfl
    | r => rfl
    | hash => rfl
    | t =>
      have e1 : (taut δ s f).step (tmerge δ s f (.T j)) Sym.t = if (j : ℕ) =
        0 then some .G else some .E := rfl
      have e2 : (aut (shared δ s f)).step (.T j) Sym.t = if (j : ℕ) =
        0 then some .G else some .E := rfl
      rw [e1, e2]
      by_cases h : (j : ℕ) = 0
      · rw [ite_eq_left h, ite_eq_left h]
        rfl
      · rw [ite_eq_right h, ite_eq_right h]
        rfl
  | H j =>
    cases c with
    | x c => rfl
    | r => rfl
    | hash => rfl
    | t =>
      have e1 : (taut δ s f).step (tmerge δ s f (.H j)) Sym.t =
          if h : (j : ℕ) < m then some (.N (s ⟨j, h⟩)) else some .G := rfl
      have e2 : (aut (shared δ s f)).step (.H j) Sym.t =
          if h : (j : ℕ) < m then some (.C ⟨j, h⟩ (s ⟨j, h⟩)) else some .G := rfl
      rw [e1, e2]
      by_cases h : (j : ℕ) < m
      · rw [dite_eq_left h, dite_eq_left h]
        rfl
      · rw [dite_eq_right h, dite_eq_right h]
        rfl
  | C i q =>
    cases c with
    | x c => rfl
    | r => rfl
    | t => rfl
    | hash =>
      have e1 : (taut δ s f).step (tmerge δ s f (.C i q)) Sym.hash = if q =
        f then none else some .E := rfl
      have e2 : (aut (shared δ s f)).step (.C i q) Sym.hash = if q = f then none else some .E := rfl
      rw [e1, e2]
      by_cases h : q = f
      · rw [ite_eq_left h, ite_eq_left h]
        rfl
      · rw [ite_eq_right h, ite_eq_right h]
        rfl

/-- A state and its merge accept alike. -/
theorem tmerge_accept (p : St (shared δ s f)) :
    (taut δ s f).accept (tmerge δ s f p) = (aut (shared δ s f)).accept p := by
  cases p <;> rfl

/-- The automaton that holds the table once accepts the words the automaton of the reduction accepts
over the sources `(Q, δ, s i, {f})`. -/
theorem word_shared (g : List Sym) : (aut (shared δ s f)).Word g ↔ (taut δ s f).Word g :=
  word_hom (tmerge δ s f) (tmerge_step δ s f) rfl (tmerge_accept δ s f) g

/-- The model has the same certificates over the two automata. -/
theorem modelCertifies_shared (W : List Sym) (o : ℕ) :
    (taut δ s f).ModelCertifies W o ↔ (aut (shared δ s f)).ModelCertifies W o :=
  (modelCertifies_congr (word_shared δ s f)).symm

/-- Two token sequences with one token kind and the same lengths are equal. -/
theorem tok_eq_of_lengths {ts ts' : List (Unit × ℕ)} (h : ts.map Prod.snd = ts'.map Prod.snd) :
    ts = ts' :=
  List.map_injective_iff.2 (fun _ _ hab ↦ Prod.ext rfl hab) h

/-- The two automata emit the same tokens on every input. -/
theorem tok_shared (x : List Sym) : (taut δ s f).tok x = (aut (shared δ s f)).tok x :=
  tok_eq_of_lengths (tok_lengths_congr (word_shared δ s f) x).symm

/-- Lemma 4 for the automaton that holds the table once, first claim: if `w` sends every `s i` to
`f`, the window `r^(m+1) t w #` is model-certified at its last byte. -/
theorem common_word_to_window_shared {w : List Bool} (hw : ∀ i, w.foldl δ (s i) = f) :
    (taut δ s f).ModelCertifies (block (m + 1) w) ((block (m + 1) w).length - 1) :=
  (modelCertifies_shared δ s f _ _).2 (common_word_to_window (shared δ s f) hw)

/-- Lemma 4 for the automaton that holds the table once, second claim: the window scans as two
tokens, the second its final byte. -/
theorem tok_block_shared (w : List Bool) :
    (taut δ s f).tok (block (m + 1) w) = [((), (block (m + 1) w).length - 1), ((), 1)] := by
  rw [tok_shared, tok_block]

/-- The window `r^(m+1) t w #` is completely tokenizable over the automaton that holds the table
once. -/
theorem complete_block_shared (w : List Bool) : (taut δ s f).Complete (block (m + 1) w) :=
  (complete_congr (word_shared δ s f) _).1 (complete_block (shared δ s f) w)

/-- The window `r^(m+1) t w #` occurs over the automaton that holds the table once. -/
theorem occurs_block_shared (w : List Bool) : (taut δ s f).Occurs (block (m + 1) w) :=
  (occurs_congr (word_shared δ s f) _).1 (occurs_block (shared δ s f) w)

/-- Lemma 5 for the automaton that holds the table once: if the model certifies a window, it
certifies a prefix of it of the form `P r^L t w #` at its last byte, with `L ≥ m + 1` and `w` a word
that sends every `s i` to `f`. -/
theorem window_to_common_word_shared {W : List Sym} (h : ∃ o, (taut δ s f).ModelCertifies W o) :
    ∃ (P : List Sym) (L : ℕ) (w : List Bool), P ++ block L w <+: W ∧
      (taut δ s f).ModelCertifies (P ++ block L w) ((P ++ block L w).length - 1) ∧ m + 1 ≤ L ∧
      ∀ i, w.foldl δ (s i) = f := by
  obtain ⟨o, ho⟩ := h
  obtain ⟨P, L, w, hpre, hcert, hL, hw⟩ :=
    window_to_common_word (shared δ s f) ⟨o, (modelCertifies_shared δ s f _ _).1 ho⟩
  exact ⟨P, L, w, hpre, (modelCertifies_shared δ s f _ _).2 hcert, hL, hw⟩

/-- The reduction for the automaton that holds the table once: a model-certified window exists
exactly when some word sends every `s i` to `f`. -/
theorem exists_modelCertifies_iff_shared :
    (∃ W o, (taut δ s f).ModelCertifies W o) ↔ ∃ w : List Bool, ∀ i, w.foldl δ (s i) = f := by
  simp only [modelCertifies_shared]
  exact exists_modelCertifies_iff (shared δ s f)

/-- The same for the witnessed question: a model-certified window that occurs in a completely
tokenizable input exists exactly when some word sends every `s i` to `f`. -/
theorem exists_witnessed_iff_shared :
    (∃ W o, (taut δ s f).ModelCertifies W o ∧ (taut δ s f).Occurs W) ↔
      ∃ w : List Bool, ∀ i, w.foldl δ (s i) = f := by
  simp only [modelCertifies_shared, ← occurs_congr (word_shared δ s f)]
  exact exists_witnessed_iff (shared δ s f)

/-- Corollary 2 for the automaton that holds the table once: if `ℓ` is the length of a shortest word
that sends every `s i` to `f`, a shortest model-certified window has length `ℓ + m + 3`, and so does
a shortest one that occurs in a completely tokenizable input. -/
theorem minimum_length_shared {ℓ : ℕ}
    (hℓ : IsLeast {n | ∃ w : List Bool, (∀ i, w.foldl δ (s i) = f) ∧ w.length = n} ℓ) :
    IsLeast {n | ∃ W o, (taut δ s f).ModelCertifies W o ∧ W.length = n} (ℓ + m + 3) ∧
      IsLeast {n | ∃ W o, (taut δ s f).ModelCertifies W o ∧ (taut δ s f).Occurs W ∧ W.length = n}
        (ℓ + m + 3) := by
  simp only [modelCertifies_shared, ← occurs_congr (word_shared δ s f)]
  exact minimum_length (shared δ s f) hℓ

/-- The states of the automaton that holds the table once, sorted by kind. -/
def tstEquiv (Q : Type) (m : ℕ) : TSt Q m ≃ (Fin 4 ⊕ (Fin (m + 1) ⊕ Fin (m + 1))) ⊕ Q where
  toFun
    | .root => .inl (.inl 0)
    | .E => .inl (.inl 1)
    | .G => .inl (.inl 2)
    | .Y => .inl (.inl 3)
    | .T j => .inl (.inr (.inl j))
    | .H j => .inl (.inr (.inr j))
    | .N q => .inr q
  invFun
    | .inl (.inl 0) => .root
    | .inl (.inl 1) => .E
    | .inl (.inl 2) => .G
    | .inl (.inl 3) => .Y
    | .inl (.inr (.inl j)) => .T j
    | .inl (.inr (.inr j)) => .H j
    | .inr q => .N q
  left_inv := by rintro (_ | _ | _ | _ | j | j | q) <;> rfl
  right_inv := by
    rintro ((j | j | j) | q)
    · fin_cases j <;> rfl
    · rfl
    · rfl
    · rfl

/-- The automaton that holds the table once has finitely many states when `Q` is finite. -/
instance [Finite Q] : Finite (TSt Q m) := Finite.of_equiv _ (tstEquiv Q m).symm

/-- The automaton that holds the table once has `|Q| + 2m + 6` states. -/
theorem card_tSt [Finite Q] : Nat.card (TSt Q m) = Nat.card Q + 2 * m + 6 := by
  rw [Nat.card_congr (tstEquiv Q m), Nat.card_sum, Nat.card_sum, Nat.card_sum]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
  omega

/-- Every state of the automaton that holds the table once is live when the table is strongly
connected and there is at least one source: every state but the root accepts, and the states of `Q`
are reached from `s 0`. -/
theorem live_all_shared (hsc : ∀ p q : Q, ∃ w : List Bool, w.foldl δ p = q) (hm : 1 ≤ m)
    (q : TSt Q m) :
    (taut δ s f).Live q := by
  have hom : ∀ p, (aut (shared δ s f)).Live p → (taut δ s f).Live (tmerge δ s f p) := fun p hp ↦
    Live.hom (tmerge δ s f) (tmerge_step δ s f) rfl (tmerge_accept δ s f) hp
  have hroot := live_root (shared δ s f)
  cases q with
  | root => exact hom .root hroot
  | E => exact hom .E (live_E _)
  | Y => exact hom .Y (live_Y _)
  | G => exact hom .G (live_of_run _ hroot (run_block _ _))
  | H j =>
    refine hom (.H j) (live_of_run _ hroot (u := List.replicate (j + 1) Sym.r) ?_)
    rw [run_root_r]
    simp only [Option.some.injEq, St.H.injEq, Fin.ext_iff]
    omega
  | T j =>
    refine hom (.T j) (live_of_run _ (live_E _) (u := List.replicate (1 + (m - j)) Sym.r) ?_)
    rw [← List.replicate_append_replicate, run_append_eq_some]
    refine ⟨.T (Fin.last m), rfl, ?_⟩
    rw [run_T_r]
    simp only [Option.some.injEq, St.T.injEq, Fin.ext_iff, Fin.val_last]
    omega
  | N q =>
    obtain ⟨w, hw⟩ := hsc (s ⟨0, by omega⟩) q
    have h := live_of_run _ hroot (run_head (shared δ s f) ⟨0, by omega⟩ w)
    have e : (shared δ s f).srun ⟨0, by omega⟩ ((shared δ s f).s ⟨0, by omega⟩) w = q := hw
    rw [e] at h
    exact hom _ h

end Reduction

end SplitWindows
