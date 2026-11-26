module

public import SplitPoints.ModuloSound

/-!
# The planner of Section 6

Section 6, the planner: each interior boundary slides forward from its equal-division target to the
next offset that holds a certified symbol. The plan is a partition whose interior offsets hold
certified symbols, so Theorems 1 and 3 apply to it. No cost bound is claimed.
-/

@[expose] public section

namespace SplitPoints

universe u v w

variable {α : Type u} {σ : Type v} {τ : Type w}

/-- The first offset at or after `i` that holds a symbol of the set `cert`. -/
def nextAt (cert : α → Bool) (w : List α) (i : ℕ) : Option ℕ :=
  (List.range' i (w.length - i)).find? fun j ↦ (w[j]?).any cert

/-- The interior boundaries: each target slides forward to the next certified symbol beyond the
previous boundary; planning stops when there is none. -/
def cutsFrom (cert : α → Bool) (w : List α) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | prev, t :: ts =>
    match nextAt cert w (max t (prev + 1)) with
    | none => []
    | some c => c :: cutsFrom cert w c ts

/-- The plan for `k` requested chunks: offset `0`, the interior boundaries found from the targets
`i |w| / k`, and `|w|`. -/
def plan (cert : α → Bool) (w : List α) (k : ℕ) : List ℕ :=
  if w = [] then [0]
  else 0 :: cutsFrom cert w 0
    ((List.range (k - 1)).map fun i ↦ (i + 1) * w.length / k) ++ [w.length]

/-- An offset `c` that `nextAt` finds from `i` satisfies `i ≤ c < |w|` and holds a symbol of the set
`cert`. -/
theorem nextAt_spec {cert : α → Bool} {w : List α} {i c : ℕ} (h : nextAt cert w i = some c) :
    i ≤ c ∧ c < w.length ∧ ∃ b, w[c]? = some b ∧ cert b = true := by
  have hmem := List.mem_of_find?_eq_some h
  have hp := List.find?_some h
  rw [List.mem_range'_1] at hmem
  refine ⟨hmem.1, by omega, ?_⟩
  cases hc : w[c]? with
  | none => simp [hc] at hp
  | some b => exact ⟨b, rfl, by simpa [hc] using hp⟩

/-- When no symbol of `w` lies in the set `cert`, `nextAt` finds no offset. -/
theorem nextAt_none {cert : α → Bool} {w : List α} (h : ∀ b ∈ w, cert b = false) (i : ℕ) :
    nextAt cert w i = none := by
  rw [nextAt, List.find?_eq_none]
  intro j _
  cases hj : w[j]? with
  | none => simp
  | some b => simp [h b (List.mem_of_getElem? hj)]

/-- The interior boundaries found after `prev` strictly increase from `prev`, and each lies below
`|w|` and holds a symbol of the set `cert`. -/
theorem cutsFrom_spec (cert : α → Bool) (w : List α) (prev : ℕ) (ts : List ℕ) :
    (prev :: cutsFrom cert w prev ts).Pairwise (· < ·) ∧
      ∀ c ∈ cutsFrom cert w prev ts, c < w.length ∧ ∃ b, w[c]? = some b ∧ cert b = true := by
  induction ts generalizing prev with
  | nil => simp [cutsFrom]
  | cons t ts ih =>
    rw [cutsFrom]
    cases h : nextAt cert w (max t (prev + 1)) with
    | none => simp
    | some c =>
      obtain ⟨hle, hlt, hb⟩ := nextAt_spec h
      obtain ⟨hp, hall⟩ := ih c
      have hpc : prev < c := by omega
      refine ⟨List.pairwise_cons.2 ⟨fun x hx ↦ ?_, hp⟩, fun x hx ↦ ?_⟩
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact hpc
        · exact Nat.lt_trans hpc ((List.pairwise_cons.1 hp).1 x hx)
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨hlt, hb⟩
        · exact hall x hx

/-- The plan is a partition `0 = c₀ < ⋯ < c_m = |w|` each interior offset of which holds a symbol of
`cert`. -/
theorem plan_spec (cert : α → Bool) (w : List α) (k : ℕ) :
    IsPartition w (plan cert w k) ∧
      ∀ c ∈ (plan cert w k).tail.dropLast, ∃ b, w[c]? = some b ∧ cert b = true := by
  unfold plan
  split
  · next h => subst h; simp [IsPartition]
  · next h =>
    obtain ⟨hp, hall⟩ :=
      cutsFrom_spec cert w 0 ((List.range (k - 1)).map fun i ↦ (i + 1) * w.length / k)
    generalize cutsFrom cert w 0
      ((List.range (k - 1)).map fun i ↦ (i + 1) * w.length / k) = cs at hp hall
    have hpos : 0 < w.length := List.length_pos_iff.2 h
    refine ⟨⟨?_, by simp, List.getLast?_concat ..⟩, ?_⟩
    · rw [List.pairwise_append]
      refine ⟨hp, by simp, fun x hx y hy ↦ ?_⟩
      rw [List.mem_singleton.1 hy]
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hpos
      · exact (hall x hx).1
    · intro c hc
      change c ∈ (cs ++ [w.length]).dropLast at hc
      rw [List.dropLast_concat] at hc
      exact (hall c hc).2

/-- When the input holds no symbol of `cert` the plan is a single chunk spanning the whole input. -/
theorem plan_single {cert : α → Bool} {w : List α} (hw : w ≠ []) (h : ∀ b ∈ w, cert b = false)
    (k : ℕ) :
    plan cert w k = [0, w.length] ∧ slices w (plan cert w k) = [w] := by
  have hc : ∀ ts, cutsFrom cert w 0 ts = [] := by
    intro ts
    cases ts with
    | nil => rfl
    | cons t ts => rw [cutsFrom, nextAt_none h]
  have hp : plan cert w k = [0, w.length] := by simp [plan, hw, hc]
  exact ⟨hp, by simp [hp, slices]⟩

namespace Automaton

variable {A : Automaton α σ τ}

/-- The plan over certified symbols: on completely tokenizable input the concatenated per-chunk
streams equal the serial stream. -/
theorem tok_plan {cert : α → Bool} (hcert : ∀ b, cert b = true → A.Certified b) {w : List α}
    (hw : A.Complete w) (k : ℕ) : A.tok w = ((slices w (plan cert w k)).map A.tok).flatten :=
  split_invariance hw (plan_spec cert w k).1 fun c hc ↦
    ((plan_spec cert w k).2 c hc).imp fun _ h ↦ ⟨h.1, hcert _ h.2⟩

/-- The plan over symbols safe modulo `I`: the images under `π_I` coincide and every chunk is
completely tokenizable. -/
theorem kept_plan {I : τ → Prop} [DecidablePred I] {cert : α → Bool}
    (hcert : ∀ b, cert b = true → A.SafeMod I b) {w : List α} (hw : A.Complete w) (k : ℕ) :
    kept I (A.tok w) = kept I ((slices w (plan cert w k)).map A.tok).flatten ∧
      ∀ y ∈ slices w (plan cert w k), A.Complete y :=
  split_invariance_safe hw (plan_spec cert w k).1 fun c hc ↦
    ((plan_spec cert w k).2 c hc).imp fun _ h ↦ ⟨h.1, hcert _ h.2⟩

end Automaton

/-- A plan for three chunks of `xx;xx;xx` at the semicolons, and the single chunk when nothing is
certified. -/
theorem plan_example :
    plan (fun b : ℕ ↦ b == 0) [1, 1, 0, 1, 1, 0, 1, 1] 3 = [0, 2, 5, 8] ∧
      plan (fun _ : ℕ ↦ false) [1, 1, 0, 1, 1, 0, 1, 1] 3 = [0, 8] := by
  decide

end SplitPoints
