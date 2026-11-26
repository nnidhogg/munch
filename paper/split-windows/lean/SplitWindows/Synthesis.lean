module

public import SplitWindows.Armed
public import SplitWindows.Chosen

/-!
# Theorem 10, witnessed synthesis

Section 9.3: Theorem 10 (Witnessed synthesis) and the upper bounds on shortest windows that Theorem
6 quotes from it.

The chosen-origin automaton of Section 6.2 is read as a marked graph, `A.chosenGraph`, whose edges
are the steps `ChosenStep`, with the initial state `U(Q⁺)` and the final states `V(∅, q)`. Its
product with `Fact(Z)`, where `Z` is the trimmed armed-run automaton, is `A.synth`. The product
accepts exactly the windows that the model certifies and that occur in a completely tokenizable
input, the witnessed model certificates (`synth_acceptsWord_iff`). The states it reaches number at
most `K (n + 1) 2 ^ n`, for `n` live states and `K = 2 ^ n + n 2 ^ (n - 1)`, a shortest accepting
path repeats none of them, and so a witnessed model certificate of fewer bytes than that exists when
one exists at all: a search that exhausts the lengths below the bound proves that none exists at any
length.
-/

@[expose] public section

namespace SplitPoints

universe u v w x

namespace MarkedGraph

variable {α : Type u} {μ : Type v} {ι : Type w} {ν : Type x} {κ : Type*} {G : MarkedGraph α μ ι}
  {H : MarkedGraph α ν κ}

/-- The product accepts the intersection of the two languages. -/
theorem prod_acceptsWord_iff {W : List α} :
    (G.prod H).AcceptsWord W ↔ G.AcceptsWord W ∧ H.AcceptsWord W := by
  constructor
  · rintro ⟨ms, h⟩
    exact ⟨⟨_, (prod_accepts_iff.1 h).1⟩, ⟨_, (prod_accepts_iff.1 h).2⟩⟩
  · rintro ⟨⟨ms, s, t, hs, ht, hp⟩, ⟨ns, s', t', hs', ht', hp'⟩⟩
    exact ⟨ms.zip ns, (s, s'), (t, t'), ⟨hs, hs'⟩, ⟨ht, ht'⟩, hp.prod hp'⟩

end MarkedGraph

namespace Automaton

open MarkedGraph ChosenState

variable {α : Type u} {σ : Type v} {τ : Type w} (A : Automaton α σ τ)

/-! ### The chosen-origin automaton as a graph -/

/-- The chosen-origin automaton as a marked graph with trivial marks: the edges are the steps
`ChosenStep`, the initial state is `U(Q⁺)` and the final states are the `V(∅, q)`. -/
def chosenGraph : MarkedGraph α Unit (ChosenState σ) where
  Edge s b _ t := A.ChosenStep s b t
  Init s := s = A.chosenInit
  Final s := ∃ q, s = V ∅ q

/-- The product of the chosen-origin automaton with `Fact(Z)`. -/
def synth : MarkedGraph α (Unit × Bool) (ChosenState σ × ArmedState σ) :=
  A.chosenGraph.prod A.armed.fact

variable {A}

/-- The paths of the graph are the runs of the chosen-origin automaton. -/
theorem chosenGraph_path_iff {s t : ChosenState σ} {W : List α} {ms : List Unit} :
    A.chosenGraph.Path s W ms t ↔ ms.length = W.length ∧ ∃ ts, A.ChosenRun s W ts t := by
  induction W generalizing s ms with
  | nil =>
    rw [path_nil_iff]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨rfl, [], rfl, rfl⟩
    · rintro ⟨hl, ts, -, rfl⟩
      exact ⟨List.length_eq_zero_iff.1 hl, rfl⟩
  | cons b W ih =>
    rw [path_cons_iff]
    constructor
    · rintro ⟨m, ms', r, rfl, he, hp⟩
      obtain ⟨hl, ts, hr⟩ := ih.1 hp
      exact ⟨by simp [hl], r :: ts, r, ts, he, rfl, hr⟩
    · rintro ⟨hl, ts, s', ts', he, rfl, hr⟩
      cases ms with
      | nil => simp at hl
      | cons m ms' => exact ⟨m, ms', s', rfl, he, ih.2 ⟨by simpa using hl, ts', hr⟩⟩

/-- The graph accepts exactly what the chosen-origin automaton accepts. -/
theorem chosenGraph_acceptsWord_iff {W : List α} :
    A.chosenGraph.AcceptsWord W ↔ A.ChosenAccepts W := by
  constructor
  · rintro ⟨ms, s, t, rfl, ⟨q, rfl⟩, hp⟩
    obtain ⟨-, ts, hr⟩ := chosenGraph_path_iff.1 hp
    exact ⟨ts, q, hr⟩
  · rintro ⟨ts, q, hr⟩
    exact ⟨List.replicate W.length (), _, _, rfl, ⟨q, rfl⟩,
      chosenGraph_path_iff.2 ⟨by simp, ts, hr⟩⟩

/-- By Theorem 4 the graph accepts exactly the windows the model certifies. -/
theorem chosenGraph_acceptsWord_iff_modelCertifies {W : List α} :
    A.chosenGraph.AcceptsWord W ↔ ∃ o, A.ModelCertifies W o :=
  chosenGraph_acceptsWord_iff.trans (chosenAccepts_iff W)

/-- A run enters one state per byte, and it ends in the last state entered. -/
theorem ChosenRun.length_and_last {s t : ChosenState σ} {z : List α} {ts : List (ChosenState σ)}
    (h : A.ChosenRun s z ts t) : ts.length = z.length ∧ (s :: ts)[z.length]? = some t := by
  induction z generalizing s ts with
  | nil =>
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  | cons b z ih =>
    obtain ⟨s', ts', -, rfl, hr⟩ := h
    obtain ⟨hl, hlast⟩ := ih hr
    exact ⟨by simp [hl], by simpa using hlast⟩

/-! ### Theorem 10 -/

/-- **Theorem 10** (Witnessed synthesis), the language: the product of the chosen-origin automaton
with `Fact(Z)` accepts exactly the witnessed model certificates, the windows that the model
certifies at some origin and that occur in a completely tokenizable input. -/
theorem synth_acceptsWord_iff {W : List α} :
    A.synth.AcceptsWord W ↔ (∃ o, A.ModelCertifies W o) ∧ A.Occurs W := by
  rw [synth, prod_acceptsWord_iff,
    chosenGraph_acceptsWord_iff_modelCertifies, armed_fact_acceptsWord_iff]

/-- Theorem 10, what an accepted window comes with: its origin, which is unique, and a completely
tokenizable input `u W v` in which, by Theorem 1, the token covering the last byte of the occurrence
begins at that origin. -/
theorem synth_acceptsWord_data {W : List α} (h : A.synth.AcceptsWord W) :
    ∃ o, A.ModelCertifies W o ∧ (∀ o', A.ModelCertifies W o' → o' = o) ∧
      ∃ u v : List α, A.Complete (u ++ W ++ v) ∧
        A.Covers (u ++ W ++ v) (u.length + o) (u.length + W.length - 1) := by
  obtain ⟨⟨o, hc⟩, u, v, hx⟩ := synth_acceptsWord_iff.1 h
  exact ⟨o, hc, fun o' h' ↦ modelCertifies_unique h' hc, u, v, hx, hc.certifiedWindow.2 u v hx⟩

/-- Theorem 10, the origin read from the path: on an accepting path of the product over a window
certified at `o`, the chosen-origin component is in a `U` state after the byte at offset `i` exactly
when `i` lies before `o`. -/
theorem synth_path_origin {W : List α} {o : ℕ} (hc : A.ModelCertifies W o)
    {s r t : ChosenState σ × ArmedState σ} {ms : List (Unit × Bool)} {i : ℕ} (hi : i < W.length)
    (hs : A.synth.Init s) (ht : A.synth.Final t)
    (h₁ : A.synth.Path s (W.take (i + 1)) (ms.take (i + 1)) r)
    (h₂ : A.synth.Path r (W.drop (i + 1)) (ms.drop (i + 1)) t) :
    (∃ S, r.1 = U S) ↔ i < o := by
  obtain ⟨-, ts₁, hr₁⟩ := chosenGraph_path_iff.1 (prod_path_iff.1 h₁).1
  obtain ⟨-, ts₂, hr₂⟩ := chosenGraph_path_iff.1 (prod_path_iff.1 h₂).1
  obtain ⟨q, hq⟩ := ht.1
  have hs1 : s.1 = A.chosenInit := hs.1
  rw [hs1] at hr₁
  rw [hq] at hr₂
  have hrun := hr₁.append hr₂
  rw [List.take_append_drop] at hrun
  obtain ⟨hl, hlast⟩ := hr₁.length_and_last
  have hlen : (W.take (i + 1)).length = i + 1 := by rw [List.length_take]; omega
  rw [hlen] at hl hlast
  have hget : (ts₁ ++ ts₂)[i]? = some r.1 := by
    rw [List.getElem?_append_left (by omega)]
    simpa using hlast
  have h := (hrun.leaves_U_at_origin hc hi).2
  rw [hget] at h
  simpa using h

/-- Every state the product reaches is a pair of a state the chosen-origin automaton reaches and a
state of `Z`. -/
theorem synth_reach {s : ChosenState σ × ArmedState σ} (h : A.synth.Reach s) :
    (∃ W ts, A.ChosenRun A.chosenInit W ts s.1) ∧ A.armed.Retained s.2 := by
  obtain ⟨i, W, ms, hi, hp⟩ := h
  obtain ⟨hp₁, hp₂⟩ := prod_path_iff.1 hp
  obtain ⟨-, ts, hr⟩ := chosenGraph_path_iff.1 hp₁
  have hi1 : i.1 = A.chosenInit := hi.1
  rw [hi1] at hr
  exact ⟨⟨W, ts, hr⟩, (fact_path_iff.1 hp₂).retained_of_trim hi.2⟩

variable (A) in
/-- The pairs of a state the chosen-origin automaton reaches and a state of `Z`. -/
def synthStates : Set (ChosenState σ × ArmedState σ) :=
  {t | ∃ W ts, A.ChosenRun A.chosenInit W ts t} ×ˢ {s | A.armed.Retained s}

/-- An initial state of the product with `Fact(Z)` is among the pairs of `synthStates`. -/
theorem synth_init_mem {s : ChosenState σ × ArmedState σ} (h : A.synth.Init s) :
    s ∈ A.synthStates :=
  synth_reach (Reach.of_init h)

/-- An edge of the product with `Fact(Z)` from a pair of `synthStates` leads to a pair of
`synthStates`. -/
theorem synthStates_closed ⦃s : ChosenState σ × ArmedState σ⦄ ⦃b : α⦄ ⦃m : Unit × Bool⦄
    ⦃t : ChosenState σ × ArmedState σ⦄ (hs : s ∈ A.synthStates) (h : A.synth.Edge s b m t) :
    t ∈ A.synthStates := by
  obtain ⟨⟨W, ts, hr⟩, -⟩ := hs
  refine ⟨⟨W ++ [b], ts ++ [t.1], hr.append ⟨t.1, [], h.1, rfl, rfl, rfl⟩⟩, h.2.2.2⟩

/-- There are at most `K (n + 1) 2 ^ n` such pairs, for `n` live states and
`K = 2 ^ n + n 2 ^ (n - 1)`. -/
theorem ncard_synthStates_le [Finite σ] :
    A.synthStates.ncard ≤
      (2 ^ {q | A.Live q}.ncard + {q | A.Live q}.ncard * 2 ^ ({q | A.Live q}.ncard - 1)) *
        (({q | A.Live q}.ncard + 1) * 2 ^ {q | A.Live q}.ncard) := by
  rw [synthStates, Set.ncard_prod]
  exact Nat.mul_le_mul ncard_chosenReachable_le ncard_armed_retained_le

/-- **Theorem 10** (Witnessed synthesis), the count: the product reaches at most `K (n + 1) 2 ^ n`
states, for `n` live states and `K = 2 ^ n + n 2 ^ (n - 1)`. -/
theorem ncard_synth_reach_le [Finite σ] :
    {s | A.synth.Reach s}.ncard ≤
      (2 ^ {q | A.Live q}.ncard + {q | A.Live q}.ncard * 2 ^ ({q | A.Live q}.ncard - 1)) *
        (({q | A.Live q}.ncard + 1) * 2 ^ {q | A.Live q}.ncard) :=
  (Set.ncard_le_ncard (fun _ h ↦ synth_reach h) (Set.toFinite _)).trans ncard_synthStates_le

/-- A shortest accepting path of the product repeats no state: an accepted window can be replaced by
an accepted window of fewer than `K (n + 1) 2 ^ n` bytes. -/
theorem exists_short_synth_acceptsWord [Finite σ] {W : List α} (h : A.synth.AcceptsWord W) :
    ∃ W', A.synth.AcceptsWord W' ∧ W'.length <
      (2 ^ {q | A.Live q}.ncard + {q | A.Live q}.ncard * 2 ^ ({q | A.Live q}.ncard - 1)) *
        (({q | A.Live q}.ncard + 1) * 2 ^ {q | A.Live q}.ncard) := by
  obtain ⟨ms, h⟩ := h
  obtain ⟨W', ms', h', hlt⟩ := h.exists_length_lt
    (Set.toFinite A.synthStates) (fun _ ↦ synth_init_mem)
    synthStates_closed
  exact ⟨W', ⟨ms', h'⟩, hlt.trans_le ncard_synthStates_le⟩

/-- **Theorem 10** (Witnessed synthesis), the length: if a witnessed model certificate exists, one
of fewer than `K (n + 1) 2 ^ n` bytes exists. -/
theorem exists_short_witnessed_modelCertifies [Finite σ]
    (h : ∃ W o, A.ModelCertifies W o ∧ A.Occurs W) :
    ∃ W o, A.ModelCertifies W o ∧ A.Occurs W ∧ W.length <
      (2 ^ {q | A.Live q}.ncard + {q | A.Live q}.ncard * 2 ^ ({q | A.Live q}.ncard - 1)) *
        (({q | A.Live q}.ncard + 1) * 2 ^ {q | A.Live q}.ncard) := by
  obtain ⟨W, o, hc, hocc⟩ := h
  obtain ⟨W', h', hlt⟩ := exists_short_synth_acceptsWord (synth_acceptsWord_iff.2 ⟨⟨o, hc⟩, hocc⟩)
  obtain ⟨⟨o', hc'⟩, hocc'⟩ := synth_acceptsWord_iff.1 h'
  exact ⟨W', o', hc', hocc', hlt⟩

/-- **Theorem 10** (Witnessed synthesis), exhaustion: if no window of fewer than `K (n + 1) 2 ^ n`
bytes is a witnessed model certificate, none is at any length. -/
theorem not_witnessed_modelCertifies_of_short [Finite σ]
    (h : ∀ W o, W.length <
    (2 ^ {q | A.Live q}.ncard + {q | A.Live q}.ncard * 2 ^ ({q | A.Live q}.ncard - 1)) *
        (({q | A.Live q}.ncard + 1) * 2 ^ {q | A.Live q}.ncard) →
          ¬ (A.ModelCertifies W o ∧ A.Occurs W))
    (W : List α) (o : ℕ) : ¬ (A.ModelCertifies W o ∧ A.Occurs W) := fun hW ↦ by
  obtain ⟨W', o', hc', hocc', hlt⟩ := exists_short_witnessed_modelCertifies ⟨W, o, hW⟩
  exact h W' o' hlt ⟨hc', hocc'⟩

/-- **Theorem 10** (Witnessed synthesis), the search's answer: if a witnessed model certificate
exists, there is a shortest one, it has fewer than `K (n + 1) 2 ^ n` bytes, and it comes with its
origin and a completely tokenizable input `u W v` in which the token covering the last byte of the
occurrence begins at that origin. -/
theorem exists_shortest_witnessed_modelCertifies [Finite σ]
    (h : ∃ W o, A.ModelCertifies W o ∧ A.Occurs W) :
    ∃ (W : List α) (o : ℕ) (u v : List α), A.ModelCertifies W o ∧ A.Complete (u ++ W ++ v) ∧
      A.Covers (u ++ W ++ v) (u.length + o) (u.length + W.length - 1) ∧
      (∀ W' o', A.ModelCertifies W' o' → A.Occurs W' → W.length ≤ W'.length) ∧
      W.length <
        (2 ^ {q | A.Live q}.ncard + {q | A.Live q}.ncard * 2 ^ ({q | A.Live q}.ncard - 1)) *
        (({q | A.Live q}.ncard + 1) * 2 ^ {q | A.Live q}.ncard) := by
  classical
  have hex : ∃ n, ∃ W o, A.ModelCertifies W o ∧ A.Occurs W ∧ W.length = n := by
    obtain ⟨W, o, hc, hocc⟩ := h
    exact ⟨_, W, o, hc, hocc, rfl⟩
  obtain ⟨W, o, hc, ⟨u, v, hx⟩, hlen⟩ := Nat.find_spec hex
  have hmin : ∀ W' o', A.ModelCertifies W' o' → A.Occurs W' →
    W.length ≤ W'.length := fun W' o' hc' hocc' ↦ by
    rw [hlen]
    exact Nat.find_min' hex ⟨W', o', hc', hocc', rfl⟩
  obtain ⟨W', o', hc', hocc', hlt⟩ := exists_short_witnessed_modelCertifies h
  exact ⟨W, o, u, v, hc, hx, hc.certifiedWindow.2 u v hx, hmin, (hmin W' o' hc' hocc').trans_lt hlt⟩

/-! ### The upper bounds of Theorem 6 -/

/-- **Theorem 6** (Long windows), the upper bounds: over `n` live states, with
`K = 2 ^ n + n 2 ^ (n - 1)`, a shortest model-certified window has fewer than `K` bytes, by
Corollary 1, and a shortest witnessed one fewer than `K (n + 1) 2 ^ n`, the size of the product of
Theorem 10. -/
theorem shortest_window_upper_bounds [Finite σ] :
    ((∃ W o, A.ModelCertifies W o) → ∃ W o, A.ModelCertifies W o ∧
        W.length <
          2 ^ {q | A.Live q}.ncard + {q | A.Live q}.ncard * 2 ^ ({q | A.Live q}.ncard - 1)) ∧
      ((∃ W o, A.ModelCertifies W o ∧ A.Occurs W) → ∃ W o, A.ModelCertifies W o ∧ A.Occurs W ∧
        W.length <
          (2 ^ {q | A.Live q}.ncard + {q | A.Live q}.ncard * 2 ^ ({q | A.Live q}.ncard - 1)) *
          (({q | A.Live q}.ncard + 1) * 2 ^ {q | A.Live q}.ncard)) := by
  refine ⟨fun h ↦ ?_, exists_short_witnessed_modelCertifies⟩
  obtain ⟨W, o, hc, hle⟩ := exists_short_modelCertifies h
  have hpos : 0 < 2 ^ {q | A.Live q}.ncard := Nat.two_pow_pos _
  exact ⟨W, o, hc, by omega⟩

end Automaton

end SplitPoints

namespace SplitWindows

namespace Examples

open SplitPoints SplitPoints.Automaton SplitPoints.MarkedGraph SplitWindows.Examples.Sym

/-- Over `{0, 00, 01}` the product accepts the window `10`, which the model certifies at origin `1`
and which occurs in `010`, and it rejects `1001`, which the model certifies only vacuously: no
completely tokenizable input contains it. -/
theorem vacuous_synth :
    vacuous.synth.AcceptsWord [n1, n0] ∧ vacuous.chosenGraph.AcceptsWord [n1, n0, n0, n1] ∧
      ¬ vacuous.synth.AcceptsWord [n1, n0, n0, n1] := by
  refine ⟨synth_acceptsWord_iff.2 ⟨⟨1, by decide⟩, [n0], [], by decide⟩,
    chosenGraph_acceptsWord_iff_modelCertifies.2 ⟨2, vacuous_certifies⟩, fun h ↦ ?_⟩
  exact vacuous_not_occurs (synth_acceptsWord_iff.1 h).2

end Examples

end SplitWindows
