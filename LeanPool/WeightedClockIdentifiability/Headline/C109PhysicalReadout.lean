/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.WeightedClockIdentifiability.Headline.C109ControlledOrigin
public import LeanPool.WeightedClockIdentifiability.Headline.C109GuardedReadout

/-! Exact controlled readings and affinity in an arbitrary positive
finite exterior, on the determined orientation chart. -/

@[expose] public section

open Matrix C109CycleReduction C109IsolatedIncidence C109MatchedForests C109ControlledOrigin
open CXS61.PhysicalResponse CXS61.PositiveResponse CXS61.PartialStationarity
open CXS61.SharedRankOneCycles
open CXS6106n.CellObservationUniqueness CXS6106n.ActualRankOneOrigin CXS6106n.ConnectedEdgeResponse
open CXS6106n.MatrixObservations CXS6106n.SparseDeterminants CXS6106n.ObservationSeparation

namespace C109PhysicalReadout

variable {F E : Type*}

/-- Lift an intervention while holding every unselected edge at baseline. -/
noncomputable def lift (s : F ↪ E) (d : F → ℝ) : E → ℝ := by
  classical
  exact Function.extend s d 0

theorem lift_apply (s : F ↪ E) (d : F → ℝ) (i : F) : lift s d (s i) = d i := by
  classical
  exact s.injective.extend_apply d 0 i

theorem lift_off (s : F ↪ E) (d : F → ℝ) {e : E} (he : e ∉ Set.range s) : lift s d e = 0 := by
  classical
  exact Function.extend_apply' _ _ _ he

variable [Fintype F] [Fintype E]

/-- Keeping the unselected edges fixed gives exactly the selected pencil,
even if a selected edge shares endpoints with an unselected edge. -/
theorem selected_pencil [DecidableEq F] [DecidableEq E] (s : F ↪ E) (d : F → ℝ) (X : Matrix E E ℝ) :
    (1 + diagonal (lift s d) * X).det =
      (1 + diagonal d * X.submatrix s s).det := by
  let U : Matrix E F ℝ := fun e i ↦ if e = s i then 1 else 0
  let V : Matrix F E ℝ := fun i e ↦ d i * X (s i) e
  have huv : diagonal (lift s d) * X = U * V := by
    ext i j
    rw [Matrix.diagonal_mul]
    change lift s d i * X i j = ∑ k, U i k * V k j
    by_cases hi : i ∈ Set.range s
    · obtain ⟨t,rfl⟩ := hi
      simp [lift_apply, U, V, s.injective.eq_iff, ite_mul]
    · have ht : ∀ t, i ≠ s t := fun t he ↦ hi ⟨t, he.symm⟩
      simp [lift_off s d hi, U, ht]
  have hvu : V * U = diagonal d * X.submatrix s s := by
    ext i j
    rw [Matrix.diagonal_mul]
    change (∑ k, V i k * U k j) = d i * X (s i) (s j)
    simp [V, U, mul_ite]
  rw [huv, Matrix.det_one_add_mul_comm, hvu]

omit [Fintype F] [Fintype E] in
theorem selected_positive (s : F ↪ E) (d : F → ℝ) (hd : ∀ e, 0 < 1 + d e) :
    ∀ e, 0 < 1 + lift s d e := by
  intro e
  by_cases h : e ∈ Set.range s
  · obtain ⟨i,rfl⟩ := h
    rw [lift_apply]
    exact hd i
  · rw [lift_off s d h]
    norm_num

variable {n N : ℕ} [DecidableEq E]

/-- An admissible instance of the manuscript controls on a positive graph.
The rates are in continuous-time coordinates after the source-row transform. -/
structure Model (n N : ℕ) (E : Type*) where
  /-- The source vertex of each oriented edge. -/
  src : E → Fin (N + 1)
  /-- The destination vertex of each oriented edge. -/
  dst : E → Fin (N + 1)
  /-- The embeddings of the controlled vertices and edges, with their orientations. -/
  layout : Layout (n := n) src dst
  /-- The forward rate along each edge, from its source to its destination. -/
  f : E → ℝ
  /-- The reverse rate along each edge, from its destination to its source. -/
  r : E → ℝ
  /-- The multiplicative gain of the sensor occupation readout. -/
  gain : ℝ
  hf : ∀ e, 0 < f e
  hr : ∀ e, 0 < r e
  hg : 0 < gain
  connected : ConnectedToSensor src dst

variable (x : Model n N E)

/-- The physical denominator matrix restricted to the selected controls. -/
noncomputable def A : Matrix (Control n) (Control n) ℝ :=
  (physicalA x.src x.dst x.f x.r).submatrix x.layout.edge x.layout.edge

/-- The physical numerator matrix restricted to the selected controls. -/
noncomputable def B : Matrix (Control n) (Control n) ℝ :=
  (physicalB x.src x.dst x.f x.r).submatrix x.layout.edge x.layout.edge

/-- The physical edge currents restricted to the selected controls. -/
noncomputable def j : Control n → ℝ :=
  physicalCurrent x.src x.dst x.f x.r ∘ x.layout.edge

/-- The return-time potentials restricted to the selected controls. -/
noncomputable def h : Control n → ℝ :=
  physicalPotential x.src x.dst x.f x.r ∘ x.layout.edge

/-- The numerator matrix with entry `(i, k)` divided by `j i * h k`. -/
noncomputable def Z : Matrix (Control n) (Control n) ℝ :=
  normalizedEntries (B x) (j x) (h x)

/-- Original directed rate product, before taking the logarithm. -/
noncomputable def affinityRatio : ℝ :=
  x.f (x.layout.edge c) * (∏ i, x.r (x.layout.edge (path i))) /
    (x.r (x.layout.edge c) * ∏ i, x.f (x.layout.edge (path i)))

/-- The gain-scaled stationary sensor occupation with only selected edges varied. -/
noncomputable def observe (d : Control n → ℝ) : ℝ :=
  reading x.src x.dst x.f x.r x.gain (lift x.layout.edge d)

omit [DecidableEq E] in
theorem physical_pair : A x = B x + vecMulVec (j x) (h x) := by
  have hcol := rateGenerator_column_sum x.src x.dst x.f x.r
  have hoff := rateGenerator_offdiag_nonpos x.src x.dst x.f x.r
    (fun e ↦ le_of_lt (x.hf e)) (fun e ↦ le_of_lt (x.hr e))
  have hd := connected_determinants _ hcol hoff (positive_paths _ _ _ _ x.hf x.hr x.connected)
  exact controlled_pair_origin _ _ _ _ x.layout.edge
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd.2.1))
    (ne_of_gt hd.2.2)

omit [DecidableEq E] in
theorem physical_cycle (hg : ∀ i, signal (j x) (h x) i ≠ 0) :
    cycleStack (Z x) cycle *ᵥ h x = 0 :=
  controlled_cycle_kernel _ _ _ _ x.layout.edge cycle hg (cycles_zero x.layout)

omit [DecidableEq E] in
theorem observe_response (d : Control n → ℝ) (hd : ∀ e, 0 < 1 + d e) :
    observe x d / observe x 0 = response (A x) (B x) d := by
  classical
  have hl : lift x.layout.edge (0 : Control n → ℝ) = 0 := by
    funext e
    by_cases he : e ∈ Set.range x.layout.edge
    · obtain ⟨i,rfl⟩ := he
      exact lift_apply x.layout.edge 0 i
    · exact lift_off x.layout.edge 0 he
  unfold observe
  rw [hl, reading_response _ _ _ _ _ _ x.hf x.hr (selected_positive _ _ hd) x.hg x.connected,
    response, selected_pencil, selected_pencil]
  rfl

omit [DecidableEq E] in
theorem denominator (d : Control n → ℝ) (hd : ∀ e, 0 < 1 + d e) :
    (1 + diagonal d * A x).det ≠ 0 := by
  classical
  have hp := positive_denominator x.src x.dst x.f x.r (lift x.layout.edge d)
    x.hf x.hr (selected_positive x.layout.edge d hd) x.connected
  rw [selected_pencil] at hp
  exact hp

omit [DecidableEq E] in
theorem denominators : Denominators (· ≠ ·) (A x) := by
  constructor
  · intro e d hd
    apply denominator
    have hp : 0 ≤ d := by
      have hs : d = 1 ∨ d = 2 := by simpa only [Finset.mem_insert, Finset.mem_singleton] using hd
      rcases hs with rfl | rfl <;> norm_num
    intro i
    unfold singletonIncrement
    split_ifs <;> linarith
  · intro e f _ d hd
    apply denominator
    have hp : 0 ≤ d := by
      have hs : d = 1 ∨ d = 2 := by simpa only [Finset.mem_insert, Finset.mem_singleton] using hd
      rcases hs with rfl | rfl <;> norm_num
    intro i
    unfold pairIncrement
    split_ifs <;> linarith

omit [DecidableEq E] in
/-- Exact numerator determinant expression for the original affinity. -/
theorem affinity_from_numerator :
    let C := B x
    ((C.submatrix ![b,c] ![b,c]).det * (C.submatrix (forestA n) (forestA n)).det) /
      ((C.submatrix ![a,c] ![a,c]).det * (C.submatrix (forestB n) (forestB n)).det) =
        affinityRatio x := by
  let w := x.layout.vertex
  let T := ((killed (rateGenerator x.src x.dst x.f x.r))⁻¹).submatrix w w
  have hT : T.det ≠ 0 := isUnit_iff_ne_zero.mp
    ((Matrix.isUnit_iff_isUnit_det _).mp (green_unit x.f x.r x.hf x.hr x.connected w))
  have hinj : Function.Injective (![0, Fin.last (n + 2)] : Fin 2 → Vertex n) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · change (0 : Vertex n) = Fin.last (n + 2) at hij
      have hv := congrArg Fin.val hij
      simp at hv
    · change Fin.last (n + 2) = (0 : Vertex n) at hij
      have hv := congrArg Fin.val hij
      simp at hv
    · rfl
  let p : Fin 2 ↪ Fin N := ⟨w ∘ ![0, Fin.last (n + 2)], w.injective.comp hinj⟩
  have hp : (greenPorts T).det ≠ 0 := isUnit_iff_ne_zero.mp
    ((Matrix.isUnit_iff_isUnit_det _).mp (green_unit x.f x.r x.hf x.hr x.connected p))
  simp only
  rw [B, numerator_eq x.layout]
  exact matched_forest_original_ratio _ _ _ _ _ _ T (ne_of_gt (x.hr _)) (ne_of_gt (x.hr _))
    (ne_of_gt (x.hr _)) (fun i ↦ ne_of_gt (x.hf _)) hp hT

end C109PhysicalReadout

end
