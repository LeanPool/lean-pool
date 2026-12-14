/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PrimaryBlockWalkLocalAuxColumn
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CrossingCostLocalAuxMeasure
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MergeWorldMeasurePreserving

/-!
# Helpers for `primaryBlockWalk_local`: the cost and the walk of a column are almost surely local

Source: Part V, Sections 9.2 and 9.5.

* `column_ae`: for almost every `w` and almost every `v` the cost of the column `i` and its walk in
the grid world are the
  same in `mergeWorld R w v` as in `w`, for every region `R` containing the regions of the column.
  Almost surely `w` and the
  merge track the nominal lines of `G` and of the two walls (the merge has the world law again,
  `mergeWorld_measurePreserving`), and `column_eq` applies.
* `column_ae_master`: the same for the cost `Z_i` and the walk of the column of the master world,
through the primary
  completion (`completionWorld_mergeWorld`, `ae_ae_comp`).
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal
open AhlbergHoffman.Strict.Improvement.LinkLocalityAux
  AhlbergHoffman.Strict.Improvement.CrossingCostLocalAux

namespace AhlbergHoffman.Strict.Improvement.PrimaryBlockWalkLocalAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-- Almost surely in the grid world the cost of the column `i` and its walk do not see the merge
along a region
containing the regions of the column. -/
theorem column_ae (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (π : RoadPair P g n) (φ : ℝ) (i : ℤ) (R : Set Plane) (hn : latticeConstant g ≤ n) (hr : roundErr
    g n ≤ 1 / 2)
    (hφ0 : 0 ≤ φ) (hφ1 : φ < 1)
    (hex0 : ∀ j : Fin 2, ∃ z : ℤ, ((n : ℝ) • ((i : ℝ) • directionA g + φ • directionB g)) j = z)
    (hex1 : ∀ j : Fin 2, ∃ z : ℤ, ((n : ℝ) • (((i + 1 : ℤ) : ℝ) • directionA g + φ • directionB g))
    j = z)
    (hR : Region g n φ i R)
    (htrack : ∀ c : RoadCopy (Bool × ℤ),
      letI := worldMeasurableSpace π.U (Bool × ℤ)
      ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)), Tracks π c x) :
    letI := worldMeasurableSpace π.U (Bool × ℤ)
    ∀ᵐ w ∂(worldLaw P π.U (Bool × ℤ)), ∀ᵐ v ∂(worldLaw P π.U (Bool × ℤ)),
      gCost π φ i (mergeWorld R w v) = gCost π φ i w ∧
        gColumnWalk π φ i (mergeWorld R w v) = gColumnWalk π φ i w := by
  let := worldMeasurableSpace π.U (Bool × ℤ)
  have hprob : IsProbabilityMeasure (worldLaw P π.U (Bool × ℤ)) := by
    let := π.U.sampleMeasurable
    have : ∀ i, IsProbabilityMeasure (π.U.law i) := π.U.probability
    unfold worldLaw
    infer_instance
  have tG := htrack (longRoad g n)
  have t0 := htrack (wall g n φ i)
  have t1 := htrack (wall g n φ (i + 1))
  have hmp := mergeWorld_measurePreserving P F hPF π.U (Λ := Bool × ℤ) R
  have hprod := hmp.quasiMeasurePreserving.ae (t0.and t1)
  have hae := Measure.ae_ae_of_ae_prod hprod
  filter_upwards [tG, t0, t1, hae] with w hG h0 h1 hy
  filter_upwards [hy] with v hv
  exact column_eq π φ i R w v hn hr hφ0 hφ1 hex0 hex1 hR hG h0 h1 hv.1 hv.2

/-- Almost surely in the master world the cost `Z_i` and the walk of the column `i` do not see the
merge along a region
containing the regions of the column. -/
theorem column_ae_master (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (i : ℤ) (R : Set Plane) (hn : latticeConstant g ≤ n)
    (hr : roundErr g n ≤ 1 / 2) (hφ0 : 0 ≤ φ) (hφ1 : φ < 1)
    (hex0 : ∀ j : Fin 2, ∃ z : ℤ, ((n : ℝ) • ((i : ℝ) • directionA g + φ • directionB g)) j = z)
    (hex1 : ∀ j : Fin 2, ∃ z : ℤ, ((n : ℝ) • (((i + 1 : ℤ) : ℝ) • directionA g + φ • directionB g))
    j = z)
    (hR : Region g n φ i R)
    (htrack : ∀ c : RoadCopy (Bool × ℤ),
      letI := worldMeasurableSpace π.U (Bool × ℤ)
      ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)), Tracks π c x)
    (hcomp : letI := worldMeasurableSpace π.U BlockLabel
      letI := worldMeasurableSpace π.U (Bool × ℤ)
      MeasurePreserving (completionWorld π L .primary) (worldLaw P π.U BlockLabel) (worldLaw P π.U
      (Bool × ℤ))) :
    letI := worldMeasurableSpace π.U BlockLabel
    ∀ᵐ x ∂(worldLaw P π.U BlockLabel), ∀ᵐ y ∂(worldLaw P π.U BlockLabel),
      crossingCost π L φ i (mergeWorld R x y) = crossingCost π L φ i x ∧
        columnWalk π L φ i (mergeWorld R x y) = columnWalk π L φ i x := by
  let := worldMeasurableSpace π.U BlockLabel
  let := worldMeasurableSpace π.U (Bool × ℤ)
  have hgrid := column_ae F hPF π φ i R hn hr hφ0 hφ1 hex0 hex1 hR htrack
  have h2 := ae_ae_comp hcomp.quasiMeasurePreserving
    (Φ := fun w v => gCost π φ i (mergeWorld R w v) = gCost π φ i w ∧
      gColumnWalk π φ i (mergeWorld R w v) = gColumnWalk π φ i w) hgrid
  filter_upwards [h2] with x hx
  filter_upwards [hx] with y hy
  rw [crossingCost_eq_gCost, crossingCost_eq_gCost, columnWalk_eq_gColumnWalk,
  columnWalk_eq_gColumnWalk,
    completionWorld_mergeWorld]
  exact hy

end AhlbergHoffman.Strict.Improvement.PrimaryBlockWalkLocalAux
