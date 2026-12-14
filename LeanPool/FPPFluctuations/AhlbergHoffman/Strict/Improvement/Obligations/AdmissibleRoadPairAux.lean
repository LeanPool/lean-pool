/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.AdmissibleRoadPairAuxProjection

/-! Auxiliary results for construction of an admissible road pair. -/

@[expose] public section

open MeasureTheory

namespace AhlbergHoffman.Strict.Improvement
namespace RoadFieldPair

/-- Recover the first field from the disjoint sum of two private fields. -/
noncomputable def projectLeft (U V : PrivateField) : Projection (field U V) U where
  index := Sum.inl
  injective := Sum.inl_injective
  decode := left U V
  measurable_decode := by
    let := U.sampleMeasurable
    let := V.sampleMeasurable
    intro i
    exact measurable_id.sumElim measurable_const
  map_decode := by
    let := U.sampleMeasurable
    let := V.sampleMeasurable
    intro i
    change ((U.law i).map (@Sum.inl U.Sample V.Sample)).map
      (Sum.elim id (fun _ : V.Sample => fallback U i)) = U.law i
    rw [Measure.map_map (measurable_id.sumElim measurable_const) measurable_inl]
    exact Measure.map_id
  location _ := rfl
  shift_index _ _ := rfl
  shift_decode _ _ := rfl

/-- Recover the second field from the disjoint sum of two private fields. -/
noncomputable def projectRight (U V : PrivateField) : Projection (field U V) V where
  index := Sum.inr
  injective := Sum.inr_injective
  decode := right U V
  measurable_decode := by
    let := U.sampleMeasurable
    let := V.sampleMeasurable
    intro i
    exact measurable_const.sumElim measurable_id
  map_decode := by
    let := U.sampleMeasurable
    let := V.sampleMeasurable
    intro i
    change ((V.law i).map (@Sum.inr U.Sample V.Sample)).map
      (Sum.elim (fun _ : U.Sample => fallback V i) id) = V.law i
    rw [Measure.map_map (measurable_const.sumElim measurable_id) measurable_inr]
    exact Measure.map_id
  location _ := rfl
  shift_index _ _ := rfl
  shift_decode _ _ := rfl

end RoadFieldPair
end AhlbergHoffman.Strict.Improvement
