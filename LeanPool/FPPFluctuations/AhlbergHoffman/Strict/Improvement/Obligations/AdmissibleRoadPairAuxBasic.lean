/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Pair
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WorldLawMapRestrictAux

/-! Independent fields for paired admissible roads. -/

@[expose] public section

open MeasureTheory

namespace AhlbergHoffman.Strict.Improvement
namespace RoadFieldPair

/-- Choose a sample from the nonempty space supporting coordinate `i`. -/
noncomputable def fallback (U : PrivateField) (i : U.Index) : U.Sample := by
  let := U.sampleMeasurable
  let := U.probability i
  exact Classical.choice (nonempty_of_isProbabilityMeasure (U.law i))

/-- The private field formed by the disjoint sum of two private fields. -/
noncomputable def field (U V : PrivateField) : PrivateField where
  Index := U.Index ⊕ V.Index
  Sample := U.Sample ⊕ V.Sample
  countable_index := by
    let := U.countable_index
    let := V.countable_index
    infer_instance
  sampleMeasurable := by
    let := U.sampleMeasurable
    let := V.sampleMeasurable
    exact inferInstance
  law := by
    let := U.sampleMeasurable
    let := V.sampleMeasurable
    exact Sum.elim (fun i => (U.law i).map Sum.inl) (fun i => (V.law i).map Sum.inr)
  probability := by
    let := U.sampleMeasurable
    let := V.sampleMeasurable
    rintro (i | i)
    · let := U.probability i
      change IsProbabilityMeasure ((U.law i).map (@Sum.inl U.Sample V.Sample))
      infer_instance
    · let := V.probability i
      change IsProbabilityMeasure ((V.law i).map (@Sum.inr U.Sample V.Sample))
      infer_instance
  location := Sum.elim U.location V.location
  shift z := Equiv.sumCongr (U.shift z) (V.shift z)
  shift_zero := by
    rw [U.shift_zero, V.shift_zero]
    ext i
    cases i <;> rfl
  shift_add := by
    intro z w i
    cases i with
    | inl i => exact congrArg Sum.inl (U.shift_add z w i)
    | inr i => exact congrArg Sum.inr (V.shift_add z w i)
  location_shift := by
    intro z i
    cases i with
    | inl i => exact U.location_shift z i
    | inr i => exact V.location_shift z i
  law_shift := by
    let := U.sampleMeasurable
    let := V.sampleMeasurable
    intro z i
    cases i with
    | inl i => exact congrArg (fun m => m.map (@Sum.inl U.Sample V.Sample)) (U.law_shift z i)
    | inr i => exact congrArg (fun m => m.map (@Sum.inr U.Sample V.Sample)) (V.law_shift z i)

/-- Decode a sample of the first field, using its fallback for the other summand. -/
noncomputable def left (U V : PrivateField) (i : U.Index) : (field U V).Sample → U.Sample :=
  Sum.elim id (fun _ => fallback U i)

/-- Decode a sample of the second field, using its fallback for the other summand. -/
noncomputable def right (U V : PrivateField) (i : V.Index) : (field U V).Sample → V.Sample :=
  Sum.elim (fun _ => fallback V i) id

end RoadFieldPair
end AhlbergHoffman.Strict.Improvement
