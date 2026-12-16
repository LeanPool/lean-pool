/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Pair
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.AdmissibleRoadPairAux

/-!
# Two admissible roads on one private field

Source: Part V, Definition 3.2 (an admissible pair: two roads on one private product field `U`,
"separate arrays inside it are allowed", Part V, Section 3.2). Generic. The `A`-road improved from
`π` and the
`B`-road improved from `π.swap` are built on two private fields `U₁`, `U₂` (the encodings of
`blockEncoding` for `π` and for `π.swap`); a pair needs one field. For any two admissible roads `R₁,
R₂` at the same
scale `N` on private fields `U₁, U₂` there are a private field `U` and admissible roads `R₁', R₂'`
on `U` for the same data (frame, direction, radius) with the same actual mean period excess
`periodMean h`. Proof: `U` is the disjoint union (`Index = U₁.Index ⊕ U₂.Index`, `Sample = U₁.Sample
⊕ U₂.Sample`, laws `map inl`, `map inr`, locations and shifts coordinatewise); `Measure.infinitePi`
over
a sum index is the product of the two `infinitePi`; `R_i'` is `R_i` read through the projection to
the `i`-th factor (all seven fields transport: the tube and the shift commute with the projection;
measurability of the rule: composition with a measurable projection); the law of `(ω, projection)`
is `P ⊗ ∏ U_i.law`, so the means agree.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement

variable {P : Measure Config} [IsProbabilityMeasure P]

/-- Two admissible roads on different private fields can be placed on one private field without
changing their mean period excesses (Part V, Definition 3.2 and Section 3.2).
-/
theorem admissibleRoad_pair (N : ℕ+) (h : Plane →L[ℝ] ℝ)
    {frame₁ frame₂ : Plane ≃L[ℝ] (Fin 2 → ℝ)} {d₁ d₂ : Plane} {r₁ r₂ : ℝ} {U₁ U₂ : PrivateField}
    (R₁ : AdmissibleRoad P N frame₁ d₁ r₁ U₁) (R₂ : AdmissibleRoad P N frame₂ d₂ r₂ U₂) :
    ∃ (U : PrivateField) (R₁' : AdmissibleRoad P N frame₁ d₁ r₁ U) (R₂' : AdmissibleRoad P N frame₂
      d₂ r₂ U),
      periodMean h R₁' = periodMean h R₁ ∧ periodMean h R₂' = periodMean h R₂ := by
  refine ⟨RoadFieldPair.field U₁ U₂, (RoadFieldPair.projectLeft U₁ U₂).road R₁,
    (RoadFieldPair.projectRight U₁ U₂).road R₂, ?_, ?_⟩
  · exact (RoadFieldPair.projectLeft U₁ U₂).periodMean_road R₁ h
  · exact (RoadFieldPair.projectRight U₁ U₂).periodMean_road R₂ h

end AhlbergHoffman.Strict.Improvement
