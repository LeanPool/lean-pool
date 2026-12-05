/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.MeasureTheory.Constructions.KolmogorovExtension
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
public import Mathlib.Probability.BrownianMotion.Basic

/-!
# Scalar Brownian cylinder law

The coordinate process realizes the pinned finite-time Gaussian family.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace C187

/-- The scalar coordinate path space before imposing any path regularity. -/
abbrev BrownianCylinder := ℝ≥0 → ℝ

/-- The projective-limit measure of the centered covariance-minimum family. -/
noncomputable def brownianCylinderMeasure : Measure BrownianCylinder :=
  projectiveLimit BrownianReal.projectiveFamily
    BrownianReal.isProjectiveMeasureFamily_projectiveFamily

instance : IsProbabilityMeasure brownianCylinderMeasure :=
  isProbabilityMeasure_projectiveLimit BrownianReal.isProjectiveMeasureFamily_projectiveFamily

/-- Cylinder coordinate evaluation at time `t`. -/
def brownianCoordinate (t : ℝ≥0) (ω : BrownianCylinder) : ℝ := ω t

theorem measurable_brownianCoordinate (t : ℝ≥0) : Measurable (brownianCoordinate t) :=
  measurable_pi_apply t

/-- Every finite restriction has the exact prescribed Gaussian law. -/
theorem brownianCoordinate_isPreBrownianReal :
    IsPreBrownianReal brownianCoordinate brownianCylinderMeasure where
  hasLaw I := by
    change HasLaw I.restrict (BrownianReal.projectiveFamily I) brownianCylinderMeasure
    exact ⟨I.measurable_restrict.aemeasurable,
      isProjectiveLimit_projectiveLimit
        BrownianReal.isProjectiveMeasureFamily_projectiveFamily I⟩

/-- A sectionwise measurable continuous modification retains the same exact finite laws
and is jointly measurable in time and sample. -/
theorem brownianModification_of_continuous
    {B : ℝ≥0 → BrownianCylinder → ℝ}
    (hmod : ∀ t, brownianCoordinate t =ᵐ[brownianCylinderMeasure] B t)
    (hmeas : ∀ t, Measurable (B t)) (hcont : ∀ ω, Continuous (B · ω)) :
    IsBrownianReal B brownianCylinderMeasure ∧ Measurable (Function.uncurry B) :=
  ⟨⟨brownianCoordinate_isPreBrownianReal.congr hmod, Filter.Eventually.of_forall hcont⟩,
    measurable_uncurry_of_continuous_of_measurable hcont hmeas⟩

end C187
