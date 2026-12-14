/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Statements.Roads.PrivateField
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Statements.Roads.RoadRecord
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Statements.Roads.RoadPeriodCost
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Statements.Roads.WalkPoint
public import LeanPool.FPPLimitShape.AhlbergHoffman.Bridge.Shift
public import Mathlib.Probability.ProductMeasure

/-!
# `AdmissibleRoad`

Author-approved statement surface (S2); theorem goals remain unproved.
Source: proof.md:270-276; R415 roads-and-gauges.tex:130-177.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict

/-- Local covariant randomized road at positive microscopic scale `n`.
Local records are measurable in exactly the edge and private inputs in the radius-ten tube.
Tracking and covariance hold on one event for all occurrence coordinates and integer shifts. -/
structure AdmissibleRoad (P : Measure Config) [IsProbabilityMeasure P] (n : ℕ+)
    (frame : Plane ≃L[ℝ] (Fin 2 → ℝ)) (d : Plane) (r : ℝ) (U : PrivateField) where
  period_lattice : ∃ z : ℤ × ℤ, toPlane z = (n : ℝ) • d
  /-- Parametrized road selected from the edge environment and the auxiliary samples. -/
  rule : Config × (U.Index → U.Sample) → ParametrizedWalk
  measurable_rule :
    letI := U.sampleMeasurable
    Measurable (fun q => (rule q).1)
  tracking :
    letI := U.sampleMeasurable
    ∀ᵐ q ∂(P.prod (Measure.infinitePi U.law)), ∀ u : ℝ,
      ‖frame ((1 / (n : ℝ)) • walkPoint (rule q) u - (rule q).1.2 u • d)‖ ≤ r
  locality : ∀ a b : ℝ, ∀ hab : a ≤ b,
    letI := U.sampleMeasurable
    let tube : Set Plane := {x | ∃ t ∈ Icc a b, ‖frame (x - t • d)‖ ≤ 10}
    let E : Set Edge := {e | ∃ x y : ℤ × ℤ, e.1 = s(x, y) ∧
      ∃ t : unitInterval,
        (1 / (n : ℝ)) • ((1 - (t : ℝ)) • toPlane x + (t : ℝ) • toPlane y) ∈ tube}
    let J : Set U.Index := {i | (1 / (n : ℝ)) • U.location i ∈ tube}
    Measurable[MeasurableSpace.comap
      (fun q : Config × (U.Index → U.Sample) =>
        ((fun e : E => q.1 e.1), fun i : J => q.2 i.1)) inferInstance, borel _]
      (fun q => roadRecord (rule q) a b hab)
  covariance :
    letI := U.sampleMeasurable
    ∀ᵐ q ∂(P.prod (Measure.infinitePi U.law)),
      ∀ (i : ℤ) (z : ℤ × ℤ), toPlane z = (n : ℝ) • ((i : ℝ) • d) →
        let shifted := rule (q.1 ∘ Bridge.edgeShift z, q.2 ∘ U.shift z)
        ∃ k : ℤ,
          (∀ j : ℤ, (rule q).1.1 (j + k) = shifted.1.1 j + z) ∧
          ∀ t : ℝ, (rule q).1.2 (t + k) = shifted.1.2 t + i
  finite_period_mean : ∀ i : ℤ,
    letI := U.sampleMeasurable
    Integrable (fun q => roadPeriodCost q.1 (rule q) i) (P.prod (Measure.infinitePi U.law))
-- FROZEN_ANCHOR_SUFFIX_BEGIN
end AhlbergHoffman.Strict
-- FROZEN_ANCHOR_SUFFIX_END
