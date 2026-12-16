/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Interfaces.MI
public import LeanPool.FPPLimitShape.AhlbergHoffman.Infra.Shape.Norm
import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Providers.StageA.MomentMonotone
import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Providers.StageA.AssumptionA1OfNoAtomsMoment
import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.TimeConstant

/-!
# Integrability and mean passage times with atoms

These results require no atomlessness. Only finite first moments are used by the mean estimates.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.MI

variable {P : Measure Config} {F : Measure ℝ≥0}

/-- A finite moment of order greater than one gives the finite one-edge mean. -/
theorem integrable_weight_of_moment [IsProbabilityMeasure F] {p : ℝ} (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞) :
    Integrable (fun t : ℝ≥0 => (t : ℝ)) F := by
  refine ⟨measurable_id.coe_nnreal_real.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofNNReal]
  simpa only [ENNReal.rpow_one] using
    Providers.StageA.lintegral_rpow_lt_top_of_le F (p := 1) (by norm_num) hp.le hMoment

/-- Transfer integrability of passage times back from the fixed lattice isomorphism. -/
theorem integrable_passageTime [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (hF : Integrable (fun t : ℝ≥0 => (t : ℝ)) F) (u v : ℤ × ℤ) :
    Integrable (fun ω => (passageTime ω u v : ℝ)) P := by
  have h := CurvatureVariance.Infra.FPP.IsIIDWeights.integrable_passageTime
    ((Bridge.isIIDWeights_map_iff P F).mp hPF) hF (Bridge.toVertex u) (Bridge.toVertex v)
  rw [integrable_map_equiv] at h
  refine h.congr (ae_of_all _ fun ω => ?_)
  exact congrArg NNReal.toReal (Bridge.passageTime_eq ω u v).symm

/-- The `ℓ¹` distance from `0` to `z` is exactly `latticeL1 z`, the length of the coordinate path.
-/
theorem l1Dist_toVertex (z : ℤ × ℤ) :
    (CurvatureVariance.Infra.FPP.l1Dist 0 (Bridge.toVertex z) : ℝ) = latticeL1 z := by
  simp [CurvatureVariance.Infra.FPP.l1Dist, Bridge.toVertex,
    latticeL1, planeL1, toPlane, Nat.cast_natAbs]

/-- The coordinate-path upper bound with the exact one-edge mean. -/
theorem meanPassageTime_le [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (hF : Integrable (fun t : ℝ≥0 => (t : ℝ)) F) (z : ℤ × ℤ) :
    meanPassageTime P z ≤ meanWeight F * latticeL1 z := by
  have h := CurvatureVariance.Infra.FPP.IsIIDWeights.integral_passageTime_le
    ((Bridge.isIIDWeights_map_iff P F).mp hPF) hF 0 (Bridge.toVertex z)
  change CurvatureVariance.Infra.FPP.meanTime (P.map Bridge.configEquiv)
    (Bridge.toVertex z) ≤
      (CurvatureVariance.Infra.FPP.l1Dist 0 (Bridge.toVertex z) : ℝ) * meanWeight F at h
  rw [AhlbergHoffman.Shape.meanTime_map_toVertex, l1Dist_toVertex] at h
  simpa only [meanPassageTime, meanWeight, mul_comm] using h

/-- Translation invariance identifies the mean passage time between any pair. -/
theorem integral_passageTime_eq_mean [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (u v : ℤ × ℤ) :
    (∫ ω, (passageTime ω u v : ℝ) ∂P) = meanPassageTime P (v - u) := by
  have h := (Bridge.measurePreserving_edgeShift u hPF).integral_comp
    (compEquiv ℝ≥0 (Bridge.edgeShift u)).measurableEmbedding
    (fun ω => (passageTime ω 0 (v - u) : ℝ))
  simpa only [Function.comp_apply, Bridge.compEquiv_edgeShift_apply,
    Bridge.passageTime_comp_edgeShift, zero_add, sub_add_cancel, meanPassageTime] using h

/-- Subadditivity of `g`, with no assumption on atoms. -/
theorem meanPassageTime_add_le [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (hF : Integrable (fun t : ℝ≥0 => (t : ℝ)) F) (x y : ℤ × ℤ) :
    meanPassageTime P (x + y) ≤ meanPassageTime P x + meanPassageTime P y := by
  have hI := integrable_passageTime hPF hF
  calc
    meanPassageTime P (x + y) ≤
        ∫ ω, ((passageTime ω 0 x : ℝ) + passageTime ω x (x + y)) ∂P :=
      integral_mono (hI 0 (x + y)) ((hI 0 x).add (hI x (x + y))) fun ω =>
        NNReal.coe_le_coe.mpr (AhlbergHoffman.Shape.passageTime_triangle ω 0 x (x + y))
    _ = meanPassageTime P x + meanPassageTime P y := by
      rw [integral_add (hI 0 x) (hI x (x + y)),
        integral_passageTime_eq_mean hPF x (x + y),
        add_sub_cancel_left]
      rfl

end AhlbergHoffman.Strict.MI
