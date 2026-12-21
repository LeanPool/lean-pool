/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.WalkClt.Independent
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.CentralLimitTheorem

/-! The scalar central limit theorem for the countable geometric walk. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

/-- The centered prefix sum divided by the square root of the number of steps. -/
noncomputable def geometricNormalizedPrefix (n : ℕ) (w : ℕ → ℕ) : ℝ :=
  (Real.sqrt (n : ℝ))⁻¹ * geometricPrefix n w

theorem geometricNormalizedPrefix_measurable (n : ℕ) : Measurable (geometricNormalizedPrefix n) :=
  (geometricPrefix_measurable n).const_mul _

theorem geometricPrefix_clt :
    TendstoInDistribution geometricNormalizedPrefix atTop id (fun _ => geometricSequence)
      (gaussianReal 0 2) := by
  have hp := measurePreserving_geometric_eval 0
  have hmean : (∫ w, geometricCoordinate 0 w ∂geometricSequence) = 0 := by
    change (∫ w, centeredStep (w 0) ∂geometricSequence) = 0
    rw [← integral_map hp.measurable.aemeasurable measurable_centeredStep.aestronglyMeasurable,
      hp.map_eq]
    exact geometricStep_moments.2.2.2.1
  have hv : Var[geometricCoordinate 0; geometricSequence] = 2 := by
    change Var[centeredStep ∘ (fun w : ℕ → ℕ => w 0); geometricSequence] = 2
    rw [← variance_map measurable_centeredStep.aemeasurable hp.measurable.aemeasurable, hp.map_eq,
      geometricStep_variance]
  have hY : HasLaw id (gaussianReal 0 Var[geometricCoordinate 0; geometricSequence].toNNReal)
      (gaussianReal 0 2) := by
    rw [hv]
    refine ⟨measurable_id.aemeasurable, ?_⟩
    rw [Measure.map_id]
    norm_num
  have hident (i : ℕ) :
      IdentDistrib (geometricCoordinate i) (geometricCoordinate 0)
        geometricSequence geometricSequence := by
    have hmap (k : ℕ) :
        geometricSequence.map (geometricCoordinate k) = geometricStep.map centeredStep := by
      change geometricSequence.map (centeredStep ∘ fun w : ℕ → ℕ => w k) = _
      rw [← Measure.map_map measurable_centeredStep (measurePreserving_geometric_eval k).measurable,
        (measurePreserving_geometric_eval k).map_eq]
    exact ⟨(geometricCoordinate_measurable i).aemeasurable,
      (geometricCoordinate_measurable 0).aemeasurable, (hmap i).trans (hmap 0).symm⟩
  have h := tendstoInDistribution_inv_sqrt_mul_sum_sub hY
    (geometricStep_memLp_two.comp_measurePreserving hp) geometricCoordinate_indep hident
  change TendstoInDistribution (fun (n : ℕ) (w : ℕ → ℕ) => (Real.sqrt (n : ℝ))⁻¹ *
    ∑ i ∈ Finset.range n, geometricCoordinate i w) atTop id (fun _ => geometricSequence)
      (gaussianReal 0 2)
  simpa only [hmean, mul_zero, sub_zero] using h

end KPZDirectedLandscape.KPZFixedPoint
