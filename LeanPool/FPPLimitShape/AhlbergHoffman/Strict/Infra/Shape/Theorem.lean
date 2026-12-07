/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import LeanPool.FPPLimitShape.AhlbergHoffman.Infra.Shape.Theorem
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Infra.Shape.Norm

/-!
# The uniform shape theorem for a subcritical zero atom

The row and column estimates (`exists_rate`, `ColGood`), their ergodic density,
and the local-cost bounds already hold without atomlessness. Apply the
subcritical norm construction and the existing deterministic uniformity proof.
The conclusion holds on one full-measure event over all lattice targets.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
open AhlbergHoffman.Shape

namespace AhlbergHoffman.Strict.Shape

variable {P : Measure Config} {F : Measure ℝ≥0}

/-- The shape theorem with atoms and ties allowed: only the zero atom must be subcritical. -/
theorem exists_isShapeNorm_of_iid [IsProbabilityMeasure P] [IsProbabilityMeasure F]
    (hP : IsIIDWeights P F)
    (h0 : F {0} < ENNReal.ofReal (CurvatureVariance.bondCriticalProb 1))
    (hA : ∫⁻ ω, (minEdge ω : ℝ≥0∞) ^ 2 ∂P < ∞) :
    ∃ μ : PlaneNorm, IsShapeNorm P μ := by
  obtain ⟨μ, hμ⟩ := exists_planeNorm_ae_tendsto hP h0 hA
  obtain ⟨κ, hκ1, hθ, hcol⟩ := exists_rate hP hA
  have hκ : (0 : ℝ≥0) < κ := by exact_mod_cast hκ1
  obtain ⟨A, hA0, hAμ⟩ := Convex.exists_le_mul_norm μ.1
  have hq : 0 < P.real (ColGood κ) :=
    ENNReal.toReal_pos hcol.ne' (measure_ne_top _ _)
  have h1 : ∀ᵐ ω ∂P, ∀ z : ℤ × ℤ, Tendsto (fun n : ℕ ↦ (passageTime ω 0 (n • z) : ℝ) / n)
      atTop (𝓝 (μ.1 (toPlane z))) := ae_all_iff.2 hμ
  have h2 : ∀ᵐ ω ∂P, ∀ z : ℤ × ℤ, z ≠ 0 → Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
      ∑ k ∈ Finset.range n, (ColGood κ).indicator (fun _ ↦ (1 : ℝ)) (shift (k • z) ω)) atTop
        (𝓝 (P.real (ColGood κ))) := by
    refine ae_all_iff.2 fun z ↦ ?_
    by_cases hz : z = 0
    · exact Eventually.of_forall fun _ h ↦ absurd hz h
    · filter_upwards [ae_tendsto_density_colGood hP κ hz] with ω hω _ using hω
  have h3 := ae_eventually_le_of_lintegral_sq hP (measurable_localCost κ)
    (lintegral_sq_localCost_lt_top hP hA hθ)
  refine ⟨μ, ?_⟩
  filter_upwards [h1, h2, h3] with ω hω1 hω2 hω3
  refine tendsto_of_good μ.1 hA0 hAμ hκ ω hω1 (fun z hz δ hδ hδ1 ↦ ?_) hω3
  filter_upwards [eventually_exists_near (fun k ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    hq (hω2 z hz) hδ hδ1] with t ⟨k, hk, hk1, hk2⟩
  refine ⟨k, ?_, hk1, hk2⟩
  by_contra hk'
  rw [Set.indicator_of_notMem hk'] at hk
  exact lt_irrefl _ hk

end AhlbergHoffman.Strict.Shape
