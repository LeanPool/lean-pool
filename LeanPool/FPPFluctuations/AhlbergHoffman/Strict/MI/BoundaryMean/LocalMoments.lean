/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.MI.BoundaryMean.Variance

/-!
# Uniform second moments of bypass costs and their column sums

All statements allow atoms.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.BoundaryMean

variable {P : Measure Config} [IsProbabilityMeasure P]
variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]

/-- A finite common upper bound for the second moments of all bypass costs. -/
def localSecondMoment (P : Measure Config) : ℝ≥0∞ :=
  9 ^ 6 * ∫⁻ ω, (Shape.minEdge ω : ℝ≥0∞) ^ 2 ∂P

omit [IsProbabilityMeasure P] in
theorem localSecondMoment_lt_top
    (hMoment : ∫⁻ ω, (Shape.minEdge ω : ℝ≥0∞) ^ 2 ∂P < ∞) :
    localSecondMoment P < ∞ := ENNReal.mul_lt_top (by norm_num) hMoment

omit [IsProbabilityMeasure P] in
theorem memLp_of_lintegral_sq {X : Config → ℝ≥0} (hX : Measurable X)
    (h : ∫⁻ ω, (X ω : ℝ≥0∞) ^ 2 ∂P < ∞) : MemLp (fun ω => (X ω : ℝ)) 2 P := by
  apply (memLp_two_iff_integrable_sq hX.coe_nnreal_real.aestronglyMeasurable).2
  refine ⟨(hX.coe_nnreal_real.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)]
  simpa only [ENNReal.ofReal_pow (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal] using h

omit [IsProbabilityMeasure P] in
theorem integral_sq_le_of_lintegral_sq {X : Config → ℝ≥0} (hX : Measurable X)
    {K : ℝ≥0∞} (hK : K < ∞) (h : ∫⁻ ω, (X ω : ℝ≥0∞) ^ 2 ∂P ≤ K) :
    ∫ ω, (X ω : ℝ) ^ 2 ∂P ≤ K.toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
    (hX.coe_nnreal_real.pow_const 2).aestronglyMeasurable]
  simp_rw [ENNReal.ofReal_pow (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
  exact ENNReal.toReal_mono hK.ne h

theorem memLp_hCost (hP : IsIIDWeights P F)
    (hMoment : ∫⁻ ω, (Shape.minEdge ω : ℝ≥0∞) ^ 2 ∂P < ∞) (y : ℤ × ℤ) :
    MemLp (fun ω => (Shape.hCost ω y : ℝ)) 2 P :=
  memLp_of_lintegral_sq (Shape.measurable_hCost y)
    ((Shape.lintegral_sq_hCost hP y).trans_lt (localSecondMoment_lt_top hMoment))

theorem memLp_vCost (hP : IsIIDWeights P F)
    (hMoment : ∫⁻ ω, (Shape.minEdge ω : ℝ≥0∞) ^ 2 ∂P < ∞) (y : ℤ × ℤ) :
    MemLp (fun ω => (Shape.vCost ω y : ℝ)) 2 P :=
  memLp_of_lintegral_sq (Shape.measurable_vCost y)
    ((Shape.lintegral_sq_vCost hP y).trans_lt (localSecondMoment_lt_top hMoment))

theorem integral_sq_hCost_le (hP : IsIIDWeights P F)
    (hMoment : ∫⁻ ω, (Shape.minEdge ω : ℝ≥0∞) ^ 2 ∂P < ∞) (y : ℤ × ℤ) :
    ∫ ω, (Shape.hCost ω y : ℝ) ^ 2 ∂P ≤ (localSecondMoment P).toReal :=
  integral_sq_le_of_lintegral_sq (Shape.measurable_hCost y)
    (localSecondMoment_lt_top hMoment) (Shape.lintegral_sq_hCost hP y)

theorem integral_sq_vCost_le (hP : IsIIDWeights P F)
    (hMoment : ∫⁻ ω, (Shape.minEdge ω : ℝ≥0∞) ^ 2 ∂P < ∞) (y : ℤ × ℤ) :
    ∫ ω, (Shape.vCost ω y : ℝ) ^ 2 ∂P ≤ (localSecondMoment P).toReal :=
  integral_sq_le_of_lintegral_sq (Shape.measurable_vCost y)
    (localSecondMoment_lt_top hMoment) (Shape.lintegral_sq_vCost hP y)

/-- Linear variance bound for a consecutive block of a vertical column. -/
theorem variance_column_le (hP : IsIIDWeights P F)
    (hMoment : ∫⁻ ω, (Shape.minEdge ω : ℝ≥0∞) ^ 2 ∂P < ∞) (i a : ℤ) (N : ℕ) :
    variance (fun ω => ∑ k ∈ Finset.range N,
      (Shape.vCost ω (i, a + (k : ℤ)) : ℝ)) P ≤
      7 * N * (localSecondMoment P).toReal := by
  apply variance_sum_le (fun k => memLp_vCost hP hMoment _)
    ENNReal.toReal_nonneg (fun k => integral_sq_vCost_le hP hMoment _) ?_ N
  intro j k hjk
  apply indepFun_vCost hP
  omega

end AhlbergHoffman.Strict.BoundaryMean
