/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Frozen.Defs.AiryKernel
public import LeanPool.KPZDirectedLandscape.TASEP.Pack.Wedge
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.AiryHit.GaussianHit
import Mathlib.MeasureTheory.Integral.Prod

/-! Gaussian convolution advances the spatial argument of the free Airy factor. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

private theorem packedVertical_translate (r : TASEP.Positive) (y z v d s t : ℝ) :
    mqrVerticalIntegrand r y (z - s) v d t =
      Complex.exp (-((d : ℂ) + (t : ℂ) * Complex.I) * (s : ℂ)) *
        mqrVerticalIntegrand r y z v d t := by
  unfold mqrVerticalIntegrand mqrContour
  push_cast
  rw [show (r.val : ℂ) * ((d : ℂ) + (t : ℂ) * Complex.I) ^ 3 / 3 +
      (y : ℂ) * ((d : ℂ) + (t : ℂ) * Complex.I) ^ 2 +
      ((z : ℂ) - s - v) * ((d : ℂ) + (t : ℂ) * Complex.I) =
      -((d : ℂ) + (t : ℂ) * Complex.I) * (s : ℂ) +
      ((r.val : ℂ) * ((d : ℂ) + (t : ℂ) * Complex.I) ^ 3 / 3 +
      (y : ℂ) * ((d : ℂ) + (t : ℂ) * Complex.I) ^ 2 +
      ((z : ℂ) - v) * ((d : ℂ) + (t : ℂ) * Complex.I)) by ring, Complex.exp_add]
  ring

theorem packedGaussian_airyKernel (r : TASEP.Positive) (a : ℝ) (ha : 0 ≤ a)
    (y z v : ℝ) :
    (∫ s, airyKernel r y (z - s) v ∂gaussianReal 0 (Real.toNNReal (2 * a))) =
      airyKernel r (y + a) z v := by
  rcases ha.eq_or_lt with hzero | _
  · subst a
    simp [gaussianReal_zero_var]
  let μ := gaussianReal 0 (Real.toNNReal (2 * a))
  obtain ⟨d, hd, hdecay⟩ := exists_mqrAiryPositiveLine r y
  have hdecay' : 0 < r.val * d + (y + a) := by linarith
  let F (p : ℝ × ℝ) := mqrVerticalIntegrand r y (z - p.1) v d p.2
  have hF : Integrable F (μ.prod volume) := by
    refine (Integrable.mul_prod
      (integrable_exp_mul_gaussianReal (μ := 0) (v := Real.toNNReal (2 * a)) (-d))
      (integrable_mqrVerticalIntegrand r y z v d hdecay).norm).mono' ?_ ?_
    · have hcont : Continuous F := by unfold F mqrVerticalIntegrand mqrContour; fun_prop
      exact hcont.aestronglyMeasurable
    · refine Eventually.of_forall fun ⟨s, t⟩ => ?_
      dsimp only [F]
      rw [packedVertical_translate, norm_mul, Complex.norm_exp]
      simp [Complex.mul_re]
  have hmgf (t : ℝ) :
      (∫ s, F (s, t) ∂μ) = mqrVerticalIntegrand r (y + a) z v d t := by
    let w : ℂ := (d : ℂ) + (t : ℂ) * Complex.I
    simp only [F, packedVertical_translate, integral_mul_const]
    change complexMGF id μ (-w) * mqrVerticalIntegrand r y z v d t = _
    rw [complexMGF_id_gaussianReal]
    have hvar : ((Real.toNNReal (2 * a) : ℝ≥0) : ℝ) = 2 * a :=
      Real.coe_toNNReal _ (by positivity)
    have hexp : -w * ((0 : ℝ) : ℂ) + (((Real.toNNReal (2 * a) : ℝ≥0) : ℝ) : ℂ) * (-w) ^ 2 / 2 =
        (a : ℂ) * w ^ 2 := by
      rw [hvar]
      push_cast
      ring
    rw [hexp]
    unfold mqrVerticalIntegrand mqrContour
    change Complex.exp ((a : ℂ) * w ^ 2) *
      (Complex.exp ((r.val : ℂ) * w ^ 3 / 3 + (y : ℂ) * w ^ 2 + _ ) / _ *
      Complex.I) = _
    rw [← mul_assoc, ← mul_div_assoc, ← Complex.exp_add]
    push_cast
    congr 3
    dsimp [w]
    ring
  simp only [airyKernel, integral_mqrAiryIntegrand_eq_vertical r y _ v d hd hdecay,
    integral_mqrAiryIntegrand_eq_vertical r (y + a) z v d hd hdecay']
  change (∫ s, (∫ t, F (s, t)).re ∂μ) = _
  change (∫ s, Complex.reCLM (∫ t, F (s, t)) ∂μ) = _
  rw [Complex.reCLM.integral_comp_comm hF.integral_prod_left]
  change (∫ s, ∫ t, F (s, t) ∂volume ∂μ).re = _
  rw [← integral_prod F hF, integral_prod_symm F hF]
  simp only [hmgf]

end KPZDirectedLandscape.KPZFixedPoint
