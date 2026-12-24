/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.AiryHit.GaussianHit
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Weighted first-hit factors and one-sided products

On negative anchors the contour bound itself gives decay. On positive
anchors the barrier inequality permits a stronger exponential weight.
The resulting majorants are products of a Lebesgue-integrable height
factor and a Gaussian exponential moment.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

/-- The exponentially weighted hit contribution is absolutely integrable on the
anchor and increment product, on either half-grid. -/
theorem integrable_mqrWeightedHitSite (h : FiniteWedge) (left : Bool)
    (r : TASEP.Positive) (x v e : ℝ) (he : 0 ≤ e) (i : h.sites) :
    Integrable (fun p : ℝ × (h.sites → ℝ) =>
        Real.exp (e * p.1) * hittingAiryIntegrand h left r x p.1 v i p.2)
      (volume.prod (gridGaussian h.sites)) := by
  obtain ⟨d, hd, hdecay⟩ := exists_mqrAiryPositiveLine r (x - sideDistance left i)
  obtain ⟨C, hC, hbound⟩ := norm_airyKernel_le_of_pos r _ d hd hdecay
  let L := e + d + 1
  let B₀ := C * Real.exp (-(d * v))
  let B₁ := C * Real.exp (L * h.height i - d * v)
  let f₀ := (Iic (0 : ℝ)).indicator (fun z => Real.exp ((e + d) * z))
  let f₁ := (Ioi (0 : ℝ)).indicator (fun z => Real.exp ((-1 : ℝ) * z))
  let g (b : ℝ) (w : h.sites → ℝ) := Real.exp (b * gridBrownian h.sites w i)
  have hL : 0 ≤ L := by dsimp [L]; linarith
  have hf₀ : Integrable f₀ := by
    dsimp only [f₀]
    rw [integrable_indicator_iff measurableSet_Iic]
    exact integrableOn_exp_mul_Iic (add_pos_of_nonneg_of_pos he hd) 0
  have hf₁ : Integrable f₁ := by
    dsimp only [f₁]
    rw [integrable_indicator_iff measurableSet_Ioi]
    exact integrableOn_exp_mul_Ioi (by norm_num) 0
  have hi₀ := (hf₀.mul_prod (integrable_mqrGridMoment h.sites i d)).const_mul B₀
  have hi₁ := (hf₁.mul_prod (integrable_mqrGridMoment h.sites i (d - L))).const_mul B₁
  refine (hi₀.add hi₁).mono'
    ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_fst)).mul
      (measurable_mqrHittingAiryIntegrand h left r x v i)).aestronglyMeasurable
    (Eventually.of_forall fun ⟨z, w⟩ => ?_)
  let W := gridBrownian h.sites w i
  change ‖Real.exp (e * z) * hittingAiryIntegrand h left r x z v i w‖ ≤
    B₀ * (f₀ z * g d w) + B₁ * (f₁ z * g (d - L) w)
  rw [mqrHittingAiryIntegrand_if]
  by_cases hh : mqrHitAt h left i z w
  · rw [ite_eq_left hh, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    apply (mul_le_mul_of_nonneg_left (hbound (z + W) v) (Real.exp_pos _).le).trans
    have hexp : Real.exp (e * z) * (C * Real.exp (d * (z + W - v))) =
        C * Real.exp (e * z + d * (z + W - v)) := by
      rw [Real.exp_add]
      ring
    rw [hexp]
    rcases le_or_gt z 0 with hz | hz
    · have hnot : z ∉ Ioi (0 : ℝ) := fun h => (not_lt_of_ge hz) h
      dsimp only [f₀, f₁]
      rw [indicator_of_mem (show z ∈ Iic (0 : ℝ) from hz), indicator_of_notMem hnot,
        zero_mul, mul_zero, add_zero]
      dsimp only [B₀, g]
      rw [show e * z + d * (z + W - v) = -(d * v) + ((e + d) * z + d * W) by ring]
      rw [Real.exp_add, Real.exp_add, mul_assoc]
    · have hnot : z ∉ Iic (0 : ℝ) := fun h => (not_le_of_gt hz) h
      dsimp only [f₀, f₁]
      rw [indicator_of_notMem hnot, indicator_of_mem (show z ∈ Ioi (0 : ℝ) from hz),
        zero_mul, mul_zero, zero_add]
      have hbarrier : z + W ≤ h.height i := hh.2.1
      have hlin := mul_le_mul_of_nonneg_left hbarrier hL
      have htail : e * z + d * (z + W - v) ≤
          L * h.height i - d * v + (-1 * z + (d - L) * W) := by
        dsimp only [L] at hlin ⊢
        linarith only [hlin]
      refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr htail) hC).trans_eq ?_
      dsimp only [B₁, g]
      rw [Real.exp_add, Real.exp_add, mul_assoc]
  · rw [ite_eq_right hh, mul_zero, norm_zero]
    have h₀ : 0 ≤ f₀ z := indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _
    have h₁ : 0 ≤ f₁ z := indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _
    dsimp only [B₀, B₁, g]
    positivity

/-- Fubini for the weighted site contribution with the root Gaussian law. -/
theorem integral_mqrWeightedHitSite (h : FiniteWedge) (left : Bool)
    (r : TASEP.Positive) (x v e : ℝ) (he : 0 ≤ e) (i : h.sites) :
    (∫ p : ℝ × (h.sites → ℝ), Real.exp (e * p.1) *
        hittingAiryIntegrand h left r x p.1 v i p.2 ∂volume.prod (gridGaussian h.sites)) =
      ∫ z, Real.exp (e * z) *
        ∫ w, hittingAiryIntegrand h left r x z v i w ∂gridGaussian h.sites := by
  rw [integral_prod _ (integrable_mqrWeightedHitSite h left r x v e he i)]
  simp only [integral_const_mul]

/-- Every nonnegative exponential weight gives an integrable first-hit kernel. -/
theorem integrable_mqrWeightedHitKernel (h : FiniteWedge) (left : Bool)
    (r : TASEP.Positive) (x v e : ℝ) (he : 0 ≤ e) :
    Integrable (fun z => Real.exp (e * z) * hittingAiryKernel h left r x z v) := by
  simp only [hittingAiryKernel, Finset.mul_sum]
  apply integrable_finsetSum
  intro i _
  simpa only [integral_const_mul] using
    (integrable_mqrWeightedHitSite h left r x v e he i).integral_prod_left

/-- The same first-hit and free product estimate applies on each reflected half. -/
theorem integrable_reflectedAiryProduct (h : FiniteWedge) (left : Bool)
    (r : TASEP.Positive) (x y u v : ℝ) :
    Integrable (fun z => hittingAiryKernel h left r x z u * airyKernel r y z v) := by
  obtain ⟨d, hd, hdecay⟩ := exists_mqrAiryPositiveLine r y
  obtain ⟨C, hC, hbound⟩ := norm_airyKernel_le_of_pos r y d hd hdecay
  refine ((integrable_mqrWeightedHitKernel h left r x u d hd.le).norm.const_mul
    (C * Real.exp (-(d * v)))).mono'
    ((measurable_mqrHittingAiryKernel h left r x u).mul
      (measurable_mqrAiryKernel r y v)).aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  simp only [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine (mul_le_mul_of_nonneg_left (hbound z v) (norm_nonneg _)).trans_eq ?_
  rw [show d * (z - v) = d * z + -(d * v) by ring, Real.exp_add]
  ring

theorem integrable_oneSidedAiryProduct (h : FiniteWedge) (r : TASEP.Positive)
    (x y u v : ℝ) :
    Integrable (fun z => hittingAiryKernel h true r (-x) z u * airyKernel r y z v) :=
  integrable_reflectedAiryProduct h true r (-x) y u v

end KPZDirectedLandscape.KPZFixedPoint
