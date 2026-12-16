/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.ScBalLimit.ReflectionLaw
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import LeanPool.FPPFluctuations.Lattice.ScBal.Diagonal
import Mathlib.Analysis.Calculus.Rademacher

/-! Reversal makes the diagonal derivative vanish almost surely (pl:1165–1170). -/

public section

namespace FPPCurvature

open FPPLattice MeasureTheory Filter
open scoped NNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Field" => C(Plane, ℝ)
local notation "diag" => (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + EuclideanSpace.single 1 1)

private theorem upper_det_measurePreserving_reflect :
    MeasurePreserving scBalLimitReflect (volume : Measure Plane) volume := by
  let R : Plane ≃ₗᵢ[ℝ] Plane :=
    { toLinearEquiv :=
        { scBalLimitLinearReflect.toLinearMap with
          invFun := scBalLimitReflect
          left_inv := sc_bal_limit_reflect_involutive
          right_inv := sc_bal_limit_reflect_involutive }
      norm_map' := by
        intro z
        change ‖scBalLimitReflect z‖ = ‖z‖
        simp only [PiLp.norm_eq_of_L2, Fin.sum_univ_two, sc_bal_limit_reflect_zero,
          sc_bal_limit_reflect_one, norm_neg, add_comm] }
  exact R.measurePreserving

theorem upper_det_ae_diag_invariant (Λ : ProbabilityMeasure Field) (K : ℝ≥0)
    (hLip : ∀ᵐ (f : Field) ∂(Λ : Measure Field), LipschitzWith K (f : Plane → ℝ))
    (M : ℝ) (hreflect : Λ.map (scBalLimitReflectField 0) = Λ)
    (hzero : ∀ᵐ z ∂(volume : Measure Plane),
      (∀ᵐ (f : Field) ∂(Λ : Measure Field), DifferentiableAt ℝ (⇑f) z) ∧
      ∫ f : Field, (-(fderiv ℝ (⇑f) z (EuclideanSpace.single 0 1)) -
        fderiv ℝ (⇑f) z (EuclideanSpace.single 1 1)) *
        (M + 1 + fderiv ℝ (⇑f) z (EuclideanSpace.single 0 1)) ∂(Λ : Measure Field) = 0) :
    ∀ᵐ (f : Field) ∂(Λ : Measure Field), ∀ (z : Plane) (s : ℝ), f (z + s • diag) = f z := by
  have hm (z : Plane) (i : Fin 2) : Measurable (fun f : Field =>
      fderiv ℝ (⇑f) z (EuclideanSpace.single i 1)) :=
    (measurable_fderiv_apply_const_with_param ℝ continuous_eval
      (EuclideanSpace.single i 1)).comp (measurable_id.prodMk measurable_const)
  apply sc_bal_ae_diag_invariant Λ K hLip
  filter_upwards [hzero, upper_det_measurePreserving_reflect.quasiMeasurePreserving.ae hzero]
    with z hz hRz
  let a (f : Field) := fderiv ℝ (⇑f) z (EuclideanSpace.single 0 1)
  let b (f : Field) := fderiv ℝ (⇑f) z (EuclideanSpace.single 1 1)
  let g (f : Field) := (-a f - b f) * (M + 1 + a f)
  let g' (f : Field) := (b f + a f) * (M + 1 - b f)
  let R := scBalLimitReflectField 0
  let v := scBalLimitReflect z
  let r (f : Field) := (-(fderiv ℝ (⇑f) v (EuclideanSpace.single 0 1)) -
    fderiv ℝ (⇑f) v (EuclideanSpace.single 1 1)) *
    (M + 1 + fderiv ℝ (⇑f) v (EuclideanSpace.single 0 1))
  have hr : Measurable r := (((hm v 0).neg.sub (hm v 1))).mul ((hm v 0).const_add _)
  have he : r ∘ R =ᵐ[(Λ : Measure Field)] g' := by
    filter_upwards [hz.1] with f hf
    have H := (sc_bal_limit_reflected_fderiv f z hf).2
    have h₀ : -fderiv ℝ (⇑(R f)) v (EuclideanSpace.single 0 1) = b f := H 0
    have h₁ : -fderiv ℝ (⇑(R f)) v (EuclideanSpace.single 1 1) = a f := H 1
    change r (R f) = g' f
    dsimp only [r, g']
    rw [show fderiv ℝ (⇑(R f)) v (EuclideanSpace.single 0 1) = -b f by linarith only [h₀],
      show fderiv ℝ (⇑(R f)) v (EuclideanSpace.single 1 1) = -a f by linarith only [h₁]]
    ring
  have hmap : Measure.map R (Λ : Measure Field) = (Λ : Measure Field) := congrArg Subtype.val
    hreflect
  have hG' : ∫ f, g' f ∂(Λ : Measure Field) = 0 := by
    rw [← integral_congr_ae he]
    change (∫ f, r (R f) ∂(Λ : Measure Field)) = 0
    have hR : Measurable R := sc_bal_limit_reflectField_zero_continuous.measurable
    rw [← integral_map hR.aemeasurable hr.aestronglyMeasurable, hmap]
    exact hRz.2
  have hbnd (i : Fin 2) : ∀ᵐ (f : Field) ∂(Λ : Measure Field),
      ‖fderiv ℝ (⇑f) z (EuclideanSpace.single i 1)‖ ≤ (K : ℝ) := by
    filter_upwards [hLip] with f hf
    calc
      _ ≤ ‖fderiv ℝ (⇑f) z‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ (K : ℝ) := by simpa using norm_fderiv_le_of_lipschitz (𝕜 := ℝ) (x₀ := z) hf
  have hsum (f : Field) (ha : ‖a f‖ ≤ (K : ℝ)) (hb : ‖b f‖ ≤ (K : ℝ)) :
      ‖a f + b f‖ ≤ (K : ℝ) + K := (norm_add_le _ _).trans (add_le_add ha hb)
  have hG : Integrable g (Λ : Measure Field) := by
    refine (integrable_const (((K : ℝ) + K) * (‖M + 1‖ + K))).mono'
      (((hm z 0).neg.sub (hm z 1)).mul ((hm z 0).const_add _)).aestronglyMeasurable ?_
    filter_upwards [hbnd 0, hbnd 1] with f h₀ h₁
    change ‖a f‖ ≤ (K : ℝ) at h₀
    change ‖b f‖ ≤ (K : ℝ) at h₁
    simp only [g, norm_mul, sub_eq_add_neg, ← neg_add, norm_neg]
    exact mul_le_mul (hsum f h₀ h₁) ((norm_add_le _ _).trans (add_le_add le_rfl h₀))
      (norm_nonneg _) (by positivity)
  have hG'int : Integrable g' (Λ : Measure Field) := by
    refine (integrable_const (((K : ℝ) + K) * (‖M + 1‖ + K))).mono'
      (((hm z 1).add (hm z 0)).mul (measurable_const.sub (hm z 1))).aestronglyMeasurable ?_
    filter_upwards [hbnd 0, hbnd 1] with f h₀ h₁
    change ‖a f‖ ≤ (K : ℝ) at h₀
    change ‖b f‖ ≤ (K : ℝ) at h₁
    simp only [g', norm_mul]
    exact mul_le_mul (add_comm (b f) (a f) ▸ hsum f h₀ h₁)
      ((norm_sub_le _ _).trans (add_le_add le_rfl h₁)) (norm_nonneg _) (by positivity)
  have hsq (f : Field) : (a f + b f) ^ 2 = -(g f + g' f) := by
    dsimp only [g, g']
    ring
  have hi : Integrable (fun f => (a f + b f) ^ 2) (Λ : Measure Field) := by
    simp_rw [hsq]
    exact (hG.add hG'int).neg
  have hmean : ∫ f, (a f + b f) ^ 2 ∂(Λ : Measure Field) = 0 := by
    simp_rw [hsq]
    rw [integral_neg, integral_add hG hG'int, show (∫ f, g f ∂(Λ : Measure Field)) = 0 from hz.2,
      hG', add_zero, neg_zero]
  have hae := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun f => sq_nonneg (a f + b f)) hi).mp hmean
  dsimp only
  intro i
  apply integral_eq_zero_of_ae
  filter_upwards [hae] with f hf
  have h := eq_zero_of_pow_eq_zero hf
  change (-a f + -b f) * _ = 0
  rw [← neg_add, h, neg_zero, zero_mul]

end FPPCurvature
