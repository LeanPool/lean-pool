/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.RBM.LimitKernel.Defs
public import LeanPool.KPZDirectedLandscape.Frozen.Defs.AiryKernel
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.AiryHit.AiryVertical
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# MQR's free Airy kernel is NQR's `S_{−t,x}`

The host's `airyKernel r x z v` is the contour integral from equation (3.10) of
MQR's Acta edition and equals NQR's `S_{−r,x}(v − z)`.
Shift the vertical contour by `x/r` and rescale it by `r^{1/3}`.
-/

public section

open MeasureTheory Set
open scoped BigOperators

namespace KPZIdentification.RBM.LimitKernel

open KPZDirectedLandscape

private theorem limitKernel_cbrt_cube {r : ℝ} (hr : 0 < r) : (r ^ (1 / 3 : ℝ)) ^ 3 = r := by
  rw [one_div]
  exact_mod_cast Real.rpow_inv_natCast_pow hr.le (n := 3) (by norm_num)

private theorem limitKernel_exponent (R P w X x zv : ℂ) (hP : P ≠ 0) (hR : R = P ^ 3)
    (hX : X = P⁻¹ * -zv + P⁻¹ * R⁻¹ * x ^ 2) :
    R * w ^ 3 / 3 + x * w ^ 2 + zv * w =
      (2 * x ^ 3 / (3 * R ^ 2) + -zv * x / R) +
        ((P * (w + x / R)) ^ 3 / 3 - X * (P * (w + x / R))) := by
  subst hR hX
  field_simp
  ring

private theorem limitKernel_vertical_eq (r : Ioi (0 : ℝ)) (x z v d t : ℝ) :
    let P := r.val ^ (1 / 3 : ℝ)
    let X := r.val ^ (-(1 / 3) : ℝ) * (v - z) + r.val ^ (-(4 / 3) : ℝ) * x ^ 2
    let E := 2 * x ^ 3 / (3 * r.val ^ 2) + (v - z) * x / r.val
    KPZFixedPoint.mqrVerticalIntegrand r x z v d t =
      (Real.exp E : ℂ) * ((Complex.exp
        ((((P * (d + x / r.val) : ℝ) : ℂ) + ((P * t : ℝ) : ℂ) * Complex.I) ^ 3 / 3 -
          (X : ℂ) * (((P * (d + x / r.val) : ℝ) : ℂ) + ((P * t : ℝ) : ℂ) * Complex.I))) /
          (2 * (Real.pi : ℂ))) := by
  intro P X E
  have hr := r.property
  have hP : 0 < P := Real.rpow_pos_of_pos hr _
  have hP3 : P ^ 3 = r.val := limitKernel_cbrt_cube hr
  have hneg : r.val ^ (-(1 / 3) : ℝ) = P⁻¹ := Real.rpow_neg hr.le _
  have hneg4 : r.val ^ (-(4 / 3) : ℝ) = P⁻¹ * r.val⁻¹ := by
    rw [show (-(4 / 3) : ℝ) = -(1 / 3) + -1 by norm_num, Real.rpow_add hr, hneg,
      Real.rpow_neg_one]
  have hXdef : X = P⁻¹ * (v - z) + P⁻¹ * r.val⁻¹ * x ^ 2 := by
    simp only [X, hneg, hneg4]
  unfold KPZFixedPoint.mqrVerticalIntegrand KPZFixedPoint.mqrContour
  rw [Complex.ofReal_exp, ← mul_div_assoc, ← Complex.exp_add]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hexp := limitKernel_exponent (r.val : ℂ) (P : ℂ) ((d : ℂ) + (t : ℂ) * Complex.I) (X : ℂ)
    (x : ℂ) ((z - v : ℝ) : ℂ) (Complex.ofReal_ne_zero.mpr hP.ne') (by exact_mod_cast hP3.symm)
    (by rw [hXdef]; push_cast; ring)
  have hE : ((E : ℝ) : ℂ) = 2 * (x : ℂ) ^ 3 / (3 * (r.val : ℂ) ^ 2) +
      -((z - v : ℝ) : ℂ) * x / r.val := by
    simp only [E]; push_cast; ring
  have hlin : (((P * (d + x / r.val) : ℝ) : ℂ) + ((P * t : ℝ) : ℂ) * Complex.I) =
      (P : ℂ) * ((d : ℂ) + (t : ℂ) * Complex.I + (x : ℂ) / r.val) := by
    push_cast; ring
  rw [hE, hlin, hexp]
  field_simp

/-- MQR's free Airy kernel is NQR's `S_{−r,x}(v − z)`. -/
theorem airyKernel_eq_nqrAiryProfile (r : Ioi (0 : ℝ)) (x z v : ℝ) :
    airyKernel r x z v = nqrAiryProfile r x (v - z) := by
  have hr := r.property
  set P := r.val ^ (1 / 3 : ℝ) with hPdef
  have hP : 0 < P := Real.rpow_pos_of_pos hr _
  set X := r.val ^ (-(1 / 3) : ℝ) * (v - z) + r.val ^ (-(4 / 3) : ℝ) * x ^ 2 with hXdef
  set E := 2 * x ^ 3 / (3 * r.val ^ 2) + (v - z) * x / r.val with hEdef
  set d := (|x| + 1) / r.val with hd
  have hd0 : 0 < d := div_pos (by positivity) hr
  have hdecay : 0 < r.val * d + x := by
    rw [hd, mul_div_cancel₀ _ hr.ne']
    linarith [neg_abs_le x]
  have hline : 0 < P * (d + x / r.val) := by
    apply mul_pos hP
    have : 0 < (r.val * d + x) / r.val := div_pos hdecay hr
    rwa [add_div, mul_div_cancel_left₀ _ hr.ne'] at this
  let a : Ioi (0 : ℝ) := ⟨P * (d + x / r.val), hline⟩
  have hpt (t : ℝ) : KPZFixedPoint.mqrVerticalIntegrand r x z v d t =
      (Real.exp E : ℂ) * Airy.airyVerticalIntegrand a X (P * t) := by
    rw [limitKernel_vertical_eq r x z v d t]
    rfl
  have hint : (∫ t, KPZFixedPoint.mqrVerticalIntegrand r x z v d t) =
      (Real.exp E : ℂ) * ((P⁻¹ : ℝ) : ℂ) * (Airy.airyAi X : ℂ) := by
    simp_rw [hpt]
    rw [integral_const_mul, Measure.integral_comp_mul_left
      (fun s => Airy.airyVerticalIntegrand a X s) P, Airy.airyAi_vertical a X,
      abs_of_pos (inv_pos.mpr hP), Complex.real_smul]
    ring
  rw [airyKernel, KPZFixedPoint.integral_mqrAiryIntegrand_eq_vertical r x z v d hd0 hdecay, hint]
  have hneg : r.val ^ (-(1 / 3) : ℝ) = P⁻¹ := Real.rpow_neg hr.le _
  have hre : ((Real.exp E : ℂ) * ((P⁻¹ : ℝ) : ℂ) * (Airy.airyAi X : ℂ)).re =
      Real.exp E * P⁻¹ * Airy.airyAi X := by
    simp only [← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hre]
  change _ = r.val ^ (-(1 / 3) : ℝ) * Real.exp E * Airy.airyAi X
  rw [hneg]
  ring

/-- NQR's operator kernel as MQR's free Airy kernel in reflected variables. -/
theorem nqrAiryOp_eq_airyKernel (t : Ioi (0 : ℝ)) (x v u : ℝ) :
    nqrAiryOp t x v u = airyKernel t x (-v) (-u) := by
  rw [airyKernel_eq_nqrAiryProfile, nqrAiryOp]
  ring_nf

end KPZIdentification.RBM.LimitKernel

end
