/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.Deform.ContourGeometry
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
The normalized weight keeps both integer powers throughout the deformation.
The change of variables from the original circle contributes a negative
differential and preserves its counterclockwise orientation.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

/-- Contour weight in the coordinate `z = 1 - 2w`. -/
noncomputable def deformWeight (bar : Bool) (ε r : TASEP.Positive) (n : ℕ+) (y p : ℤ)
    (z : ℂ) : ℂ :=
  Complex.exp (-((r.val / (Real.sqrt ε.val) ^ 3 : ℝ) : ℂ) * z) *
    (1 + z) ^ airyPlusExponent bar n y p * (1 - z) ^ airyMinusExponent bar n y p

theorem deformWeight_scaled (bar : Bool) (ε r : TASEP.Positive) (n : ℕ+) (y p : ℤ) (ζ : ℂ) :
    deformWeight bar ε r n y p ((Real.sqrt ε.val : ℂ) * ζ) =
      discreteAiryWeight bar ε r n y p ζ := by
  unfold deformWeight discreteAiryWeight
  have hd : (Real.sqrt ε.val : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos_of_pos ε.property).ne'
  have hs : (Real.sqrt ε.val : ℂ) ^ 2 = (ε.val : ℂ) := by
    exact_mod_cast Real.sq_sqrt ε.property.le
  have hε : (ε.val : ℂ) ≠ 0 := by exact_mod_cast ε.property.ne'
  congr 3
  push_cast
  field_simp [hd, hε]
  rw [← hs]
  ring

theorem deformWeight_differentiableAt (bar : Bool) (ε r : TASEP.Positive) (n : ℕ+) (y p : ℤ)
    {z : ℂ} (hp : z ≠ -1) (hm : z ≠ 1) :
    DifferentiableAt ℂ (deformWeight bar ε r n y p) z := by
  have hplus : 1 + z ≠ 0 := by
    intro hz
    exact hp (eq_neg_of_add_eq_zero_right hz)
  have hminus : 1 - z ≠ 0 := sub_ne_zero.mpr hm.symm
  have he : DifferentiableAt ℂ
      (fun q : ℂ => Complex.exp (-((r.val / (Real.sqrt ε.val) ^ 3 : ℝ) : ℂ) * q)) z := by
    fun_prop
  have ha : DifferentiableAt ℂ (fun q : ℂ => 1 + q) z := by fun_prop
  have hb : DifferentiableAt ℂ (fun q : ℂ => 1 - q) z := by fun_prop
  exact (he.mul (ha.zpow (Or.inl hplus))).mul (hb.zpow (Or.inl hminus))

theorem deformWeight_log_norm (bar : Bool) (ε r : TASEP.Positive) (n : ℕ+) (y p : ℤ)
    {z : ℂ} (hp : 1 + z ≠ 0) (hm : 1 - z ≠ 0) :
    Real.log ‖deformWeight bar ε r n y p z‖ =
      -(r.val / (Real.sqrt ε.val) ^ 3) * z.re +
      (airyPlusExponent bar n y p : ℝ) * Real.log ‖1 + z‖ +
      (airyMinusExponent bar n y p : ℝ) * Real.log ‖1 - z‖ := by
  rw [deformWeight, norm_mul, norm_mul, Complex.norm_exp, norm_zpow, norm_zpow,
    Real.log_mul (mul_ne_zero (Real.exp_ne_zero _) (zpow_ne_zero _ (norm_ne_zero_iff.mpr hp)))
      (zpow_ne_zero _ (norm_ne_zero_iff.mpr hm)),
    Real.log_mul (Real.exp_ne_zero _) (zpow_ne_zero _ (norm_ne_zero_iff.mpr hp)),
    Real.log_exp, Real.log_zpow, Real.log_zpow]
  rw [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
    Complex.ofReal_im, neg_zero, zero_mul, sub_zero, neg_mul]

/-- The center and both pole locations are separated from this circle. -/
theorem deformCircle_avoids_poles (θ : ℝ) :
    circleMap 1 deformCircleRadius θ ≠ -1 ∧ circleMap 1 deformCircleRadius θ ≠ 1 := by
  have hn := Metric.mem_sphere.mp
    (circleMap_mem_sphere (1 : ℂ) deformCircleRadius_pos.le θ)
  rw [dist_eq_norm] at hn
  constructor
  · intro h
    rw [h, show (-1 : ℂ) - 1 = -2 by ring, norm_neg, Complex.norm_ofNat] at hn
    linarith [deformCircleRadius_lt_one]
  · intro h
    rw [h, sub_self, norm_zero] at hn
    linarith [deformCircleRadius_pos]

/-- Angular integrand of the weight on the normalized circle. -/
noncomputable def deformCircleWeight (f : ℂ → ℂ) (θ : ℝ) : ℂ :=
  f (circleMap 1 deformCircleRadius θ) * (circleMap 0 deformCircleRadius θ * Complex.I)

theorem deformCircleWeight_periodic (f : ℂ → ℂ) :
    Function.Periodic (deformCircleWeight f) (2 * Real.pi) := by
  intro θ
  have he : Complex.exp (((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [show (((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
      (θ : ℂ) * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  simp only [deformCircleWeight, circleMap, he]

theorem deformCircleWeight_continuous (bar : Bool) (ε r : TASEP.Positive) (n : ℕ+) (y p : ℤ) :
    Continuous (deformCircleWeight (deformWeight bar ε r n y p)) := by
  apply Continuous.mul ?_ ((continuous_circleMap 0 _).mul continuous_const)
  apply continuous_iff_continuousAt.mpr
  intro θ
  obtain ⟨hp, hm⟩ := deformCircle_avoids_poles θ
  exact (deformWeight_differentiableAt bar ε r n y p hp hm).continuousAt.comp
    (continuous_circleMap 1 _).continuousAt

private theorem deform_circle_change (f : ℂ → ℂ) :
    (∮ w in C(0, deformCircleRadius / 2), 2 * f (1 - 2 * w)) =
      -(∫ θ in 0..2 * Real.pi, deformCircleWeight f θ) := by
  have hmap (θ : ℝ) :
      1 - 2 * circleMap 0 (deformCircleRadius / 2) θ =
        circleMap 1 deformCircleRadius (θ + Real.pi) := by
    rw [← circleMap_neg_radius]
    simp only [circleMap, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_neg]
    ring
  have htan (θ : ℝ) :
      -2 * circleMap 0 (deformCircleRadius / 2) θ =
        circleMap 0 deformCircleRadius (θ + Real.pi) := by
    rw [← circleMap_neg_radius]
    simp only [circleMap, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_neg]
    ring
  rw [circleIntegral, ← intervalIntegral.integral_neg]
  trans (∫ θ in 0..2 * Real.pi, -deformCircleWeight f (θ + Real.pi))
  · apply intervalIntegral.integral_congr
    intro θ _
    dsimp only
    rw [deriv_circleMap, smul_eq_mul, hmap, deformCircleWeight, ← htan]
    ring
  · rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_add_right, zero_add]
    rw [add_comm (2 * Real.pi) Real.pi,
      (deformCircleWeight_periodic f).intervalIntegral_add_eq Real.pi 0, zero_add,
      intervalIntegral.integral_neg]

theorem scaledDiscreteAiry_eq_normalized_circle (bar : Bool) (ε r : TASEP.Positive)
    (n : ℕ+) (y p : ℤ) :
    (scaledDiscreteAiry bar ε r n y p : ℂ) =
      -(Real.sqrt ε.val : ℂ)⁻¹ *
        (∫ θ in 0..2 * Real.pi, deformCircleWeight (deformWeight bar ε r n y p) θ) /
          (2 * Real.pi * Complex.I) := by
  let ρ : Ioo (0 : ℝ) 1 :=
    ⟨deformCircleRadius / 2, by constructor <;> linarith
      [deformCircleRadius_pos, deformCircleRadius_lt_one]⟩
  let t := 2 * r.val / (ε.val * Real.sqrt ε.val)
  have hδ : (Real.sqrt ε.val : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos_of_pos ε.property).ne'
  have he (bar : Bool) (w : ℂ) :
      (if bar then (1 - w) ^ (p - y + n.val - 1) * Complex.exp (t * (w - 1 / 2)) /
        ((2 : ℂ) ^ (y - p) * w ^ n.val)
      else (1 - w) ^ n.val * Complex.exp (t * (w - 1 / 2)) /
        ((2 : ℂ) ^ (p - y) * w ^ ((n.val : ℤ) + 1 + p - y))) =
      2 * deformWeight bar ε r n y p (1 - 2 * w) := by
    let ζ : ℂ := (1 - 2 * w) / (Real.sqrt ε.val : ℂ)
    have hz : (Real.sqrt ε.val : ℂ) * ζ = 1 - 2 * w := by
      dsimp only [ζ]
      field_simp
    have hw : (1 - (Real.sqrt ε.val : ℂ) * ζ) / 2 = w := by rw [hz]; ring
    obtain ⟨hf, hb⟩ := discreteAiryWeight_eq_contour_integrands ε r n y p ζ
    rw [hw] at hf hb
    rw [← hz, deformWeight_scaled]
    cases bar
    · exact hf
    · exact hb
  obtain ⟨hf, hb⟩ := TASEP.discrete_s_contours t n y p ρ
  have hrad : 0 ≤ ρ.val := ρ.property.1.le
  cases bar
  · simp only [scaledDiscreteAiry, Bool.false_eq_true, ↓reduceIte, Complex.ofReal_mul,
      Complex.ofReal_inv]
    change (Real.sqrt ε.val : ℂ)⁻¹ * (TASEP.discreteS t n y p : ℂ) = _
    rw [hf, circleIntegral.integral_congr hrad (fun w _ => by
      simpa only [Bool.false_eq_true, ↓reduceIte] using he false w)]
    rw [show ρ.val = deformCircleRadius / 2 by rfl, deform_circle_change]
    ring
  · simp only [scaledDiscreteAiry, ↓reduceIte, Complex.ofReal_mul, Complex.ofReal_inv]
    change (Real.sqrt ε.val : ℂ)⁻¹ * (TASEP.discreteSBar t n y p : ℂ) = _
    rw [hb, circleIntegral.integral_congr hrad (fun w _ => by
      simpa only [↓reduceIte] using he true w)]
    rw [show ρ.val = deformCircleRadius / 2 by rfl, deform_circle_change]
    ring

end KPZDirectedLandscape.KPZFixedPoint
