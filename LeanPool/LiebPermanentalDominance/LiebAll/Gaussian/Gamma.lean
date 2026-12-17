/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Gaussian.Mixture
public import LeanPool.LiebPermanentalDominance.LiebAll.Scalar.LogGain

/-! # Affine minorants of reciprocal moments -/

public section
namespace Lieb.Gaussian
open MeasureTheory Real Set

variable {t h l m v : ℝ}

/-- The affine interpolation between one and the radial variable. -/
@[expose] noncomputable def factor (t x : ℝ) := 1-t+t*x

/-- The centered reciprocal-affine expression used in the radial moment estimate. -/
@[expose] noncomputable def test (t m v x : ℝ) :=
  1 / factor t x + v * factor t x - (m+v)

theorem factor_pos (ht : 0 < t) (hu : t < 1) {x : ℝ} (hx : 0 ≤ x) :
    0 < factor t x := add_pos_of_pos_of_nonneg (sub_pos.mpr hu) (mul_nonneg ht.le hx)

theorem integrable_inv (n : ℕ) (ht : 0 < t) (hu : t < 1) :
    Integrable (fun z : ℂ => ‖z‖ ^ n * (1 / factor t (‖z‖^2))) stdComplexGaussianOne := by
  refine ((integrable_norm_pow_stdComplexGaussianOne n).mul_const (1/(1-t))).mono'
    (by unfold factor; fun_prop) (ae_of_all _ fun z => ?_)
  have hp := factor_pos ht hu (sq_nonneg ‖z‖)
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (sub_pos.mpr hu)
    (le_add_of_nonneg_right (by positivity))) (by positivity)

theorem integrable_factor (n : ℕ) (t : ℝ) :
    Integrable (fun z : ℂ => ‖z‖ ^ n * factor t (‖z‖^2)) stdComplexGaussianOne := by
  refine (((integrable_norm_pow_stdComplexGaussianOne n).mul_const (1-t)).add
    ((integrable_norm_pow_stdComplexGaussianOne (n+2)).mul_const t)).congr (ae_of_all _ fun z => ?_)
  simp only [Pi.add_apply, factor, pow_add]
  ring

theorem factor_integral (k : ℕ) (t : ℝ) :
    (∫ z : ℂ, ‖z‖ ^ (2*k) * factor t (‖z‖^2) ∂stdComplexGaussianOne) =
      k.factorial * (1+t*k) := by
  have he (z : ℂ) : ‖z‖^(2*k) * factor t (‖z‖^2) =
      ‖z‖^(2*k)*(1-t) + ‖z‖^(2*(k+1))*t := by
    rw [factor, Nat.mul_add, pow_add]; ring
  simp_rw [he]
  rw [integral_add ((integrable_norm_pow_stdComplexGaussianOne _).mul_const _)
    ((integrable_norm_pow_stdComplexGaussianOne _).mul_const _), integral_mul_const,
    integral_mul_const, integral_norm_pow_stdComplexGaussianOne,
    integral_norm_pow_stdComplexGaussianOne, Nat.factorial_succ]
  push_cast
  ring

/-- The Gaussian radial moment weighted by the reciprocal interpolation factor. -/
@[expose] noncomputable def inverseMass (k : ℕ) (t : ℝ) :=
   ∫ z : ℂ, ‖z‖ ^ (2*k) * (1/factor t (‖z‖^2)) ∂stdComplexGaussianOne

theorem test_radial (ht : 0 < t) (hu : t < 1)
    (hd : ∀ k : ℕ, k.factorial * (m - v*t*k) ≤ inverseMass k t) :
    Radial (test t m v) := by
  constructor
  · unfold test factor; fun_prop
  · intro n
    refine (((integrable_inv n ht hu).add ((integrable_factor n t).const_mul v)).sub
      ((integrable_norm_pow_stdComplexGaussianOne n).mul_const (m+v))).congr
      (ae_of_all _ fun z => ?_)
    simp only [Pi.sub_apply, Pi.add_apply, test]
    ring
  · intro k
    have he (z : ℂ) : ‖z‖^(2*k)*test t m v (‖z‖^2) =
        ‖z‖^(2*k)*(1/factor t (‖z‖^2)) + v*(‖z‖^(2*k)*factor t (‖z‖^2)) -
        ‖z‖^(2*k)*(m+v) := by unfold test; ring
    simp_rw [he]
    have hi := integrable_inv (2*k) ht hu
    have hj := (integrable_factor (2*k) t).const_mul v
    have hs := hi.add hj
    simp only [Pi.add_def] at hs
    rw [integral_sub hs ((integrable_norm_pow_stdComplexGaussianOne _).mul_const _),
      integral_add hi hj, integral_const_mul, integral_mul_const, factor_integral,
      integral_norm_pow_stdComplexGaussianOne]
    unfold inverseMass at hd
    linarith [hd k]


theorem inverse_tangent (k : ℕ) (ht : 0 < t) (hu : t < 1) (a : ℝ) :
    k.factorial * (2*a - a^2 * (1+t*k)) ≤ inverseMass k t := by
  have h := integral_mono
    (((integrable_norm_pow_stdComplexGaussianOne (2*k)).mul_const (2*a)).sub
      ((integrable_factor (2*k) t).mul_const (a^2))) (integrable_inv (2*k) ht hu) (by
      intro z
      simp only [Pi.sub_apply]
      rw [mul_assoc, ← mul_sub]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [le_div_iff₀ (factor_pos ht hu (sq_nonneg _))]
      nlinarith [sq_nonneg (1-a*factor t (‖z‖^2))])
  simp only [Pi.sub_apply] at h
  rw [integral_sub ((integrable_norm_pow_stdComplexGaussianOne _).mul_const _)
      ((integrable_factor _ _).mul_const _), integral_mul_const, integral_mul_const,
      integral_norm_pow_stdComplexGaussianOne, factor_integral] at h
  unfold inverseMass
  linarith

theorem inverse_lower (k : ℕ) (ht : 0 < t) (hu : t < 1)
    (hl : l ≤ t) (hh : t ≤ h) :
    Scalar.integral k 1 ((1-l)/h) / h ≤ inverseMass k t := by
  have hh' := ht.trans_le hh
  have hl' := sub_pos.mpr (hl.trans_lt hu)
  have hpos : 0 < (1-l)/h := by positivity
  have hi := Scalar.kernel_integrable k 1 hpos
  have he (z : ℂ) : ‖z‖ ^ (2*k) * (1 / factor t (‖z‖^2)) =
      (fun x : ℝ => x^k * (1 / factor t x)) (‖z‖^2) := by rw [pow_mul]
  unfold inverseMass
  simp_rw [he]
  rw [Scalar.radial_sq (fun x : ℝ => x^k * (1/factor t x)), Scalar.integral, ← integral_div]
  have hb : IntegrableOn (fun x => x^k * (1 / factor t x) * exp (-x)) (Ioi 0) := by
    refine ((Scalar.gamma_integrable k).div_const (1-t)).mono'
      (by apply Measurable.aestronglyMeasurable; unfold factor; fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx' : 0 < x := hx
    have hp := factor_pos ht hu hx'.le
    rw [Real.norm_of_nonneg (by positivity), mul_right_comm, ← div_eq_mul_one_div]
    exact div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr hu)
      (le_add_of_nonneg_right (by positivity))
  apply integral_mono_ae (hi.div_const h) hb
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx' : 0 < x := hx
  rw [Scalar.kernel, pow_one, div_div, mul_right_comm (x^k), ← div_eq_mul_one_div]
  apply div_le_div_of_nonneg_left (by positivity) (factor_pos ht hu hx'.le)
  rw [add_mul, div_mul_cancel₀ _ hh'.ne', factor]
  linarith [mul_le_mul_of_nonneg_right hh hx'.le]

end Lieb.Gaussian
