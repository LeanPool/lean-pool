/-
Copyright (c) 2027 Wen Yang, Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wen Yang, Michel Hua
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.InteriorAngle
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Semicircle

/-!
# The cosine and sine rules of hyperbolic trigonometry

Angles are the interior angles `interiorAngle A B C` of Tau Ceti: the angle at `A` between the
geodesics from `A` to `B` and from `A` to `C`. The vector `direction A B` is a positive multiple of
the velocity at `A` of the geodesic from `A` to `B`; its norm and its inner products are polynomials
in the coordinates and in the hyperbolic cosines of the distances, which gives the first rule.

## Main results

* `cosh_dist_eq`: the first cosine rule, which gives a side from the other two and their angle;
* `sinh_mul_sin_eq`: the sine rule;
* `cos_add_cos_mul_cos`: the second cosine rule, which gives a side from the three angles;
* `cosh_dist_eq_mul_of_angle_eq_pi_div_two`: the hyperbolic theorem of Pythagoras.
-/

@[expose] public section

namespace LeanPool.HyperbolicTrigonometry

open UpperHalfPlane TauCeti TauCeti.UpperHalfPlane Real
open scoped RealInnerProductSpace

/-- A vector tangent at `z` to the geodesic from `z` to `w`. Its norm is
`2 Im z Im w sinh (dist z w)`. -/
def direction (z w : ℍ) : ℂ :=
  ⟨2 * z.im * (w.re - z.re), (w.re - z.re) ^ 2 + w.im ^ 2 - z.im ^ 2⟩

private lemma inner_eq (x y : ℂ) : ⟪x, y⟫ = x.re * y.re + x.im * y.im := by
  rw [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem direction_re (z w : ℍ) : (direction z w).re = 2 * z.im * (w.re - z.re) := rfl

theorem direction_im (z w : ℍ) :
    (direction z w).im = (w.re - z.re) ^ 2 + w.im ^ 2 - z.im ^ 2 := rfl

/-- The velocity at `z` of the geodesic from `z` to `w` is a positive multiple of
`direction z w`. -/
theorem exists_velocity_eq_smul_direction {z w : ℍ} (h : z ≠ w) :
    ∃ r : ℝ, 0 < r ∧ velocity (geodesicBetween z w) 0 = r • direction z w := by
  have hz := z.im_pos
  have hw := w.im_pos
  by_cases hre : z.re = w.re
  · obtain ⟨μ, hμ, hv⟩ := exists_velocity_geodesicBetween_zero_eq_of_re_eq hre h
    refine ⟨μ / (w.im + z.im), by positivity, ?_⟩
    have h0 : w.im + z.im ≠ 0 := by positivity
    rw [hv, ← Complex.ofReal_sub, ← Complex.ofReal_mul]
    apply Complex.ext
    · rw [Complex.re_ofReal_mul, Complex.I_re, Complex.smul_re, direction_re, hre, sub_self,
        mul_zero, mul_zero, smul_zero]
    · rw [Complex.im_ofReal_mul, Complex.I_im, Complex.smul_im, smul_eq_mul, direction_im, hre]
      field_simp
      ring
  · obtain ⟨μ, hμ, hv⟩ := exists_velocity_geodesicBetween_zero_eq hre
    have h0 : w.re - z.re ≠ 0 := sub_ne_zero.2 (Ne.symm hre)
    refine ⟨-(μ * (w.re - z.re)) / (2 * (w.re - z.re) ^ 2),
      div_pos (neg_pos.2 hμ) (by positivity), ?_⟩
    have hc : 2 * (w.re - z.re) * circleCenter z w =
        w.re ^ 2 + w.im ^ 2 - (z.re ^ 2 + z.im ^ 2) := by
      rw [circleCenter_def, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero h0),
        Complex.normSq_apply, Complex.normSq_apply]
      simp only [coe_re, coe_im]
      ring
    rw [hv]
    apply Complex.ext
    · rw [Complex.re_ofReal_mul, Complex.I_mul_re, Complex.sub_im, Complex.ofReal_im,
        Complex.smul_re, smul_eq_mul, direction_re, coe_im]
      field_simp
      ring
    · rw [Complex.im_ofReal_mul, Complex.I_mul_im, Complex.sub_re, Complex.ofReal_re,
        Complex.smul_im, smul_eq_mul, direction_im, coe_re]
      field_simp
      linear_combination (-μ) * hc

/-- The interior angle at `z` is the Euclidean angle of the two directions. -/
theorem interiorAngle_eq {z w u : ℍ} (hw : z ≠ w) (hu : z ≠ u) :
    interiorAngle z w u = InnerProductGeometry.angle (direction z w) (direction z u) := by
  obtain ⟨r, hr, h1⟩ := exists_velocity_eq_smul_direction hw
  obtain ⟨s, hs, h2⟩ := exists_velocity_eq_smul_direction hu
  rw [interiorAngle_def, geodesicAngle_def, h1, h2,
    InnerProductGeometry.angle_smul_left_of_pos _ _ hr,
    InnerProductGeometry.angle_smul_right_of_pos _ _ hs]

private lemma cosh_dist_mul (z w : ℍ) :
    2 * z.im * w.im * cosh (dist z w) = (w.re - z.re) ^ 2 + z.im ^ 2 + w.im ^ 2 := by
  have hz := z.im_pos.ne'
  have hw := w.im_pos.ne'
  rw [cosh_dist']
  field_simp
  ring

theorem norm_direction (z w : ℍ) :
    ‖direction z w‖ = 2 * z.im * w.im * sinh (dist z w) := by
  have hz := z.im_pos
  have hw := w.im_pos
  refine (sq_eq_sq₀ (norm_nonneg _)
    (mul_nonneg (by positivity) (sinh_nonneg_iff.2 dist_nonneg))).1 ?_
  rw [Complex.sq_norm, Complex.normSq_apply, mul_pow, sinh_sq]
  simp only [direction]
  linear_combination (-(2 * z.im * w.im * cosh (dist z w)) - ((w.re - z.re) ^ 2 + z.im ^ 2 +
    w.im ^ 2)) * cosh_dist_mul z w

theorem inner_direction (z w u : ℍ) :
    ⟪direction z w, direction z u⟫ = (2 * z.im * w.im) * (2 * z.im * u.im) *
      (cosh (dist z w) * cosh (dist z u) - cosh (dist w u)) := by
  rw [inner_eq]
  simp only [direction]
  linear_combination (-(2 * z.im * u.im * cosh (dist z u))) * cosh_dist_mul z w -
    ((w.re - z.re) ^ 2 + z.im ^ 2 + w.im ^ 2) * cosh_dist_mul z u +
    2 * z.im ^ 2 * cosh_dist_mul w u

/-- **The first cosine rule**, for the side opposite to `z`. -/
theorem cosh_dist_eq (z w u : ℍ) :
    cosh (dist w u) = cosh (dist z w) * cosh (dist z u) -
      sinh (dist z w) * sinh (dist z u) * cos (interiorAngle z w u) := by
  rcases eq_or_ne z w with rfl | hw
  · simp
  rcases eq_or_ne z u with rfl | hu
  · simp [dist_comm]
  have h := InnerProductGeometry.cos_angle_mul_norm_mul_norm (direction z w) (direction z u)
  rw [inner_direction, norm_direction, norm_direction] at h
  have h0 : (2 * z.im * w.im) * (2 * z.im * u.im) ≠ 0 := by
    have := z.im_pos
    have := w.im_pos
    have := u.im_pos
    positivity
  refine mul_left_cancel₀ h0 ?_
  rw [interiorAngle_eq hw hu]
  linear_combination h

/-- **The hyperbolic theorem of Pythagoras.** -/
theorem cosh_dist_eq_mul_of_angle_eq_pi_div_two {z w u : ℍ} (h : interiorAngle z w u = π / 2) :
    cosh (dist w u) = cosh (dist z w) * cosh (dist z u) := by
  rw [cosh_dist_eq z w u, h, cos_pi_div_two, mul_zero, sub_zero]

theorem sin_interiorAngle_nonneg (z w u : ℍ) : 0 ≤ sin (interiorAngle z w u) :=
  sin_nonneg_of_nonneg_of_le_pi (interiorAngle_nonneg z w u) (interiorAngle_le_pi z w u)

lemma sinh_dist_pos {z w : ℍ} (h : z ≠ w) : 0 < sinh (dist z w) :=
  sinh_pos_iff.2 (dist_pos.2 h)

private lemma sq_sinh_mul_sin (z w u : ℍ) :
    (sinh (dist z w) * sinh (dist z u) * sin (interiorAngle z w u)) ^ 2 =
      1 + 2 * (cosh (dist w u) * cosh (dist z u) * cosh (dist z w)) - cosh (dist w u) ^ 2 -
        cosh (dist z u) ^ 2 - cosh (dist z w) ^ 2 := by
  have h := cosh_dist_eq z w u
  rw [mul_pow, sin_sq, mul_sub, ← mul_pow, show sinh (dist z w) * sinh (dist z u) *
    cos (interiorAngle z w u) = cosh (dist z w) * cosh (dist z u) - cosh (dist w u) by
      linear_combination h, mul_pow, sinh_sq, sinh_sq]
  ring

/-- **The sine rule.** -/
theorem sinh_mul_sin_eq {z w : ℍ} (h : z ≠ w) (u : ℍ) :
    sinh (dist z u) * sin (interiorAngle z w u) = sinh (dist w u) * sin (interiorAngle w u z) := by
  have s1 := sq_sinh_mul_sin z w u
  have s2 := sq_sinh_mul_sin w u z
  have hc := sinh_dist_pos h
  rw [dist_comm u z, dist_comm w z] at s2
  have hb : 0 ≤ sinh (dist z u) * sin (interiorAngle z w u) :=
    mul_nonneg (sinh_nonneg_iff.2 dist_nonneg) (sin_interiorAngle_nonneg ..)
  have ha : 0 ≤ sinh (dist w u) * sin (interiorAngle w u z) :=
    mul_nonneg (sinh_nonneg_iff.2 dist_nonneg) (sin_interiorAngle_nonneg ..)
  refine (sq_eq_sq₀ hb ha).1 (mul_left_cancel₀ (pow_pos hc 2).ne' ?_)
  linear_combination s1 - s2

/-- **The second cosine rule**, for the side from `z` to `w`. -/
theorem cos_add_cos_mul_cos {z w u : ℍ} (hzw : z ≠ w) (hwu : w ≠ u) (huz : u ≠ z) :
    cos (interiorAngle u z w) + cos (interiorAngle z w u) * cos (interiorAngle w u z) =
      sin (interiorAngle z w u) * sin (interiorAngle w u z) * cosh (dist z w) := by
  have h1 := cosh_dist_eq z w u
  have h2 := cosh_dist_eq w u z
  have h3 := cosh_dist_eq u z w
  have s1 := sq_sinh_mul_sin z w u
  have e := sinh_mul_sin_eq hzw u
  have hc := sinh_dist_pos hzw
  have hb := sinh_dist_pos huz.symm
  have ha := sinh_dist_pos hwu
  have c2 := sinh_sq (dist z w)
  rw [dist_comm u z, dist_comm w z] at h2
  rw [dist_comm u z, dist_comm u w] at h3
  generalize cosh (dist z w) = Z at *
  generalize cosh (dist z u) = Y at *
  generalize cosh (dist w u) = X at *
  generalize sinh (dist z w) = c at *
  generalize sinh (dist z u) = b at *
  generalize sinh (dist w u) = a at *
  generalize sin (interiorAngle z w u) = sA at *
  generalize sin (interiorAngle w u z) = sB at *
  generalize cos (interiorAngle z w u) = cA at *
  generalize cos (interiorAngle w u z) = cB at *
  generalize cos (interiorAngle u z w) = cC at *
  refine mul_left_cancel₀ (show a * b * c ^ 2 ≠ 0 by positivity) ?_
  have hA : c * b * cA = Z * Y - X := by linear_combination h1
  have hB : a * c * cB = X * Z - Y := by linear_combination h2
  have hC : b * a * cC = Y * X - Z := by linear_combination h3
  have hS : (c * b * sA) * (a * c * sB) =
      1 + 2 * (X * Y * Z) - X ^ 2 - Y ^ 2 - Z ^ 2 := by
    linear_combination s1 - c ^ 2 * b * sA * e
  linear_combination c ^ 2 * hC + (a * c * cB) * hA + (Z * Y - X) * hB - Z * hS + (Y * X - Z) * c2

end LeanPool.HyperbolicTrigonometry
