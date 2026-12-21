/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.Deform.RayDominance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
On the retained circle the leading phase is bounded by its value at the
ray endpoints. This value is strictly negative. The compact-coordinate
perturbations are smaller by at least one power of the mesh.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

private theorem deform_arc_norms (θ : ℝ) :
    let z := circleMap 1 deformCircleRadius θ
    ‖1 - z‖ ^ 2 = 3 / 4 ∧ ‖1 + z‖ ^ 2 = 3 / 4 + 4 * z.re := by
  dsimp only
  have hm := Metric.mem_sphere.mp
    (circleMap_mem_sphere (1 : ℂ) deformCircleRadius_pos.le θ)
  rw [dist_eq_norm, norm_sub_rev] at hm
  refine ⟨by rw [hm, deformCircleRadius_sq], ?_⟩
  have h := deformCircleRadius_sq
  rw [← hm, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, zero_sub, mul_neg, neg_mul, neg_neg] at h
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.one_re, Complex.one_im, zero_add]
  nlinarith only [h]

private theorem deform_arc_log_form (θ : ℝ) :
    let z := circleMap 1 deformCircleRadius θ
    deformLeadingPhase z =
      (Real.log (3 / 4 + 4 * z.re) - Real.log (3 / 4)) / 4 - z.re := by
  obtain ⟨hm, hp⟩ := deform_arc_norms θ
  unfold deformLeadingPhase deformLogDiff
  dsimp only
  rw [← hp, ← hm, Real.log_pow, Real.log_pow]
  push_cast
  ring

private theorem deform_arc_leading_le {θ : ℝ}
    (hθ : θ ∈ Icc (-deformCircleAngle) deformCircleAngle) :
    deformLeadingPhase (circleMap 1 deformCircleRadius θ) ≤ -(1 / 48 : ℝ) := by
  let x := (circleMap 1 deformCircleRadius θ).re
  have hx : 1 / 4 ≤ x := deformCircle_far_re hθ
  have hend : (circleMap 1 deformCircleRadius deformCircleAngle).re = 1 / 4 := by
    rw [deformCircle_re, deformCircle_cos_angle]
    nlinarith only [deformCircleRadius_sq]
  have hcmp : Real.log (3 / 4 + 4 * x) - Real.log (7 / 4) ≤ 4 * (x - 1 / 4) := by
    have hpos : 0 < 3 / 4 + 4 * x := by linarith only [hx]
    rw [← Real.log_div hpos.ne' (by norm_num)]
    have hb := Real.log_le_sub_one_of_pos (div_pos hpos (by norm_num : (0 : ℝ) < 7 / 4))
    linarith only [hb, hx]
  calc
    _ ≤ deformLeadingPhase (circleMap 1 deformCircleRadius deformCircleAngle) := by
      rw [deform_arc_log_form, deform_arc_log_form, hend]
      norm_num
      change (Real.log (3 / 4 + 4 * x) - Real.log (3 / 4)) / 4 ≤
        (Real.log (7 / 4) - Real.log (3 / 4)) / 4 - 1 / 4 + x
      linarith only [hcmp]
    _ ≤ _ := by
      have he : ((1 / 2 : ℝ) : ℂ) * deformRayDir true = airyRay (1 / 2) :=
        deformRayDir_airyRay true (by norm_num)
      rw [deformCircle_endpoint_top, ← he]
      convert deformRayLeading_bound true (t := 1 / 2) (by constructor <;> norm_num) using 1
      norm_num

private theorem deform_arc_log_bounds {θ : ℝ}
    (hθ : θ ∈ Icc (-deformCircleAngle) deformCircleAngle) :
    let z := circleMap 1 deformCircleRadius θ
    let B := Real.log 3 + |Real.log deformCircleRadius|
    |deformLogDiff z| ≤ B ∧ |deformLogSum z| ≤ B := by
  let z := circleMap 1 deformCircleRadius θ
  have hx : 1 / 4 ≤ z.re := deformCircle_far_re hθ
  have hm := Metric.mem_sphere.mp
    (circleMap_mem_sphere (1 : ℂ) deformCircleRadius_pos.le θ)
  rw [dist_eq_norm, norm_sub_rev] at hm
  change ‖1 - z‖ = _ at hm
  have hlo : 1 ≤ ‖1 + z‖ := by
    have h := Complex.re_le_norm (1 + z)
    rw [Complex.add_re, Complex.one_re] at h
    linarith only [h, hx]
  have hhi : ‖1 + z‖ ≤ 3 := by
    have h := norm_add_le (2 : ℂ) (z - 1)
    rw [show (2 : ℂ) + (z - 1) = 1 + z by ring, Complex.norm_ofNat, norm_sub_rev, hm] at h
    linarith only [h, deformCircleRadius_lt_one]
  have hl : |Real.log ‖1 + z‖| ≤ Real.log 3 := by
    rw [abs_of_nonneg (Real.log_nonneg hlo)]
    exact Real.log_le_log (by linarith only [hlo]) hhi
  dsimp only
  change |Real.log ‖1 + z‖ - Real.log ‖1 - z‖| ≤ _ ∧
    |Real.log ‖1 + z‖ + Real.log ‖1 - z‖| ≤ _
  rw [hm]
  exact ⟨(abs_sub _ _).trans (add_le_add hl le_rfl),
    (abs_add_le _ _).trans (add_le_add hl le_rfl)⟩

private theorem deform_abs_arc_coefficients (δ R H X s : ℝ)
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hR : 0 ≤ R) (hH : |H| ≤ R) (hX : |X| ≤ R)
    (hs : |s| = 1) :
    |(δ ^ 2 * H + δ ^ 3 * s) / 2| ≤ δ * (R + 1) ∧
    |δ * s * X + δ ^ 3 / 2| ≤ δ * (R + 1) := by
  have h₂ : δ ^ 2 ≤ δ := by nlinarith only [mul_le_mul_of_nonneg_left hδ1 hδ]
  have h₃ : δ ^ 3 ≤ δ := by
    nlinarith only [mul_le_mul_of_nonneg_left h₂ hδ, h₂]
  constructor
  · rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, hs, mul_one, abs_of_nonneg (sq_nonneg δ), abs_of_nonneg (pow_nonneg hδ 3)]
    have h := mul_le_mul h₂ hH (abs_nonneg H) hδ
    nlinarith only [h, h₃, mul_nonneg hδ hR, hδ]
  · refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, hs, mul_one, abs_of_nonneg hδ,
      abs_of_nonneg (div_nonneg (pow_nonneg hδ 3) (by norm_num))]
    linarith only [mul_le_mul_of_nonneg_left hX hδ, h₃, hδ,
      show δ * (R + 1) = δ * R + δ by ring]

private theorem deform_arc_bound (r : TASEP.Positive) (R : ℝ) (hR : 0 ≤ R) :
    ∀ᶠ ε in positiveAtZero, ∀ (bar : Bool) (n : ℕ+) (y p : ℤ),
      |airySpatialCoord ε y p| ≤ R → |airyHeightCoord ε r n y p| ≤ R →
      ∀ θ ∈ Icc (-deformCircleAngle) deformCircleAngle,
        ‖deformCircleWeight (deformWeight bar ε r n y p) θ‖ ≤
          Real.exp (-(r.val / 96) / (Real.sqrt ε.val) ^ 3) := by
  let B := Real.log 3 + |Real.log deformCircleRadius|
  have hB : 0 ≤ B := add_nonneg (Real.log_nonneg (by norm_num)) (abs_nonneg _)
  have hr := r.property
  filter_upwards [deform_mesh_tendsto.eventually_le_const (by norm_num : (0 : ℝ) < 1),
    (deform_mesh_tendsto.const_mul (2 * (R + 1) * B)).eventually_le_const
      (by simpa only [mul_zero] using div_pos hr (by norm_num : (0 : ℝ) < 96))] with
    ε hδ1 hsmall
  intro bar n y p hX hH θ hθ
  let δ := Real.sqrt ε.val
  let X := airySpatialCoord ε y p
  let H := airyHeightCoord ε r n y p
  let s : ℝ := if bar then -1 else 1
  let z := circleMap 1 deformCircleRadius θ
  have hd : 0 < δ := Real.sqrt_pos_of_pos ε.property
  obtain ⟨hplus, hminus⟩ := deformCircle_avoids_poles θ
  have hp : 1 + z ≠ 0 := fun h => hplus (eq_neg_of_add_eq_zero_right h)
  have hm : 1 - z ≠ 0 := sub_ne_zero.mpr hminus.symm
  have hw : deformWeight bar ε r n y p z ≠ 0 := by
    unfold deformWeight
    exact mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (zpow_ne_zero _ hp)) (zpow_ne_zero _ hm)
  have hlog :
      δ ^ 3 * Real.log ‖deformWeight bar ε r n y p z‖ =
      r.val * deformLeadingPhase z + (δ ^ 2 * H + δ ^ 3 * s) / 2 * deformLogDiff z -
        (δ * s * X + δ ^ 3 / 2) * deformLogSum z := by
    rw [deformWeight_log_decompose bar ε r n y p hp hm]
    change δ ^ 3 * (r.val / δ ^ 3 * deformLeadingPhase z +
      (H / δ + s) / 2 * deformLogDiff z - (s * X / δ ^ 2 + 1 / 2) * deformLogSum z) = _
    field_simp [hd.ne']
  have hlead := mul_le_mul_of_nonneg_left (deform_arc_leading_le hθ) hr.le
  obtain ⟨hlogd, hlogs⟩ := deform_arc_log_bounds hθ
  obtain ⟨hcoefd, hcoefs⟩ := deform_abs_arc_coefficients δ R H X s hd.le hδ1 hR hH hX
    (by cases bar <;> norm_num [s])
  have hlin : (δ ^ 2 * H + δ ^ 3 * s) / 2 * deformLogDiff z ≤ δ * (R + 1) * B := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul hcoefd hlogd (abs_nonneg _) (by positivity)
  have hquad : -(δ * s * X + δ ^ 3 / 2) * deformLogSum z ≤ δ * (R + 1) * B := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_neg]
    exact mul_le_mul hcoefs hlogs (abs_nonneg _) (by positivity)
  have hb : ‖deformWeight bar ε r n y p z‖ ≤ Real.exp (-(r.val / 96) / δ ^ 3) := by
    apply (Real.log_le_iff_le_exp (norm_pos_iff.mpr hw)).mp
    rw [le_div_iff₀ (pow_pos hd 3), mul_comm, hlog]
    linarith only [hlead, hlin, hquad, hsmall,
      show δ * (R + 1) * B + δ * (R + 1) * B = (2 * (R + 1) * B) * δ by ring]
  unfold deformCircleWeight
  rw [norm_mul, norm_mul, Complex.norm_I, mul_one, norm_circleMap_zero,
    abs_of_pos deformCircleRadius_pos]
  exact (mul_le_of_le_one_right (norm_nonneg _) deformCircleRadius_lt_one.le).trans hb

theorem deformFar_scaled_small (r : TASEP.Positive) (R τ : ℝ) (hR : 0 ≤ R) (hτ : 0 < τ) :
    ∀ᶠ ε in positiveAtZero, ∀ (bar : Bool) (n : ℕ+) (y p : ℤ),
      |airySpatialCoord ε y p| ≤ R → |airyHeightCoord ε r n y p| ≤ R →
      ‖(Real.sqrt ε.val : ℂ)⁻¹ *
        deformFarIntegral (deformWeight bar ε r n y p)‖ ≤ τ := by
  let c := r.val / 96
  let a := deformCircleAngle
  have hc : 0 < c := div_pos r.property (by norm_num)
  have hsmall : Tendsto (fun ε : TASEP.Positive => (Real.sqrt ε.val) ^ 2 * (2 * a / c))
      positiveAtZero (𝓝 0) := by
    simpa only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_mul] using
      (deform_mesh_tendsto.pow 2).mul_const (2 * a / c)
  filter_upwards [deform_arc_bound r R hR, hsmall.eventually_le_const hτ] with ε hε htol
  intro bar n y p hX hH
  let δ := Real.sqrt ε.val
  have hd : 0 < δ := Real.sqrt_pos_of_pos ε.property
  have he : Real.exp (-c / δ ^ 3) ≤ δ ^ 3 / c := by
    rw [neg_div, Real.exp_neg, ← show (c / δ ^ 3)⁻¹ = δ ^ 3 / c by rw [inv_div]]
    refine inv_anti₀ (div_pos hc (pow_pos hd 3)) ?_
    linarith only [Real.add_one_le_exp (c / δ ^ 3)]
  have hi : ‖deformFarIntegral (deformWeight bar ε r n y p)‖ ≤
      Real.exp (-c / δ ^ 3) * (2 * a) := by
    unfold deformFarIntegral
    rw [show 2 * a = |a - (-a)| by rw [abs_of_nonneg (by linarith [deformCircleAngle_pos])]; ring]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro θ hθ
    rw [uIoc_of_le (by linarith [deformCircleAngle_pos])] at hθ
    exact hε bar n y p hX hH θ ⟨hθ.1.le, hθ.2⟩
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]
  calc
    _ ≤ δ⁻¹ * (Real.exp (-c / δ ^ 3) * (2 * a)) :=
      mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hd.le)
    _ ≤ δ⁻¹ * ((δ ^ 3 / c) * (2 * a)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he
        (by linarith [deformCircleAngle_pos])) (inv_nonneg.mpr hd.le)
    _ = δ ^ 2 * (2 * a / c) := by field_simp [hd.ne', hc.ne']
    _ ≤ τ := htol

end KPZDirectedLandscape.KPZFixedPoint
