/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.Deform.LocalRay
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The leading real phase decreases cubically on each finite ray. Its
two perturbations are of quadratic and linear size in the Airy coordinate.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

/-- The difference of the logarithmic distances to `-1` and `1` in the deformed phase. -/
noncomputable def deformLogDiff (z : ℂ) : ℝ := Real.log ‖1 + z‖ - Real.log ‖1 - z‖
/-- The sum of the logarithmic distances to `-1` and `1` in the deformed phase. -/
noncomputable def deformLogSum (z : ℂ) : ℝ := Real.log ‖1 + z‖ + Real.log ‖1 - z‖
/-- The half log difference after subtracting the linear real part of the phase. -/
noncomputable def deformLeadingPhase (z : ℂ) : ℝ := deformLogDiff z / 2 - z.re

theorem deformWeight_log_decompose (bar : Bool) (ε r : TASEP.Positive) (n : ℕ+) (y p : ℤ)
    {z : ℂ} (hp : 1 + z ≠ 0) (hm : 1 - z ≠ 0) :
    let δ := Real.sqrt ε.val
    let s : ℝ := if bar then -1 else 1
    let X := airySpatialCoord ε y p
    let H := airyHeightCoord ε r n y p
    Real.log ‖deformWeight bar ε r n y p z‖ =
      r.val / δ ^ 3 * deformLeadingPhase z +
      (H / δ + s) / 2 * deformLogDiff z -
      (s * X / δ ^ 2 + 1 / 2) * deformLogSum z := by
  dsimp only
  let δ := Real.sqrt ε.val
  let s : ℝ := if bar then -1 else 1
  let A : ℝ := airyPlusExponent bar n y p
  let B : ℝ := airyMinusExponent bar n y p
  have hd : δ ≠ 0 := (Real.sqrt_pos_of_pos ε.property).ne'
  have hs : δ ^ 2 = ε.val := Real.sq_sqrt ε.property.le
  have hodd : A - B =
      r.val / δ ^ 3 + airyHeightCoord ε r n y p / δ + s := by
    have h := congrArg (fun k : ℤ => (k : ℝ)) (airy_exponents_sub bar n y p)
    push_cast at h
    change A - B = _ at h
    rw [h, airyHeightCoord, show Real.sqrt ε.val = δ by rfl, mul_div_cancel_left₀ _ hd,
      show δ ^ 3 = ε.val * δ by rw [pow_succ, hs]]
    cases bar <;> simp [s]
  have heven : A + B = -2 * (s * airySpatialCoord ε y p / δ ^ 2 + 1 / 2) := by
    rw [hs, airySpatialCoord]
    have h := congrArg (fun k : ℤ => (k : ℝ)) (airy_exponents_add bar n y p)
    push_cast at h
    change A + B = _ at h
    rw [h]
    cases bar <;> simp [s] <;> field_simp [ε.property.ne'] <;> ring
  rw [deformWeight_log_norm bar ε r n y p hp hm]
  change -(r.val / δ ^ 3) * z.re + A * Real.log ‖1 + z‖ + B * Real.log ‖1 - z‖ = _
  unfold deformLeadingPhase deformLogDiff deformLogSum
  rw [show A = ((A - B) + (A + B)) / 2 by ring,
    show B = ((A + B) - (A - B)) / 2 by ring]
  -- Use the sum and difference simultaneously.
  linear_combination
    (Real.log ‖1 + z‖ - Real.log ‖1 - z‖) / 2 * hodd +
    (Real.log ‖1 + z‖ + Real.log ‖1 - z‖) / 2 * heven

private theorem deform_ray_norms (upper : Bool) (t : ℝ) :
    let z := (t : ℂ) * deformRayDir upper
    z.re = t / 2 ∧ ‖1 + z‖ ^ 2 = 1 + t + t ^ 2 ∧ ‖1 - z‖ ^ 2 = 1 - t + t ^ 2 := by
  dsimp only
  have hr : ((t : ℂ) * deformRayDir upper).re = t / 2 := by
    cases upper <;> simp [deformRayDir] <;> ring
  have hi : ((t : ℂ) * deformRayDir upper).im ^ 2 = t ^ 2 * (3 / 4) := by
    cases upper <;> simp [deformRayDir] <;>
      nlinarith only [congrArg (fun q : ℝ => t ^ 2 * q) deformCircleRadius_sq]
  refine ⟨hr, ?_, ?_⟩
  · rw [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im, zero_add, hr]
    nlinarith only [hi]
  · rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, zero_sub, mul_neg, neg_mul, neg_neg, hr]
    nlinarith only [hi]

private theorem deform_log_norm_sq {z : ℂ} (a : ℝ) (h : ‖z‖ ^ 2 = a) :
    Real.log ‖z‖ = Real.log a / 2 := by
  rw [← h, Real.log_pow]
  ring

private noncomputable def deformRayLeading (t : ℝ) : ℝ :=
  (Real.log (1 + t + t ^ 2) - Real.log (1 - t + t ^ 2)) / 4 - t / 2

private theorem deformRayLeading_deriv {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 2)) :
    HasDerivAt (fun t => deformRayLeading t + t ^ 3 / 6)
      (-(2 * t ^ 2 + t ^ 4) / (2 * (1 + t + t ^ 2) * (1 - t + t ^ 2)) + t ^ 2 / 2) t := by
  have ha : 0 < 1 + t + t ^ 2 := by have := ht.1; positivity
  have hb : 0 < 1 - t + t ^ 2 := by nlinarith only [ht.2, sq_nonneg t]
  have hi := hasDerivAt_id t
  have hq := hi.pow 2
  have hp := ((hi.const_add 1).add hq).log ha.ne'
  have hm := ((hi.const_sub 1).add hq).log hb.ne'
  have h := (((hp.sub hm).div_const 4).sub (hi.div_const 2)).add ((hi.pow 3).div_const 6)
  convert h using 1
  · rfl
  · simp only [id_eq, Pi.add_apply, Pi.pow_apply]
    norm_num
    field_simp [ha.ne', hb.ne']
    ring

theorem deformRayLeading_bound (upper : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 2)) :
    deformLeadingPhase ((t : ℂ) * deformRayDir upper) ≤ -t ^ 3 / 6 := by
  obtain ⟨hr, hp, hm⟩ := deform_ray_norms upper t
  rw [deformLeadingPhase, deformLogDiff, hr, deform_log_norm_sq _ hp, deform_log_norm_sq _ hm]
  let g : ℝ → ℝ := fun t => deformRayLeading t + t ^ 3 / 6
  let D := Icc (0 : ℝ) (1 / 2)
  have hsub : interior D ⊆ D := interior_subset
  have hcontinuous : ContinuousOn g D := fun q hq =>
    (deformRayLeading_deriv hq).continuousAt.continuousWithinAt
  have hanti : AntitoneOn g D := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hcontinuous
    · exact fun q hq => (deformRayLeading_deriv (hsub hq)).differentiableAt.differentiableWithinAt
    · intro q hq
      have hqD := hsub hq
      rw [(deformRayLeading_deriv hqD).deriv]
      have hq2 : q ^ 2 ≤ 1 / 4 := by
        convert pow_le_pow_left₀ hqD.1 hqD.2 2 using 1
        norm_num
      have hq4 : q ^ 4 ≤ 1 / 16 := by
        have h := pow_le_pow_left₀ (sq_nonneg q) hq2 2
        nlinarith only [h]
      have hd : 0 < 2 * (1 + q + q ^ 2) * (1 - q + q ^ 2) := by
        rw [show 2 * (1 + q + q ^ 2) * (1 - q + q ^ 2) = 2 * (1 + q ^ 2 + q ^ 4) by ring]
        positivity
      have hdle : 2 * (1 + q + q ^ 2) * (1 - q + q ^ 2) ≤ 4 := by
        nlinarith only [hq2, hq4]
      rw [neg_div, neg_add_eq_sub, sub_nonpos, le_div_iff₀ hd]
      nlinarith only [mul_le_mul_of_nonneg_left hdle (show 0 ≤ q ^ 2 / 2 by positivity),
        show 0 ≤ q ^ 4 by positivity]
  have hg := hanti (show (0 : ℝ) ∈ D from ⟨le_rfl, by norm_num⟩) ht ht.1
  dsimp [g, deformRayLeading] at hg
  linarith only [hg]

private theorem deformRay_log_bounds (upper : Bool) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) (1 / 2)) :
    |deformLogDiff ((t : ℂ) * deformRayDir upper)| ≤ 2 * t ∧
    |deformLogSum ((t : ℂ) * deformRayDir upper)| ≤ t ^ 2 := by
  obtain ⟨_, hp, hm⟩ := deform_ray_norms upper t
  have ht2 : t ^ 2 ≤ t / 2 := by
    nlinarith only [mul_le_mul_of_nonneg_left ht.2 ht.1]
  have ha : 1 ≤ 1 + t + t ^ 2 := by linarith only [ht.1, sq_nonneg t]
  have hb : 1 / 2 ≤ 1 - t + t ^ 2 := by linarith only [ht.2, sq_nonneg t]
  have hb₁ : 1 - t + t ^ 2 ≤ 1 := by linarith only [ht2, ht.1]
  have hb₀ : 0 < 1 - t + t ^ 2 := by linarith only [hb]
  have hbneg := Real.log_nonpos hb₀.le hb₁
  have hanon := Real.log_nonneg ha
  have halog := Real.log_le_sub_one_of_pos (show 0 < 1 + t + t ^ 2 by linarith only [ha])
  have hblog : -(Real.log (1 - t + t ^ 2)) ≤ 2 * t := by
    have hi := Real.log_le_sub_one_of_pos (inv_pos.mpr hb₀)
    rw [Real.log_inv] at hi
    refine hi.trans ?_
    rw [inv_eq_one_div, sub_le_iff_le_add, div_le_iff₀ hb₀]
    nlinarith only [mul_le_mul_of_nonneg_left ht.2 ht.1,
      show 0 ≤ t ^ 3 by have := ht.1; positivity]
  constructor
  · rw [deformLogDiff, deform_log_norm_sq _ hp, deform_log_norm_sq _ hm,
      abs_of_nonneg (by linarith only [hanon, hbneg])]
    linarith only [halog, hblog, ht2, ht.1]
  · rw [deformLogSum, deform_log_norm_sq _ hp, deform_log_norm_sq _ hm,
      ← add_div, ← Real.log_mul (by linarith only [ha]) hb₀.ne',
      show (1 + t + t ^ 2) * (1 - t + t ^ 2) = 1 + t ^ 2 + t ^ 4 by ring,
      abs_of_nonneg (div_nonneg (Real.log_nonneg
        (by nlinarith only [sq_nonneg t, show 0 ≤ t ^ 4 by positivity])) (by norm_num))]
    have hi := Real.log_le_sub_one_of_pos
      (show 0 < 1 + t ^ 2 + t ^ 4 by positivity)
    have ht4 : t ^ 4 ≤ t ^ 2 := by
      have h₁ : t ≤ 1 := ht.2.trans (by norm_num)
      have := mul_le_mul_of_nonneg_right (pow_le_one₀ (n := 2) ht.1 h₁) (sq_nonneg t)
      nlinarith only [this]
    linarith only [hi, ht4]

/-- A common majorant for the discrete and limiting weights on the outward rays. -/
noncomputable def deformRayMajorant (r : TASEP.Positive) (R u : ℝ) : ℝ :=
  Real.exp (-(r.val / 6) * u ^ 3 + (R + 1) * (u ^ 2 + u))

theorem deformRay_discrete_bound (r : TASEP.Positive) (R : ℝ) (hR : 0 ≤ R) :
    ∀ᶠ ε in positiveAtZero, ∀ (bar upper : Bool) (n : ℕ+) (y p : ℤ) (u : ℝ),
      |airySpatialCoord ε y p| ≤ R → |airyHeightCoord ε r n y p| ≤ R →
      u ∈ Icc 0 (deformRayCutoff ε) →
      ‖discreteAiryWeight bar ε r n y p ((u : ℂ) * deformRayDir upper)‖ ≤
        deformRayMajorant r R u := by
  filter_upwards [deform_mesh_tendsto.eventually_le_const (by norm_num : (0 : ℝ) < 1)] with ε hδ1
  intro bar upper n y p u hX hH hu
  let δ := Real.sqrt ε.val
  let s : ℝ := if bar then -1 else 1
  let z := ((δ * u : ℝ) : ℂ) * deformRayDir upper
  have hd : 0 < δ := Real.sqrt_pos_of_pos ε.property
  have hunit : |s| = 1 := by cases bar <;> norm_num [s]
  have ht : δ * u ∈ Icc (0 : ℝ) (1 / 2) :=
    ⟨mul_nonneg hd.le hu.1, by
      have hh := (le_div_iff₀ hd).mp hu.2
      simpa only [mul_comm] using hh⟩
  have hn : ‖z‖ ≤ 1 / 2 := by
    rw [show ‖z‖ = δ * u by
      simp only [z, norm_mul, deformRayDir_norm, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hd, abs_of_nonneg hu.1]]
    exact ht.2
  have hp : 1 + z ≠ 0 := by
    intro he
    have hz : z = -1 := eq_neg_of_add_eq_zero_right he
    norm_num [hz] at hn
  have hm : 1 - z ≠ 0 := by
    intro he
    have hz : z = 1 := (sub_eq_zero.mp he).symm
    norm_num [hz] at hn
  have hw : deformWeight bar ε r n y p z ≠ 0 := by
    unfold deformWeight
    exact mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (zpow_ne_zero _ hp)) (zpow_ne_zero _ hm)
  rw [← show deformWeight bar ε r n y p z =
      discreteAiryWeight bar ε r n y p ((u : ℂ) * deformRayDir upper) by
    rw [show z = (δ : ℂ) * ((u : ℂ) * deformRayDir upper) by simp [z, mul_assoc],
      deformWeight_scaled]]
  apply (Real.log_le_iff_le_exp (norm_pos_iff.mpr hw)).mp
  rw [deformWeight_log_decompose bar ε r n y p hp hm]
  change r.val / δ ^ 3 * deformLeadingPhase z +
      (airyHeightCoord ε r n y p / δ + s) / 2 * deformLogDiff z -
      (s * airySpatialCoord ε y p / δ ^ 2 + 1 / 2) * deformLogSum z ≤ _
  obtain ⟨hdo, hsu⟩ := deformRay_log_bounds upper ht
  have hlead : r.val / δ ^ 3 * deformLeadingPhase z ≤ -(r.val / 6) * u ^ 3 := by
    refine (mul_le_mul_of_nonneg_left (deformRayLeading_bound upper ht)
      (div_nonneg r.property.le (by positivity))).trans_eq ?_
    field_simp [hd.ne']
  have hlin : (airyHeightCoord ε r n y p / δ + s) / 2 * deformLogDiff z ≤ (R + 1) * u := by
    have hcoef : |(airyHeightCoord ε r n y p / δ + s) / 2| ≤ (R / δ + 1) / 2 := by
      rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      refine (abs_add_le _ _).trans ?_
      rw [abs_div, abs_of_pos hd, hunit]
      exact add_le_add (div_le_div_of_nonneg_right hH hd.le) le_rfl
    calc
      _ ≤ |(airyHeightCoord ε r n y p / δ + s) / 2| * |deformLogDiff z| := by
        rw [← abs_mul]
        exact le_abs_self _
      _ ≤ ((R / δ + 1) / 2) * (2 * (δ * u)) :=
        mul_le_mul hcoef hdo (abs_nonneg _) (by positivity)
      _ = (R + δ) * u := by field_simp [hd.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right (add_le_add le_rfl hδ1) hu.1
  have hquad : -(s * airySpatialCoord ε y p / δ ^ 2 + 1 / 2) * deformLogSum z ≤
      (R + 1) * u ^ 2 := by
    have hcoef : |s * airySpatialCoord ε y p / δ ^ 2 + 1 / 2| ≤ R / δ ^ 2 + 1 / 2 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_div, abs_mul, hunit, one_mul, abs_of_nonneg (sq_nonneg δ),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact add_le_add (div_le_div_of_nonneg_right hX (sq_nonneg δ)) le_rfl
    calc
      _ ≤ |s * airySpatialCoord ε y p / δ ^ 2 + 1 / 2| * |deformLogSum z| := by
        rw [← abs_neg (s * airySpatialCoord ε y p / δ ^ 2 + 1 / 2), ← abs_mul]
        exact le_abs_self _
      _ ≤ (R / δ ^ 2 + 1 / 2) * (δ * u) ^ 2 :=
        mul_le_mul hcoef hsu (abs_nonneg _) (by positivity)
      _ = (R + δ ^ 2 / 2) * u ^ 2 := by field_simp [hd.ne']
      _ ≤ _ := by
        have := pow_le_one₀ (n := 2) hd.le hδ1
        exact mul_le_mul_of_nonneg_right (by linarith only [this]) (sq_nonneg u)
  linarith only [hlead, hlin, hquad,
    show (R + 1) * (u ^ 2 + u) = (R + 1) * u ^ 2 + (R + 1) * u by ring]

end KPZDirectedLandscape.KPZFixedPoint
