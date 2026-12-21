/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Airy.Rays.RayGeometry
public import LeanPool.KPZDirectedLandscape.Airy.Vertical.Ai
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Deformation from the rays to the unit vertical line

At each pair of imaginary heights, a primitive on a disk compares the two
truncated rays joined by horizontal segments to the unit vertical line.
Cubic damping makes the horizontal contributions vanish (DLMF §9.5(ii),
MQR, Acta edition, footnote 17).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace KPZDirectedLandscape.Airy

private noncomputable def rayContourDensity (x : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (z ^ 3 / 3 - (x : ℂ) * z) / (2 * (Real.pi : ℂ) * Complex.I)

private noncomputable def rayAffine (c d : ℂ) (t : ℝ) : ℂ := c + (t : ℂ) * d

private theorem ray_affine_continuous (c d : ℂ) : Continuous (rayAffine c d) := by
  unfold rayAffine
  fun_prop

private theorem ray_affine_integral (x a b : ℝ) (c d : ℂ) {F : ℂ → ℂ}
    (hF : ∀ t ∈ uIcc a b, HasDerivAt F (rayContourDensity x (rayAffine c d t))
      (rayAffine c d t)) :
    (∫ t in a..b, rayContourDensity x (rayAffine c d t) * d) =
      F (rayAffine c d b) - F (rayAffine c d a) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro t ht
    have hId : HasDerivAt (fun v : ℝ ↦ (v : ℂ)) 1 t :=
      (hasDerivAt_id t).ofReal_comp
    have ha : HasDerivAt (rayAffine c d) d t := by
      change HasDerivAt (fun v : ℝ ↦ c + (v : ℂ) * d) d t
      simpa only [one_mul] using (hId.mul_const d).const_add c
    simpa only [Function.comp_def, smul_eq_mul, mul_comm d] using (hF t ht).scomp t ha
  · apply Continuous.intervalIntegrable
    unfold rayContourDensity rayAffine
    fun_prop

private noncomputable def rayHorizontal (x t : ℝ) (q : ℝ) : ℂ :=
  rayContourDensity x ((q : ℂ) + (t : ℂ) * Complex.I)

private noncomputable def rayRight (R : ℝ) : ℝ := R / Real.sqrt 3

private noncomputable def rayCut (R : ℝ) : ℝ := 2 * rayRight R

private theorem ray_sqrt_three_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)

private theorem ray_right_nonneg {R : ℝ} (hR : 0 ≤ R) : 0 ≤ rayRight R :=
  div_nonneg hR ray_sqrt_three_pos.le

private theorem ray_cut_nonneg {R : ℝ} (hR : 0 ≤ R) : 0 ≤ rayCut R :=
  mul_nonneg (by norm_num) (ray_right_nonneg hR)

private theorem ray_height (R : ℝ) : Real.sqrt 3 / 2 * rayCut R = R := by
  unfold rayCut rayRight
  field_simp [ray_sqrt_three_pos.ne']

private theorem ray_upper_endpoint {R : ℝ} (hR : 0 ≤ R) :
    airyRay (rayCut R) = (rayRight R : ℂ) + (R : ℂ) * Complex.I := by
  rw [airyRay, abs_of_nonneg (ray_cut_nonneg hR), ray_height,
    show rayCut R / 2 = rayRight R by unfold rayCut; ring]
  ring

private theorem ray_lower_endpoint {R : ℝ} (hR : 0 ≤ R) :
    airyRay (-rayCut R) = (rayRight R : ℂ) + ((-R : ℝ) : ℂ) * Complex.I := by
  rw [airyRay, abs_neg, abs_of_nonneg (ray_cut_nonneg hR), mul_neg, ray_height,
    show rayCut R / 2 = rayRight R by unfold rayCut; ring]
  ring

private theorem ray_integrand_affine_pos (x : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    airyRayIntegrand x u =
      rayContourDensity x (rayAffine 0 (airyRayTangent 0) u) * airyRayTangent 0 := by
  rw [airyRayIntegrand, rayContourDensity, rayAffine, airy_ray_of_nonneg hu,
    airy_ray_tangent_of_nonneg hu, airy_ray_tangent_of_nonneg le_rfl, zero_add]
  rw [mul_comm (u : ℂ), div_mul_eq_mul_div]

private theorem ray_integrand_affine_neg (x : ℝ) {u : ℝ} (hu : u < 0) :
    airyRayIntegrand x u =
      rayContourDensity x (rayAffine 0 (airyRayTangent (-1)) u) * airyRayTangent (-1) := by
  rw [airyRayIntegrand, rayContourDensity, rayAffine, airy_ray_of_nonpos hu.le,
    airy_ray_tangent_of_neg hu, airy_ray_tangent_of_neg (by norm_num : (-1 : ℝ) < 0),
    zero_add]
  rw [mul_comm (u : ℂ), div_mul_eq_mul_div]

private theorem ray_unit_density (x t : ℝ) :
    rayContourDensity x (rayAffine 1 Complex.I t) * Complex.I =
      airyVerticalIntegrand ⟨1, zero_lt_one⟩ x t := by
  unfold rayContourDensity airyVerticalIntegrand rayAffine
  rw [div_mul_eq_mul_div, mul_div_mul_right _ _ Complex.I_ne_zero]
  rfl

private theorem ray_finite_identity (x R : ℝ) (hR : 0 ≤ R) :
    (∫ t in -rayCut R..rayCut R, airyRayIntegrand x t) =
      (∫ t in -R..R, airyVerticalIntegrand ⟨1, zero_lt_one⟩ x t) +
      (∫ t in 1..rayRight R, rayHorizontal x R t) -
      (∫ t in 1..rayRight R, rayHorizontal x (-R) t) := by
  let S := rayCut R
  let q := rayRight R
  let dLower := airyRayTangent (-1)
  let dUpper := airyRayTangent 0
  let cLower : ℂ := ((-R : ℝ) : ℂ) * Complex.I
  let cUpper : ℂ := (R : ℂ) * Complex.I
  have hS : 0 ≤ S := ray_cut_nonneg hR
  let lower := rayAffine 0 dLower '' uIcc (-S) 0
  let upper := rayAffine 0 dUpper '' uIcc 0 S
  let bottom := rayAffine cLower 1 '' uIcc 1 q
  let top := rayAffine cUpper 1 '' uIcc 1 q
  let unit := rayAffine 1 Complex.I '' uIcc (-R) R
  have hc (c d : ℂ) (a b : ℝ) : IsCompact (rayAffine c d '' uIcc a b) :=
    isCompact_uIcc.image (ray_affine_continuous c d)
  let K := lower ∪ upper ∪ bottom ∪ top ∪ unit
  have hK : IsCompact K :=
    ((((hc 0 dLower (-S) 0).union (hc 0 dUpper 0 S)).union (hc cLower 1 1 q)).union
      (hc cUpper 1 1 q)).union (hc 1 Complex.I (-R) R)
  obtain ⟨r, hr⟩ := hK.isBounded.subset_ball (0 : ℂ)
  have hd : Differentiable ℂ (rayContourDensity x) := by
    unfold rayContourDensity
    fun_prop
  obtain ⟨F, hF⟩ := (hd.differentiableOn :
    DifferentiableOn ℂ (rayContourDensity x) (Metric.ball 0 r)).isExactOn_ball
  have hpath (c d : ℂ) (a b : ℝ) (hs : rayAffine c d '' uIcc a b ⊆ K) :
      (∫ t in a..b, rayContourDensity x (rayAffine c d t) * d) =
        F (rayAffine c d b) - F (rayAffine c d a) :=
    ray_affine_integral x a b c d (fun t ht ↦ hF _ (hr (hs (mem_image_of_mem _ ht))))
  have hl := hpath 0 dLower (-S) 0 (fun _ hz ↦ Or.inl (Or.inl (Or.inl (Or.inl hz))))
  have hu := hpath 0 dUpper 0 S (fun _ hz ↦ Or.inl (Or.inl (Or.inl (Or.inr hz))))
  have hb := hpath cLower 1 1 q (fun _ hz ↦ Or.inl (Or.inl (Or.inr hz)))
  have ht := hpath cUpper 1 1 q (fun _ hz ↦ Or.inl (Or.inr hz))
  have hv := hpath 1 Complex.I (-R) R (fun _ hz ↦ Or.inr hz)
  have hl' : (∫ t in -S..0, airyRayIntegrand x t) = F 0 - F ((q : ℂ) + cLower) := by
    have hend : rayAffine 0 dLower (-S) = (q : ℂ) + cLower := by
      change rayAffine 0 (airyRayTangent (-1)) (-S) = (q : ℂ) + cLower
      rw [← ray_lower_endpoint hR, airy_ray_of_nonpos (neg_nonpos.mpr hS), rayAffine,
        zero_add, airy_ray_tangent_of_neg (by norm_num : (-1 : ℝ) < 0), mul_comm]
    have hzero : rayAffine 0 dLower 0 = 0 := by simp [rayAffine]
    rw [hend, hzero] at hl
    refine _root_.trans ?_ hl
    apply intervalIntegral.integral_congr_Ioo_of_le (neg_nonpos.mpr hS)
    exact fun _ ht' ↦ ray_integrand_affine_neg x ht'.2
  have hu' : (∫ t in 0..S, airyRayIntegrand x t) = F ((q : ℂ) + cUpper) - F 0 := by
    have hend : rayAffine 0 dUpper S = (q : ℂ) + cUpper := by
      change rayAffine 0 (airyRayTangent 0) S = (q : ℂ) + cUpper
      rw [← ray_upper_endpoint hR, airy_ray_of_nonneg hS, rayAffine, zero_add,
        airy_ray_tangent_of_nonneg le_rfl, mul_comm]
    have hzero : rayAffine 0 dUpper 0 = 0 := by simp [rayAffine]
    rw [hend, hzero] at hu
    refine _root_.trans ?_ hu
    apply intervalIntegral.integral_congr_Ioo_of_le hS
    exact fun _ ht' ↦ ray_integrand_affine_pos x ht'.1.le
  have hhor (t : ℝ)
      (h : (∫ v in 1..q, rayContourDensity x
        (rayAffine ((t : ℂ) * Complex.I) 1 v) * 1) =
        F (rayAffine ((t : ℂ) * Complex.I) 1 q) -
          F (rayAffine ((t : ℂ) * Complex.I) 1 1)) :
      (∫ v in 1..q, rayHorizontal x t v) =
        F ((q : ℂ) + (t : ℂ) * Complex.I) - F (1 + (t : ℂ) * Complex.I) := by
    simpa only [rayAffine, mul_one, add_comm ((t : ℂ) * Complex.I),
      rayHorizontal, Complex.ofReal_one] using h
  have hi := integrable_airyRayIntegrand x
  have hv' : (∫ t in -R..R, airyVerticalIntegrand ⟨1, zero_lt_one⟩ x t) =
      F (1 + cUpper) - F (1 + cLower) := by
    simp only [ray_unit_density] at hv
    change _ = F (1 + (R : ℂ) * Complex.I) - F (1 + ((-R : ℝ) : ℂ) * Complex.I)
    simpa only [rayAffine] using hv
  change (∫ t in -S..S, airyRayIntegrand x t) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hi.intervalIntegrable (a := -S) (b := 0)) (hi.intervalIntegrable (a := 0) (b := S)), hl', hu',
      hv']
  rw [hhor R ht, hhor (-R) hb]
  change F 0 - F ((q : ℂ) + cLower) + (F ((q : ℂ) + cUpper) - F 0) =
    F (1 + cUpper) - F (1 + cLower) + (F ((q : ℂ) + cUpper) - F (1 + cUpper)) -
      (F ((q : ℂ) + cLower) - F (1 + cLower))
  abel

private theorem ray_horizontal_exponent_bound (x R q : ℝ) (hR : 1 ≤ R)
    (hx : 3 * |x| ≤ R) (hq : 1 ≤ q) (hqr : q ≤ rayRight R) :
    q ^ 3 / 3 - q * x - q * R ^ 2 ≤ -(1 / 2) * R := by
  have hr0 : 0 ≤ R := by linarith
  have hq0 : 0 ≤ q := by linarith
  have hs : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hmul : q * Real.sqrt 3 ≤ R := (le_div_iff₀ ray_sqrt_three_pos).mp hqr
  have hsq := pow_le_pow_left₀ (mul_nonneg hq0 ray_sqrt_three_pos.le) hmul 2
  rw [mul_pow, hs] at hsq
  have hcub := mul_le_mul_of_nonneg_left hsq hq0
  have hneg : q ^ 3 / 3 - q * R ^ 2 ≤ -(8 / 9) * (q * R ^ 2) := by
    nlinarith only [hcub]
  have hrsq : R ≤ R ^ 2 := by nlinarith only [mul_nonneg hr0 (sub_nonneg.mpr hR)]
  have hlin := mul_le_mul_of_nonneg_left (hx.trans hrsq) hq0
  have hspec := mul_le_mul_of_nonneg_left (neg_le_abs x) hq0
  have hqR : R ≤ q * R ^ 2 := hrsq.trans (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hq (sq_nonneg R))
  linarith [mul_nonneg hq0 (sq_nonneg R)]

private theorem ray_horizontal_norm_le (x R t : ℝ) (hR : 1 ≤ R)
    (hx : 3 * |x| ≤ R) (hq : 1 ≤ rayRight R) (ht : t ^ 2 = R ^ 2) :
    ‖∫ v : ℝ in 1..rayRight R, rayHorizontal x t v‖ ≤
      Real.exp (-(1 / 2) * R) / (2 * Real.pi) * R := by
  have hbound : ‖∫ v : ℝ in 1..rayRight R, rayHorizontal x t v‖ ≤
      Real.exp (-(1 / 2) * R) / (2 * Real.pi) * |rayRight R - 1| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro q hq'
    rw [uIoc_of_le hq] at hq'
    unfold rayHorizontal rayContourDensity
    rw [norm_div, Complex.norm_exp, airy_vertical_exponent_re, ht,
      norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_two, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    exact div_le_div_of_nonneg_right
      (Real.exp_le_exp.mpr (ray_horizontal_exponent_bound x R q hR hx hq'.1.le hq'.2))
      Real.two_pi_pos.le
  have hs : 1 ≤ Real.sqrt 3 := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    nlinarith only [this, Real.sqrt_nonneg (3 : ℝ)]
  have hr0 : 0 ≤ R := by linarith
  have hwidth : |rayRight R - 1| ≤ R := by
    have hh : rayRight R ≤ R := div_le_self hr0 hs
    rw [abs_of_nonneg (sub_nonneg.mpr hq)]
    linarith
  exact hbound.trans (mul_le_mul_of_nonneg_left hwidth (by positivity))

private theorem ray_horizontal_tendsto (x : ℝ) (t : ℝ → ℝ)
    (ht : ∀ R, (t R) ^ 2 = R ^ 2) :
    Tendsto (fun R : ℝ ↦ ∫ v in 1..rayRight R, rayHorizontal x (t R) v) atTop (𝓝 0) := by
  have hdecay : Tendsto (fun R : ℝ ↦ R * Real.exp (-(1 / 2) * R)) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (1 / 2) (by norm_num)
  have hlim : Tendsto (fun R : ℝ ↦ Real.exp (-(1 / 2) * R) / (2 * Real.pi) * R)
      atTop (𝓝 0) := by
    convert hdecay.div_const (2 * Real.pi) using 1
    · ext R
      ring
    · simp
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (3 * |x|),
    eventually_ge_atTop (Real.sqrt 3)] with R hR hx hr
  have hq : 1 ≤ rayRight R := (le_div_iff₀ ray_sqrt_three_pos).mpr (by simpa using hr)
  exact ray_horizontal_norm_le x R (t R) hR hx hq (ht R)

/-- The normalized upward Airy ray integral equals the vertical definition of Ai. -/
theorem airyAi_ray_integral (x : ℝ) :
    (∫ u : ℝ, Complex.exp (airyRay u ^ 3 / 3 - (x : ℂ) * airyRay u) * airyRayTangent u /
      (2 * (Real.pi : ℂ) * Complex.I)) = (airyAi x : ℂ) := by
  have hS : Tendsto rayCut atTop atTop := by
    unfold rayCut rayRight
    exact (Tendsto.atTop_div_const ray_sqrt_three_pos tendsto_id).const_mul_atTop (by norm_num)
  have hray := intervalIntegral_tendsto_integral (integrable_airyRayIntegrand x)
    (tendsto_neg_atTop_atBot.comp hS) hS
  have hunit := intervalIntegral_tendsto_integral
    (integrable_airyVerticalIntegrand ⟨1, zero_lt_one⟩ x) tendsto_neg_atTop_atBot tendsto_id
  have htop := ray_horizontal_tendsto x id (fun _ ↦ rfl)
  have hbottom := ray_horizontal_tendsto x (fun R ↦ -R) neg_sq
  have hsum := (hunit.add htop).sub hbottom
  have hlim := hsum.congr' (f₂ := fun R : ℝ ↦ ∫ t in -rayCut R..rayCut R, airyRayIntegrand x t) (by
    filter_upwards [eventually_ge_atTop (Real.sqrt 3)] with R hR
    exact (ray_finite_identity x R (ray_sqrt_three_pos.le.trans hR)).symm)
  rw [← airyAi_vertical ⟨1, zero_lt_one⟩]
  change (∫ t, airyRayIntegrand x t) = _
  simpa only [add_zero, sub_zero] using tendsto_nhds_unique hray hlim

end KPZDirectedLandscape.Airy
