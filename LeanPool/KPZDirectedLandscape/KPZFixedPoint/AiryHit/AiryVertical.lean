/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.AiryHit.AiryMajorant
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Displacement of the MQR Airy contour

An entire primitive compares two truncated rays with the vertical segment
and two horizontal connectors. On each connector the endpoint at the
fixed vertical line controls the real exponent for large cutoffs.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

private theorem mqrContour_affine_integral
    {F g : ℂ → ℂ} (hF : ∀ w, HasDerivAt F (g w) w)
    (hg : Continuous g) (a b : ℂ) (s t : ℝ) :
    (∫ u in s..t, g (a + (u : ℂ) * b) * b) =
      F (a + (t : ℂ) * b) - F (a + (s : ℂ) * b) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro u _
    have hline := ((hasDerivAt_id (u : ℂ)).mul_const b).const_add a
    have hh := (hF (a + (u : ℂ) * b)).comp (u : ℂ) hline
    simpa only [Function.comp_def, one_mul, id_eq] using! hh.comp_ofReal
  · have hc : Continuous (fun u : ℝ => g (a + (u : ℂ) * b) * b) := by fun_prop
    exact hc.intervalIntegrable s t

private theorem mqrContour_ray_integral
    (r : TASEP.Positive) (x z v : ℝ) {F : ℂ → ℂ}
    (hF : ∀ w, HasDerivAt F (mqrContour r x z v w) w)
    {R : ℝ} (hR : 0 ≤ R) :
    (∫ u in -R..R, airyIntegrand r x z v u) = F (airyRay R) - F (airyRay (-R)) := by
  let bNeg : ℂ := -(1 : ℂ) / 2 + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I
  let bPos : ℂ := (1 : ℂ) / 2 + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I
  have hn {u : ℝ} (hu : u ≤ 0) : airyRay u = (u : ℂ) * bNeg := by
    unfold airyRay bNeg
    rw [abs_of_nonpos hu]
    push_cast
    ring
  have hp {u : ℝ} (hu : 0 ≤ u) : airyRay u = (u : ℂ) * bPos := by
    unfold airyRay bPos
    rw [abs_of_nonneg hu]
    push_cast
    ring
  have hg : Continuous (mqrContour r x z v) := by unfold mqrContour; fun_prop
  have hi := integrable_mqr_airyIntegrand r x z v
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hi.intervalIntegrable (a := -R) (b := 0)) (hi.intervalIntegrable (a := 0) (b := R))]
  have heNeg : (∫ u in -R..0, airyIntegrand r x z v u) =
      ∫ u in -R..0, mqrContour r x z v (0 + (u : ℂ) * bNeg) * bNeg := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [(volume : Measure ℝ).ae_ne (0 : ℝ)] with u hne hu
    rw [uIoc_of_le (neg_nonpos.mpr hR)] at hu
    have hu' := lt_of_le_of_ne hu.2 hne
    rw [mqrAiryIntegrand_eq_contour, hn hu.2]
    simp [airyRayTangent, hu', bNeg, mul_comm Complex.I]
  have hePos : (∫ u in 0..R, airyIntegrand r x z v u) =
      ∫ u in 0..R, mqrContour r x z v (0 + (u : ℂ) * bPos) * bPos := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hR] at hu
    rw [mqrAiryIntegrand_eq_contour, hp hu.1]
    simp [airyRayTangent, not_lt.mpr hu.1, bPos, mul_comm Complex.I, one_div]
  rw [heNeg, hePos, mqrContour_affine_integral hF hg, mqrContour_affine_integral hF hg,
    hn (neg_nonpos.mpr hR), hp hR]
  push_cast
  simp only [zero_add, zero_mul]
  abel

private noncomputable def mqrHorizontal (r : TASEP.Positive) (x z v d R t : ℝ) : ℂ :=
  ∫ q in d..R / 2, mqrContour r x z v ((q : ℂ) + (t : ℂ) * Complex.I)

private theorem mqrContour_compare_cutoffs
    (r : TASEP.Positive) (x z v d : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    (∫ u in -R..R, airyIntegrand r x z v u) -
      (∫ u in -(Real.sqrt 3 / 2 * R)..(Real.sqrt 3 / 2 * R),
        mqrVerticalIntegrand r x z v d u) =
      mqrHorizontal r x z v d R (Real.sqrt 3 / 2 * R) -
        mqrHorizontal r x z v d R (-(Real.sqrt 3 / 2 * R)) := by
  have hg : Differentiable ℂ (mqrContour r x z v) := by unfold mqrContour; fun_prop
  obtain ⟨F, hF⟩ := hg.isExactOn_univ
  have hF' : ∀ w, HasDerivAt F (mqrContour r x z v w) w := fun w => hF w (mem_univ w)
  rw [mqrContour_ray_integral r x z v hF' hR]
  have hhor (t : ℝ) : mqrHorizontal r x z v d R t =
      F (((R / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) -
        F ((d : ℂ) + (t : ℂ) * Complex.I) := by
    simpa only [mqrHorizontal, mul_one, add_comm ((t : ℂ) * Complex.I)] using
      mqrContour_affine_integral hF' hg.continuous ((t : ℂ) * Complex.I) 1 d (R / 2)
  simp only [mqrVerticalIntegrand, hhor]
  rw [mqrContour_affine_integral hF' hg.continuous]
  simp only [airyRay, abs_of_nonneg hR, abs_neg, mul_neg, Complex.ofReal_neg]
  simp only [mul_comm Complex.I, neg_mul]
  abel

private theorem mqrHorizontal_exponent_le
    (r : TASEP.Positive) (x z v d R q : ℝ)
    (hd : 0 < d) (hR : 1 ≤ R) (hq : d ≤ q) (hqR : q ≤ R / 2)
    (hlarge : 2 * (|x| + |z - v|) / r.val ≤ R) :
    let t := Real.sqrt 3 / 2 * R
    r.val * q ^ 3 / 3 + x * q ^ 2 + (z - v) * q - (r.val * q + x) * t ^ 2 ≤
      r.val * d ^ 3 / 3 + x * d ^ 2 + (z - v) * d - (r.val * d + x) * t ^ 2 := by
  have hr := r.property
  have hdR := hq.trans hqR
  have hq₀ := hd.le.trans hq
  have hs : (Real.sqrt 3 / 2 * R) ^ 2 = 3 / 4 * R ^ 2 := by
    rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have hq₂ := pow_le_pow_left₀ hq₀ hqR 2
  have hd₂ := pow_le_pow_left₀ hd.le hdR 2
  have hdq := mul_le_mul hqR hdR hd.le (by positivity : 0 ≤ R / 2)
  have hcub := mul_le_mul_of_nonneg_left (add_le_add (add_le_add hq₂ hdq) hd₂)
    (div_nonneg hr.le (by norm_num : (0 : ℝ) ≤ 3))
  have hx : x * (q + d) ≤ |x| * R := calc
    _ ≤ |x| * (q + d) := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have hl := mul_le_mul_of_nonneg_right ((div_le_iff₀ hr).mp hlarge)
    (show 0 ≤ R by linarith)
  have hz := mul_le_mul_of_nonneg_left hR (abs_nonneg (z - v))
  have hsign : r.val / 3 * (q ^ 2 + q * d + d ^ 2) + x * (q + d) + (z - v) -
      r.val * (Real.sqrt 3 / 2 * R) ^ 2 ≤ 0 := by
    rw [hs]
    linarith [le_abs_self (z - v)]
  have he := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hq) hsign
  dsimp only
  linarith only [he]

private theorem mqrHorizontal_tendsto
    (r : TASEP.Positive) (x z v d : ℝ) (hd : 0 < d)
    (hdecay : 0 < r.val * d + x) (sign : ℝ) (hsign : sign ^ 2 = 1) :
    Tendsto (fun R : ℝ => mqrHorizontal r x z v d R (sign * (Real.sqrt 3 / 2 * R)))
      atTop (𝓝 0) := by
  let A := (r.val * d + x) * (3 / 4)
  let C := Real.exp (r.val * d ^ 3 / 3 + x * d ^ 2 + (z - v) * d) / (2 * Real.pi)
  have hA : 0 < A := by dsimp [A]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have htend : Tendsto (fun R : ℝ => C * (R * Real.exp (-R))) atTop (𝓝 0) := by
    simpa only [pow_one, mul_zero] using
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul C
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ htend
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (2 * d),
    eventually_ge_atTop (2 * (|x| + |z - v|) / r.val),
    eventually_ge_atTop A⁻¹] with R hR hRd hlarge hRA
  let t := Real.sqrt 3 / 2 * R
  have hab : d ≤ R / 2 := by linarith
  have ht : t ^ 2 = 3 / 4 * R ^ 2 := by
    dsimp [t]
    rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have hlength : |R / 2 - d| ≤ R := by rw [abs_of_nonneg (sub_nonneg.mpr hab)]; linarith
  have hAR : 1 ≤ A * R := by
    have hh := mul_le_mul_of_nonneg_left hRA hA.le
    rwa [mul_inv_cancel₀ hA.ne'] at hh
  have hexp : Real.exp (-A * R ^ 2) ≤ Real.exp (-R) := by
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_right hAR (show 0 ≤ R by linarith)]
  have hbound : ‖mqrHorizontal r x z v d R (sign * t)‖ ≤
      (C * Real.exp (-A * R ^ 2)) * |R / 2 - d| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro q hq
    rw [uIoc_of_le hab] at hq
    rw [mqrContour_norm, mul_pow, hsign, one_mul]
    have he := mqrHorizontal_exponent_le r x z v d R q hd hR hq.1.le hq.2 hlarge
    calc
      _ ≤ Real.exp (r.val * d ^ 3 / 3 + x * d ^ 2 + (z - v) * d -
          (r.val * d + x) * t ^ 2) / (2 * Real.pi) :=
        div_le_div_of_nonneg_right (Real.exp_le_exp.mpr he) Real.two_pi_pos.le
      _ = _ := by
        rw [ht, sub_eq_add_neg, Real.exp_add]
        dsimp only [C, A]
        ring_nf
  calc
    _ ≤ (C * Real.exp (-A * R ^ 2)) * |R / 2 - d| := hbound
    _ ≤ (C * Real.exp (-R)) * R :=
      mul_le_mul (mul_le_mul_of_nonneg_left hexp hC) hlength (abs_nonneg _) (by positivity)
    _ = _ := by ring

/-- Deform the shifted quadratic phase from the frozen rays to a positive line. -/
theorem integral_mqrAiryIntegrand_eq_vertical (r : TASEP.Positive) (x z v d : ℝ)
    (hd : 0 < d) (hdecay : 0 < r.val * d + x) :
    (∫ u, airyIntegrand r x z v u) = ∫ u, mqrVerticalIntegrand r x z v d u := by
  have hray := intervalIntegral_tendsto_integral (integrable_mqr_airyIntegrand r x z v)
    tendsto_neg_atTop_atBot tendsto_id
  have hs : Tendsto (fun R : ℝ => Real.sqrt 3 / 2 * R) atTop atTop :=
    tendsto_id.const_mul_atTop (by positivity)
  have hvert := intervalIntegral_tendsto_integral
    (integrable_mqrVerticalIntegrand r x z v d hdecay) (tendsto_neg_atTop_atBot.comp hs) hs
  have htop := mqrHorizontal_tendsto r x z v d hd hdecay 1 (by norm_num)
  have hbottom := mqrHorizontal_tendsto r x z v d hd hdecay (-1) (by norm_num)
  have hzero := htop.sub hbottom
  simp only [one_mul, neg_one_mul, sub_self] at hzero
  refine sub_eq_zero.mp (tendsto_nhds_unique (hray.sub hvert) (hzero.congr' ?_))
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  exact (mqrContour_compare_cutoffs r x z v d hR).symm

theorem norm_airyKernel_le_of_pos (r : TASEP.Positive) (x d : ℝ)
    (hd : 0 < d) (hdecay : 0 < r.val * d + x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z v : ℝ,
      ‖airyKernel r x z v‖ ≤ C * Real.exp (d * (z - v)) := by
  let g : ℝ → ℝ := fun t => Real.exp (-(r.val * d + x) * t ^ 2)
  let B := Real.exp (r.val * d ^ 3 / 3 + x * d ^ 2) / (2 * Real.pi)
  refine ⟨B * ∫ t, g t, mul_nonneg (by dsimp [B]; positivity)
    (integral_nonneg fun _ => (Real.exp_pos _).le), fun z v => ?_⟩
  rw [airyKernel, integral_mqrAiryIntegrand_eq_vertical r x z v d hd hdecay]
  calc
    _ ≤ ‖∫ u, mqrVerticalIntegrand r x z v d u‖ := Complex.abs_re_le_norm _
    _ ≤ ∫ u, ‖mqrVerticalIntegrand r x z v d u‖ := norm_integral_le_integral_norm _
    _ = _ := by
      simp only [norm_mqrVerticalIntegrand, integral_const_mul]
      dsimp only [B, g]
      rw [Real.exp_add (r.val * d ^ 3 / 3 + x * d ^ 2)]
      rw [mul_comm d (z - v)]
      ring

end KPZDirectedLandscape.KPZFixedPoint
