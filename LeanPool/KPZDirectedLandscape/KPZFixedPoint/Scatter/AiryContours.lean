/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.Scatter.ContourProduct
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-! The upward Airy rays and scattering curve give the same normalized integral. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ComplexConjugate ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

open Classical in
private noncomputable def scatterAiryEntire (r : TASEP.Positive) (x z v : ℝ) (w : ℂ) : ℂ :=
  Complex.exp ((r.val : ℂ) * w ^ 3 / 3 + (x : ℂ) * w ^ 2 + ((z : ℂ) - v) * w) /
    (2 * Real.pi * Complex.I)

open Classical in
private theorem scatterAiryEntire_differentiable (r : TASEP.Positive) (x z v : ℝ) :
    Differentiable ℂ (scatterAiryEntire r x z v) := by
  unfold scatterAiryEntire
  fun_prop

open Classical in
private theorem scatterAiryFactor_eq_entire (r : TASEP.Positive) (x z v a : ℝ) :
    scatterAiryFactor r x z v a =
      scatterAiryEntire r x z v (scatterContour a) * scatterTangent a := by
  unfold scatterAiryFactor scatterAiryEntire
  dsimp only
  ring

open Classical in
private theorem airyIntegrand_eq_scatterEntire (r : TASEP.Positive) (x z v a : ℝ) :
    airyIntegrand r x z v a =
      scatterAiryEntire r x z v (airyRay a) * airyRayTangent a := by
  unfold airyIntegrand scatterAiryEntire
  ring

open Classical in
private noncomputable def scatterRaySlope : ℝ := Real.sqrt 3 / 2

open Classical in
private theorem scatterRaySlope_pos : 0 < scatterRaySlope := by
  unfold scatterRaySlope
  positivity

open Classical in
private theorem scatterRaySlope_sq : scatterRaySlope ^ 2 = 3 / 4 := by
  rw [scatterRaySlope, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

open Classical in
private theorem norm_scatterAiryEntire (r : TASEP.Positive) (x z v q y : ℝ) :
    ‖scatterAiryEntire r x z v ((q : ℂ) + Complex.I * y)‖ =
      Real.exp (r.val * (q ^ 3 / 3 - q * y ^ 2) + x * (q ^ 2 - y ^ 2) + (z - v) * q) /
        (2 * Real.pi) := by
  unfold scatterAiryEntire
  rw [norm_div, Complex.norm_exp, norm_mul, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Complex.norm_ofNat, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
    ← Complex.ofReal_sub, show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num]
  congr 2
  rw [pow_succ _ 2, pow_two]
  simp only [Complex.div_ofReal_re, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    zero_mul, mul_zero, sub_zero, add_zero, one_mul, zero_add]
  ring

open Classical in
private theorem scatterRayTangent_norm (a : ℝ) : ‖airyRayTangent a‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  unfold airyRayTangent
  split_ifs <;>
    (simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul,
      mul_zero, sub_zero, add_zero, one_mul, zero_add]
     norm_num [Complex.div_re, Complex.div_im]
     nlinarith [show (Real.sqrt 3 / 2) ^ 2 = 3 / 4 from scatterRaySlope_sq])

open Classical in
/-- Absolute integrability of the frozen rays for the contour comparison. -/
theorem integrable_scatterAiryRay (r : TASEP.Positive) (x z v : ℝ) :
    Integrable (airyIntegrand r x z v) := by
  let P := r.val / 3
  let B := |x| + |z - v|
  let M := (B + 1) * ((B + 1) / P) ^ 2
  have hr : 0 < r.val := r.property
  have hP : 0 < P := by dsimp [P]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hg : Integrable (fun a : ℝ => Real.exp (-(a ^ 2))) := by
    simpa only [neg_one_mul] using
      integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 by norm_num)
  have hc : Continuous airyRay := by unfold airyRay; fun_prop
  have ht : Measurable airyRayTangent := by
    unfold airyRayTangent
    exact (measurable_const.piecewise measurableSet_Iio measurable_const).add measurable_const
  refine (hg.const_mul (Real.exp (M + |z - v|) / (2 * Real.pi))).mono' ?_
    (Eventually.of_forall fun a => ?_)
  · rw [show airyIntegrand r x z v = _ from funext (airyIntegrand_eq_scatterEntire r x z v)]
    exact (((scatterAiryEntire_differentiable r x z v).continuous.comp hc).measurable.mul
      ht).aestronglyMeasurable
  · rw [airyIntegrand_eq_scatterEntire, norm_mul, scatterRayTangent_norm, mul_one]
    change ‖scatterAiryEntire r x z v ((↑(|a| / 2 : ℝ) : ℂ) +
      Complex.I * (↑(scatterRaySlope * a : ℝ) : ℂ))‖ ≤ _
    rw [norm_scatterAiryEntire]
    change Real.exp (r.val * ((|a| / 2) ^ 3 / 3 - (|a| / 2) * (scatterRaySlope * a) ^ 2) +
      x * ((|a| / 2) ^ 2 - (scatterRaySlope * a) ^ 2) + (z - v) * (|a| / 2)) /
        (2 * Real.pi) ≤ Real.exp (M + |z - v|) / (2 * Real.pi) * Real.exp (-(a ^ 2))
    rw [show Real.exp (M + |z - v|) / (2 * Real.pi) * Real.exp (-(a ^ 2)) =
        Real.exp (M + |z - v| + -(a ^ 2)) / (2 * Real.pi) by rw [Real.exp_add (M + |z - v|)]; ring]
    apply div_le_div_of_nonneg_right (Real.exp_le_exp.mpr _) Real.two_pi_pos.le
    have hcub : (|a| / 2) ^ 3 / 3 - (|a| / 2) * (scatterRaySlope * a) ^ 2 =
        -|a| ^ 3 / 3 := by
      rw [mul_pow, scatterRaySlope_sq, ← sq_abs a]
      ring
    have hsq : (|a| / 2) ^ 2 - (scatterRaySlope * a) ^ 2 = -(a ^ 2) / 2 := by
      rw [mul_pow, scatterRaySlope_sq, div_pow, sq_abs]
      ring
    rw [hcub, hsq]
    have hlin : (z - v) * (|a| / 2) ≤ |z - v| * (1 + a ^ 2) := by
      refine mul_le_mul (le_abs_self _) ?_ (by positivity) (abs_nonneg _)
      nlinarith [sq_abs a, sq_nonneg (|a| - 1)]
    have hquad : x * (-(a ^ 2) / 2) ≤ |x| * a ^ 2 := by
      have hh := mul_le_mul_of_nonneg_right (neg_le_abs x) (sq_nonneg a)
      have hh' : 0 ≤ |x| * a ^ 2 := by positivity
      linarith only [hh, hh']
    have hab := scatter_cubic_absorb P B hP hB a
    change -(r.val / 3) * |a| ^ 3 + (|x| + |z - v|) * a ^ 2 ≤ M - a ^ 2 at hab
    linarith only [hab, hlin, hquad]

open Classical in
private theorem scatterContour_deriv (u : ℝ) :
    HasDerivAt (fun t : ℝ => (scatterContour t : ℂ)) (scatterTangent u) u := by
  have hs : HasDerivAt (fun t : ℝ => Real.sqrt (1 + t ^ 2))
      (u / Real.sqrt (1 + u ^ 2)) u := by
    have hpoly : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * u) u := by
      simpa using (hasDerivAt_pow 2 u).const_add 1
    convert hpoly.sqrt (show 1 + u ^ 2 ≠ 0 by positivity) using 1
    have hn : Real.sqrt (1 + u ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    field_simp
  have ht := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u hs).add
    ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u (hasDerivAt_id u)).const_mul Complex.I)
  simpa only [Complex.ofRealCLM_apply, Function.comp_def, Complex.ofReal_one, mul_one,
    scatterTangent, scatterContour, id_eq] using! ht

open Classical in
private theorem scatter_integral_primitive {F g : ℂ → ℂ}
    (hF : ∀ w, HasDerivAt F (g w) w) (hg : Continuous g) {f f' : ℝ → ℂ}
    (hf : ∀ t, HasDerivAt f (f' t) t) (hcont : Continuous f') (a b : ℝ) :
    (∫ t in a..b, g (f t) * f' t) = F (f b) - F (f a) := by
  have hcf : Continuous f := continuous_iff_continuousAt.2 fun t => (hf t).continuousAt
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro t _
    have hh := ((hF (f t)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t (hf t)
    change HasDerivAt (fun s => F (f s)) (f' t * g (f t)) t at hh
    simpa only [mul_comm (f' t)] using hh
  · exact ((hg.comp hcf).mul hcont).intervalIntegrable _ _

open Classical in
private theorem scatter_ray_integral_primitive (r : TASEP.Positive) (x z v : ℝ)
    {F : ℂ → ℂ} (hF : ∀ w, HasDerivAt F (scatterAiryEntire r x z v w) w)
    {R : ℝ} (hR : 0 ≤ R) :
    (∫ u in -R..R, airyIntegrand r x z v u) = F (airyRay R) - F (airyRay (-R)) := by
  let cNeg : ℂ := -(1 : ℂ) / 2 + Complex.I * (scatterRaySlope : ℂ)
  let cPos : ℂ := (1 : ℂ) / 2 + Complex.I * (scatterRaySlope : ℂ)
  have hf (c : ℂ) (t : ℝ) : HasDerivAt (fun s : ℝ => (s : ℂ) * c) c t := by
    simpa only [one_mul, id_eq] using ((hasDerivAt_id (t : ℂ)).mul_const c).comp_ofReal
  have hminus (t : ℝ) (ht : t < 0) : airyRay t = (t : ℂ) * cNeg := by
    unfold airyRay cNeg scatterRaySlope
    rw [abs_of_neg ht]
    push_cast
    ring
  have hplus (t : ℝ) (ht : 0 ≤ t) : airyRay t = (t : ℂ) * cPos := by
    unfold airyRay cPos scatterRaySlope
    rw [abs_of_nonneg ht]
    push_cast
    ring
  have hneg (t : ℝ) (ht : t < 0) : airyRayTangent t = cNeg := by
    simp [airyRayTangent, cNeg, ht, scatterRaySlope]
  have hpos (t : ℝ) (ht : 0 ≤ t) : airyRayTangent t = cPos := by
    simp [airyRayTangent, cPos, ht.not_gt, scatterRaySlope]
  have hi := integrable_scatterAiryRay r x z v
  have hg := (scatterAiryEntire_differentiable r x z v).continuous
  rcases hR.eq_or_lt with hzero | hR'
  · simp [← hzero]
  · rw [← intervalIntegral.integral_add_adjacent_intervals
      (hi.intervalIntegrable (a := -R) (b := 0)) (hi.intervalIntegrable (a := 0) (b := R))]
    have h₁ : (∫ u in -R..0, airyIntegrand r x z v u) =
        ∫ u in -R..0, scatterAiryEntire r x z v ((u : ℂ) * cNeg) * cNeg := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [(volume : Measure ℝ).ae_ne (0 : ℝ)] with u hne hu
      rw [uIoc_of_le (neg_nonpos.mpr hR)] at hu
      have ht := lt_of_le_of_ne hu.2 hne
      rw [airyIntegrand_eq_scatterEntire, hminus u ht, hneg u ht]
    have h₂ : (∫ u in 0..R, airyIntegrand r x z v u) =
        ∫ u in 0..R, scatterAiryEntire r x z v ((u : ℂ) * cPos) * cPos := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le hR] at hu
      rw [airyIntegrand_eq_scatterEntire, hplus u hu.1, hpos u hu.1]
    rw [h₁, h₂, scatter_integral_primitive hF hg (hf cNeg) continuous_const,
      scatter_integral_primitive hF hg (hf cPos) continuous_const, hplus R hR,
      hminus (-R) (neg_neg_of_pos hR')]
    simp only [Complex.ofReal_zero, zero_mul]
    abel

open Classical in
private noncomputable def scatterHorizontal (r : TASEP.Positive) (x z v R y : ℝ) : ℂ :=
  ∫ q in R / 2..Real.sqrt (1 + y ^ 2), scatterAiryEntire r x z v ((q : ℂ) + Complex.I * y)

open Classical in
private theorem scatter_contours_compare (r : TASEP.Positive) (x z v : ℝ)
    {R : ℝ} (hR : 0 ≤ R) :
    (∫ t in -(scatterRaySlope * R)..(scatterRaySlope * R), scatterAiryFactor r x z v t) -
      (∫ t in -R..R, airyIntegrand r x z v t) =
      scatterHorizontal r x z v R (scatterRaySlope * R) -
        scatterHorizontal r x z v R (-(scatterRaySlope * R)) := by
  have hd := scatterAiryEntire_differentiable r x z v
  obtain ⟨F, hF⟩ := hd.isExactOn_univ
  have hF' (w : ℂ) : HasDerivAt F (scatterAiryEntire r x z v w) w := hF w (mem_univ w)
  have hhor (y : ℝ) : scatterHorizontal r x z v R y =
      F ((scatterContour y : ℂ)) - F ((↑(R / 2 : ℝ) : ℂ) + Complex.I * y) := by
    have hder (t : ℝ) : HasDerivAt (fun q : ℝ => (q : ℂ) + Complex.I * y) 1 t := by
      simpa only [id_eq] using ((hasDerivAt_id (t : ℂ)).add_const (Complex.I * y)).comp_ofReal
    simpa only [scatterHorizontal, scatterContour, mul_one] using
      scatter_integral_primitive hF' hd.continuous hder continuous_const (R / 2) (Real.sqrt (1 + y ^
        2))
  simp_rw [scatterAiryFactor_eq_entire]
  rw [scatter_integral_primitive hF' hd.continuous scatterContour_deriv continuous_scatterTangent,
    scatter_ray_integral_primitive r x z v hF' hR, hhor, hhor]
  simp only [airyRay, scatterRaySlope, abs_neg, abs_of_nonneg hR, mul_neg]
  abel

open Classical in
private theorem scatter_horizontal_tendsto (r : TASEP.Positive) (x z v sign : ℝ)
    (hs : sign ^ 2 = 1) :
    Tendsto (fun R : ℝ => scatterHorizontal r x z v R (sign * (scatterRaySlope * R)))
      atTop (𝓝 0) := by
  have hr : 0 < r.val := r.property
  let B := 2 * |x| + |z - v| + 1
  have hB : 0 ≤ B := by dsimp [B]; positivity
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have ht : Tendsto (fun R : ℝ => (R * Real.exp (-R)) / (2 * Real.pi)) atTop (𝓝 0) := by
    simpa only [pow_one, zero_div] using
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).div_const (2 * Real.pi)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [eventually_ge_atTop (2 : ℝ), eventually_ge_atTop (24 * B / (5 * r.val))]
    with R hR hlarge
  let y := sign * (scatterRaySlope * R)
  have hy : y ^ 2 = 3 / 4 * R ^ 2 := by rw [show y = sign * (scatterRaySlope * R) from rfl,
    mul_pow, hs, one_mul, mul_pow, scatterRaySlope_sq]
  have hR₀ : 0 ≤ R := by linarith
  have hR₁ : 1 ≤ R := by linarith
  have hu : Real.sqrt (1 + y ^ 2) ≤ R := by
    rw [Real.sqrt_le_iff, hy]
    exact ⟨hR₀, by nlinarith⟩
  have hl : R / 2 ≤ Real.sqrt (1 + y ^ 2) := by
    rw [← Real.sqrt_sq (show 0 ≤ R / 2 by positivity)]
    apply Real.sqrt_le_sqrt
    rw [hy]
    nlinarith
  have hlength : |Real.sqrt (1 + y ^ 2) - R / 2| ≤ R := by
    rw [abs_of_nonneg (sub_nonneg.mpr hl)]
    linarith
  have hsize : B ≤ (5 * r.val / 24) * R := by
    have hh := (div_le_iff₀ (show 0 < 5 * r.val by positivity)).mp hlarge
    linarith
  have hbound :
      ‖scatterHorizontal r x z v R y‖ ≤
        (Real.exp (-R) / (2 * Real.pi)) * |Real.sqrt (1 + y ^ 2) - R / 2| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro q hq
    rw [uIoc_of_le hl] at hq
    have hq₀ : 0 ≤ q := by linarith [hq.1]
    have hqR := hq.2.trans hu
    have hq₂ := pow_le_pow_left₀ hq₀ hqR 2
    have h₁ : r.val * (q ^ 3 / 3 - q * y ^ 2) ≤ -(5 * r.val / 24) * R ^ 3 := by
      have h₁ := mul_le_mul_of_nonneg_left hq₂ (show 0 ≤ r.val * q / 3 by positivity)
      have h₂ := mul_le_mul_of_nonneg_right hq.1.le
        (show 0 ≤ (5 * r.val / 12) * R ^ 2 by positivity)
      rw [hy]
      linarith only [h₁, h₂]
    have h₂ : x * (q ^ 2 - y ^ 2) ≤ 2 * |x| * R ^ 2 := by
      rw [hy, mul_sub]
      have h₁ := mul_le_mul (le_abs_self x) hq₂ (sq_nonneg q) (abs_nonneg x)
      have h₂ := mul_le_mul_of_nonneg_right (neg_le_abs x)
        (show 0 ≤ (3 / 4 : ℝ) * R ^ 2 by positivity)
      linarith [show 0 ≤ |x| * R ^ 2 by positivity]
    have h₃ : (z - v) * q ≤ |z - v| * R ^ 2 :=
      mul_le_mul (le_abs_self _) (hqR.trans (by nlinarith)) hq₀ (abs_nonneg _)
    have h₄ := mul_le_mul_of_nonneg_right hsize (sq_nonneg R)
    rw [norm_scatterAiryEntire]
    apply div_le_div_of_nonneg_right (Real.exp_le_exp.mpr _) Real.two_pi_pos.le
    dsimp only [B] at h₄
    linarith only [h₁, h₂, h₃, h₄, show R ≤ R ^ 2 by nlinarith]
  calc
    _ ≤ _ := hbound
    _ ≤ (Real.exp (-R) / (2 * Real.pi)) * R :=
      mul_le_mul_of_nonneg_left hlength (by positivity)
    _ = _ := by ring

open Classical in
/-- Deform both upward Airy rays to the scattering contour with the same normalization. -/
theorem integral_scatterAiryFactor_eq_ray (r : TASEP.Positive) (x z v : ℝ) :
    (∫ t, scatterAiryFactor r x z v t) = ∫ t, airyIntegrand r x z v t := by
  have hs : Tendsto (fun R : ℝ => scatterRaySlope * R) atTop atTop :=
    tendsto_id.const_mul_atTop scatterRaySlope_pos
  have hsc := intervalIntegral_tendsto_integral (integrable_scatterAiryFactor r x z v)
    (tendsto_neg_atTop_atBot.comp hs) hs
  have hr := intervalIntegral_tendsto_integral (integrable_scatterAiryRay r x z v)
    tendsto_neg_atTop_atBot tendsto_id
  have ht := (scatter_horizontal_tendsto r x z v 1 (by norm_num)).sub
    (scatter_horizontal_tendsto r x z v (-1) (by norm_num))
  simp only [one_mul, neg_one_mul, sub_self] at ht
  apply sub_eq_zero.mp
  refine tendsto_nhds_unique (hsc.sub hr) (ht.congr' ?_)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  exact (scatter_contours_compare r x z v hR).symm

open Classical in
private theorem scatterAiryFactor_neg (r : TASEP.Positive) (x z v t : ℝ) :
    scatterAiryFactor r x z v (-t) = star (scatterAiryFactor r x z v t) := by
  have hw : (scatterContour (-t) : ℂ) = star (scatterContour t : ℂ) := by
    simp [scatterContour, mul_comm Complex.I]
  have ht : scatterTangent (-t) = -(star (scatterTangent t)) := by
    simp [scatterTangent, add_comm Complex.I, neg_div]
  unfold scatterAiryFactor
  dsimp only
  rw [hw, ht]
  simp only [Complex.star_def, map_div₀, ← Complex.exp_conj, map_sub, map_pow, map_ofNat,
    map_mul, map_add, Complex.conj_ofReal, Complex.conj_I, mul_neg, div_neg, neg_div]

open Classical in
/-- The oriented contour integral is real and gives the frozen Airy kernel. -/
theorem integral_scatterAiryFactor_eq_kernel (r : TASEP.Positive) (x z v : ℝ) :
    (∫ t, scatterAiryFactor r x z v t) = (airyKernel r x z v : ℂ) := by
  have he : star (∫ t, scatterAiryFactor r x z v t) = ∫ t, scatterAiryFactor r x z v t := by
    rw [Complex.star_def, ← integral_conj]
    have hf : (fun t => conj (scatterAiryFactor r x z v t)) =
        fun t => scatterAiryFactor r x z v (-t) :=
      funext fun t => (scatterAiryFactor_neg r x z v t).symm
    rw [hf]
    exact (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
      (Homeomorph.neg ℝ).measurableEmbedding (scatterAiryFactor r x z v)
  have hr := Complex.conj_eq_iff_re.mp he
  unfold airyKernel
  rw [← integral_scatterAiryFactor_eq_ray r x z v]
  exact hr.symm

open Classical in
/-- The nonnegative real part of the contour parameter gives monotonicity in the input height. -/
theorem norm_scatterAiryFactor_mono_height (r : TASEP.Positive) (x v a : ℝ)
    {z z' : ℝ} (hz : z ≤ z') :
    ‖scatterAiryFactor r x z v a‖ ≤ ‖scatterAiryFactor r x z' v a‖ := by
  let w := (scatterContour a : ℂ)
  have hw : 0 ≤ w.re := zero_le_one.trans (scatterContour_re_ge_one a)
  have hc : (((z : ℂ) - v) * w).re ≤ (((z' : ℂ) - v) * w).re := by
    rw [← Complex.ofReal_sub, ← Complex.ofReal_sub]
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using
      mul_le_mul_of_nonneg_right (sub_le_sub_right hz v) hw
  unfold scatterAiryFactor
  dsimp only
  simp only [norm_div, norm_mul, Complex.norm_exp, Complex.add_re]
  gcongr

open Classical in
/-- An exponential weight in the observation phase shifts the Airy height and quadratic term. -/
theorem scatterAiryFactor_mul_weight (r : TASEP.Positive) (x z v t a : ℝ) :
    scatterAiryFactor r x 0 v a *
      Complex.exp ((scatterContour a : ℂ) * z - (t : ℂ) * (scatterContour a : ℂ) ^ 2) =
      scatterAiryFactor r (x - t) z v a := by
  unfold scatterAiryFactor
  let q := (scatterContour a : ℂ)
  let E := (r.val : ℂ) * q ^ 3 / 3 + (x : ℂ) * q ^ 2 + ((0 : ℂ) - v) * q
  let G := q * (z : ℂ) - (t : ℂ) * q ^ 2
  have he : (r.val : ℂ) * q ^ 3 / 3 + (↑(x - t) : ℂ) * q ^ 2 +
      ((z : ℂ) - v) * q = E + G := by
    unfold E G
    push_cast
    ring
  change Complex.exp E * scatterTangent a / (2 * Real.pi * Complex.I) * Complex.exp G = _
  dsimp only [q] at he ⊢
  rw [he, Complex.exp_add E G]
  ring

end KPZDirectedLandscape.KPZFixedPoint
