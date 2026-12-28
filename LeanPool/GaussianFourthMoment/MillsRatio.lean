/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

/- Modified by Lean Pool contributors when importing this project. -/

/- Ported from PaperLib, release v4.36.0.
https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Probability/GaussianTail/MillsRatio.lean
-/

public import TauCeti.Probability.Distributions.Gaussian.Smooth

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The Gaussian tail function and Mills' ratio

This file defines the upper tail function `Q` of the standard Gaussian distribution and Mills' ratio
`R = Q / φ`, where `φ` is the standard Gaussian density. It proves formulas for `Q`, the derivatives
of `Q` and `R`, and Gordon's inequality.

## Main declarations

* `ProbabilityTheory.gaussianQ`, `ProbabilityTheory.millsRatio`: the tail function and Mills' ratio.
* `ProbabilityTheory.gaussianQ_eq_integral_gaussianPDFReal`,
  `ProbabilityTheory.gaussianQ_eq_cdf_neg`, `ProbabilityTheory.gaussianQ_eq_one_sub_cdf`,
  `ProbabilityTheory.gaussianQ_eq_measureReal_Ioi`, `ProbabilityTheory.gaussianQ_eq_erfc_div_two`,
  `ProbabilityTheory.gaussianQ_eq_half_sub_intervalIntegral`: formulas for `Q`.
* `ProbabilityTheory.gaussianQ_zero`, `ProbabilityTheory.gaussianQ_pos`,
  `ProbabilityTheory.gaussianPDFReal_zero_one_zero`,
  `ProbabilityTheory.gaussianQ_zero_eq_mitrinovic_zero`: values at `0` and positivity.
* `ProbabilityTheory.hasStrictDerivAt_gaussianQ`, `ProbabilityTheory.hasDerivAt_millsRatio`,
  `ProbabilityTheory.tendsto_gaussianQ_atTop`: the derivatives `Q' = -φ` and `R' = x * R - 1`, and
  the limit of `Q` at `+∞`.
* `ProbabilityTheory.mul_gaussianQ_lt_gaussianPDFReal`, `ProbabilityTheory.mul_millsRatio_lt_one`:
  Gordon's inequality `x * Q x < φ x`, or `x * R x < 1`, for every real `x`.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped ContDiff Topology NNReal

namespace ProbabilityTheory

/-! ### Definitions -/

/-- The standard Gaussian upper tail (complementary cumulative distribution) function
$Q(x) = (2\pi)^{-1/2} \int_x^\infty e^{-u^2/2}\,du$. -/
def gaussianQ (x : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * ∫ u in Set.Ioi x, Real.exp (-u ^ 2 / 2)

/-- Defining improper-integral formula for `ProbabilityTheory.gaussianQ`. -/
theorem gaussianQ_def (x : ℝ) :
    gaussianQ x = (Real.sqrt (2 * Real.pi))⁻¹ * ∫ u in Set.Ioi x, Real.exp (-u ^ 2 / 2) := by
  rfl

/-- Mills' ratio $R(x) = Q(x) / \phi(x)$ of the standard Gaussian distribution, where $Q$ is
`ProbabilityTheory.gaussianQ` and $\phi$ is `ProbabilityTheory.gaussianPDFReal 0 1`. -/
def millsRatio (x : ℝ) : ℝ :=
  gaussianQ x / gaussianPDFReal 0 1 x

/-- Defining ratio formula for `ProbabilityTheory.millsRatio`. -/
theorem millsRatio_def (x : ℝ) :
    millsRatio x = gaussianQ x / gaussianPDFReal 0 1 x := by
  rfl

/-! ### Representations, evaluations, calculus, and limits -/

private lemma gaussianPDFReal_zero_one_eq (u : ℝ) :
    gaussianPDFReal 0 1 u = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-u ^ 2 / 2) := by
  rw [TauCeti.Probability.gaussianPDFReal_zero_one, show -(u ^ 2 / 2) = -u ^ 2 / 2 by ring]

/-- The standard Gaussian tail function equals the improper integral of the standard Gaussian
density over $(x, \infty)$. -/
theorem gaussianQ_eq_integral_gaussianPDFReal (x : ℝ) :
    gaussianQ x = ∫ u in Set.Ioi x, gaussianPDFReal 0 1 u := by
  have hfun : (fun u : ℝ ↦ gaussianPDFReal 0 1 u) =
      fun u : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-u ^ 2 / 2) :=
    funext gaussianPDFReal_zero_one_eq
  rw [gaussianQ_def, hfun, integral_const_mul]

/-- The standard Gaussian tail at $x$ equals the standard Gaussian cumulative distribution function
at $-x$. -/
theorem gaussianQ_eq_cdf_neg (x : ℝ) :
    gaussianQ x = cdf (gaussianReal 0 1) (-x) := by
  rw [gaussianQ_eq_integral_gaussianPDFReal,
    TauCeti.Probability.integral_Ioi_gaussianPDFReal_eq_cdf 0 one_ne_zero x]
  simp only [zero_sub, NNReal.coe_one, Real.sqrt_one, div_one]

/-- The standard Gaussian tail function is one minus the standard Gaussian cumulative distribution
function. -/
theorem gaussianQ_eq_one_sub_cdf (x : ℝ) :
    gaussianQ x = 1 - cdf (gaussianReal 0 1) x := by
  rw [gaussianQ_eq_cdf_neg, TauCeti.Probability.cdf_gaussianReal_zero_one_neg]

/-- The standard Gaussian tail function at $x$ equals the real measure assigned to $(x, \infty)$ by
the standard Gaussian law `gaussianReal 0 1`. -/
theorem gaussianQ_eq_measureReal_Ioi (x : ℝ) :
    gaussianQ x = (gaussianReal 0 1).real (Set.Ioi x) := by
  rw [gaussianQ_eq_cdf_neg,
    TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero x]
  simp only [zero_sub, NNReal.coe_one, Real.sqrt_one, div_one]

/-- Representation of the standard Gaussian tail function in terms of the complementary error
function: $Q(x) = \frac{1}{2}\,\mathrm{erfc}(x / \sqrt{2})$. -/
theorem gaussianQ_eq_erfc_div_two (x : ℝ) :
    gaussianQ x = TauCeti.Real.erfc (x / Real.sqrt 2) / 2 := by
  rw [gaussianQ_eq_measureReal_Ioi,
    TauCeti.Probability.measureReal_Ioi_gaussianReal 0 one_ne_zero x]
  simp only [sub_zero, NNReal.coe_one, mul_one]

/-- Interval-integral representation of the standard Gaussian tail function around the origin:
$Q(x) = \frac{1}{2} - (2\pi)^{-1/2} \int_0^x e^{-u^2/2}\,du$. -/
theorem gaussianQ_eq_half_sub_intervalIntegral (x : ℝ) :
    gaussianQ x =
      1 / 2 - (Real.sqrt (2 * Real.pi))⁻¹ * ∫ u in (0 : ℝ)..x, Real.exp (-u ^ 2 / 2) := by
  have hint : (∫ u in (0 : ℝ)..x, gaussianPDFReal 0 1 u) =
      (Real.sqrt (2 * Real.pi))⁻¹ * ∫ u in (0 : ℝ)..x, Real.exp (-u ^ 2 / 2) := by
    rw [funext gaussianPDFReal_zero_one_eq, intervalIntegral.integral_const_mul]
  have herf := TauCeti.Probability.intervalIntegral_gaussianPDFReal 0 (v := 1) 0 x
  simp only [sub_zero, NNReal.coe_one, mul_one, zero_div, TauCeti.Real.erf_zero] at herf
  rw [hint] at herf
  rw [gaussianQ_eq_erfc_div_two, TauCeti.Real.erfc_def]
  linarith

/-- At the origin, the standard Gaussian tail function takes the value $1 / 2$. -/
@[simp, grind =]
theorem gaussianQ_zero : gaussianQ 0 = 1 / 2 := by
  rw [gaussianQ_eq_erfc_div_two, zero_div, TauCeti.Real.erfc_zero]

/-- The standard Gaussian tail function is strictly positive at every real point. -/
theorem gaussianQ_pos (x : ℝ) : 0 < gaussianQ x := by
  rw [gaussianQ_eq_erfc_div_two]
  exact div_pos (TauCeti.Real.erfc_pos (x / Real.sqrt 2)) two_pos

/-- The standard Gaussian tail function is nonnegative at every real point. -/
theorem gaussianQ_nonneg (x : ℝ) : 0 ≤ gaussianQ x :=
  (gaussianQ_pos x).le

/-- `ProbabilityTheory.gaussianQ` is strictly differentiable at every $x \in \mathbb{R}$ with
derivative $-\phi(x)$. -/
theorem hasStrictDerivAt_gaussianQ (x : ℝ) :
    HasStrictDerivAt gaussianQ (-gaussianPDFReal 0 1 x) x := by
  rw [funext gaussianQ_eq_half_sub_intervalIntegral, gaussianPDFReal_zero_one_eq]
  exact (((by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-u ^ 2 / 2)).integral_hasStrictDerivAt
    0 x).const_mul (Real.sqrt (2 * Real.pi))⁻¹).const_sub (1 / 2)

/-- `ProbabilityTheory.gaussianQ` has derivative $-\phi(x)$ at every $x \in \mathbb{R}$. -/
theorem hasDerivAt_gaussianQ (x : ℝ) :
    HasDerivAt gaussianQ (-gaussianPDFReal 0 1 x) x :=
  (hasStrictDerivAt_gaussianQ x).hasDerivAt

/-- The standard Gaussian tail function tends to $0$ as $x \to +\infty$. -/
theorem tendsto_gaussianQ_atTop : Filter.Tendsto gaussianQ Filter.atTop (nhds 0) := by
  have h : Tendsto (fun x ↦ 1 - cdf (gaussianReal 0 1) x) atTop (𝓝 (1 - 1)) :=
    tendsto_const_nhds.sub (tendsto_cdf_atTop (gaussianReal 0 1))
  rw [sub_self] at h
  exact h.congr fun x ↦ (gaussianQ_eq_one_sub_cdf x).symm

/-- Value of the standard Gaussian density at the origin: $\phi(0) = (2\pi)^{-1/2}$. -/
theorem gaussianPDFReal_zero_one_zero :
    gaussianPDFReal 0 1 0 = (Real.sqrt (2 * Real.pi))⁻¹ := by
  rw [TauCeti.Probability.gaussianPDFReal_zero_one]
  simp

/-- Differential equation for Mills' ratio: $R'(x) = x\,R(x) - 1$ for every $x \in \mathbb{R}$. -/
theorem hasDerivAt_millsRatio (x : ℝ) :
    HasDerivAt millsRatio (x * millsRatio x - 1) x := by
  have hφ : gaussianPDFReal 0 1 x ≠ 0 := (gaussianPDFReal_pos 0 1 x one_ne_zero).ne'
  rw [funext millsRatio_def]
  refine ((hasDerivAt_gaussianQ x).fun_div
    (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 x) hφ).congr_deriv ?_
  simp only [sub_zero, NNReal.coe_one, div_one]
  rw [div_eq_iff (pow_ne_zero 2 hφ),
    show (x * (gaussianQ x / gaussianPDFReal 0 1 x) - 1) * gaussianPDFReal 0 1 x ^ 2 =
      x * (gaussianQ x / gaussianPDFReal 0 1 x * gaussianPDFReal 0 1 x) *
        gaussianPDFReal 0 1 x - gaussianPDFReal 0 1 x ^ 2 by ring,
    div_mul_cancel₀ _ hφ]
  ring

/-- `ProbabilityTheory.millsRatio` is differentiable on $\mathbb{R}$. -/
theorem differentiable_millsRatio : Differentiable ℝ millsRatio :=
  fun x ↦ (hasDerivAt_millsRatio x).differentiableAt

/-- `ProbabilityTheory.millsRatio` is continuous on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_millsRatio : Continuous millsRatio :=
  differentiable_millsRatio.continuous

/-! ### Value at the origin and Gordon's inequality -/

private lemma sqrt_two_pi_mul_sqrt_eight_div_pi :
    Real.sqrt (2 * Real.pi) * Real.sqrt (8 / Real.pi) = 4 := by
  rw [← Real.sqrt_mul (by positivity),
    show 2 * Real.pi * (8 / Real.pi) = (4 : ℝ) ^ 2 by
      field_simp [Real.pi_pos.ne']
      ring,
    Real.sqrt_sq (by norm_num)]

private lemma komatsu_diff_eq {c : ℝ} (hc : 0 < c) (t : ℝ) :
    (2 / c) * (Real.sqrt (t ^ 2 + c) - t) * gaussianPDFReal 0 1 t - gaussianQ t =
      2 * gaussianPDFReal 0 1 t / (t + Real.sqrt (t ^ 2 + c)) - gaussianQ t := by
  have hts : 0 < t + Real.sqrt (t ^ 2 + c) :=
    neg_lt_iff_pos_add'.mp (Real.lt_sqrt_of_sq_lt (by rw [neg_sq]; linarith))
  have hrat : (2 / c) * (Real.sqrt (t ^ 2 + c) - t) = 2 / (t + Real.sqrt (t ^ 2 + c)) := by
    rw [div_mul_eq_mul_div, div_eq_div_iff hc.ne' hts.ne']
    linear_combination 2 * Real.sq_sqrt (by positivity : 0 ≤ t ^ 2 + c)
  rw [hrat, div_mul_eq_mul_div]

private lemma hasDerivAt_komatsu_diff {c : ℝ} (hc : 0 < c) (t : ℝ) :
    HasDerivAt
      (fun u ↦ (2 / c) * (Real.sqrt (u ^ 2 + c) - u) * gaussianPDFReal 0 1 u - gaussianQ u)
      ((t ^ 2 + c - 2 - t * Real.sqrt (t ^ 2 + c)) /
        (Real.sqrt (t ^ 2 + c) * (t + Real.sqrt (t ^ 2 + c))) *
        gaussianPDFReal 0 1 t) t := by
  set s : ℝ := Real.sqrt (t ^ 2 + c)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hts_pos : 0 < t + s :=
    neg_lt_iff_pos_add'.mp (Real.lt_sqrt_of_sq_lt (by rw [neg_sq]; linarith))
  have hs_sq : s ^ 2 = t ^ 2 + c := Real.sq_sqrt (by positivity)
  have h1 : HasDerivAt (fun u : ℝ ↦ u ^ 2 + c) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).add_const c
  have hs_d : HasDerivAt (fun u : ℝ ↦ Real.sqrt (u ^ 2 + c)) (t / s) t :=
    (h1.sqrt (by positivity)).congr_deriv
      (by rw [div_eq_div_iff (mul_ne_zero two_ne_zero hs_pos.ne') hs_pos.ne']; ring)
  have hrad_d : HasDerivAt (fun u : ℝ ↦ (2 / c) * (Real.sqrt (u ^ 2 + c) - u))
      ((2 / c) * (t / s - 1)) t :=
    (hs_d.fun_sub (hasDerivAt_id' t)).const_mul (2 / c)
  refine ((hrad_d.fun_mul (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 t)).fun_sub
    (hasDerivAt_gaussianQ t)).congr_deriv ?_
  simp only [sub_zero, NNReal.coe_one, div_one]
  set φ : ℝ := gaussianPDFReal 0 1 t
  have hdiff1 : (t - s) * (t + s) = -c := by linear_combination -hs_sq
  have hdiff2 : (s - t) * (t + s) = c := by linear_combination hs_sq
  have hst : s * (t + s) = t * s + t ^ 2 + c := by linear_combination hs_sq
  change (2 / c) * (t / s - 1) * φ + (2 / c) * (s - t) * (-t * φ) - -φ =
      (t ^ 2 + c - 2 - t * s) / (s * (t + s)) * φ
  rw [show (2 / c) * (t / s - 1) * φ + (2 / c) * (s - t) * (-t * φ) - -φ =
      ((2 / c) * (t / s - 1) - (2 / c) * (s - t) * t + 1) * φ by ring]
  congr 1
  rw [eq_div_iff (mul_ne_zero hs_pos.ne' hts_pos.ne'),
    show ((2 / c) * (t / s - 1) - (2 / c) * (s - t) * t + 1) * (s * (t + s)) =
      (2 / c) * ((t / s * s - s) * (t + s) - (s - t) * (t + s) * t * s) +
        s * (t + s) by ring,
    div_mul_cancel₀ t hs_pos.ne', hdiff1, hdiff2, hst,
    show (2 / c) * (-c - c * t * s) = (2 / c * c) * (-1 - t * s) by ring,
    div_mul_cancel₀ 2 hc.ne']
  ring

private lemma tendsto_komatsu_diff_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto
      (fun t ↦ (2 / c) * (Real.sqrt (t ^ 2 + c) - t) * gaussianPDFReal 0 1 t - gaussianQ t)
      atTop (𝓝 0) := by
  have hden : Tendsto (fun t : ℝ ↦ t + Real.sqrt (t ^ 2 + c)) atTop atTop :=
    tendsto_atTop_mono (fun t ↦ le_add_of_nonneg_right (Real.sqrt_nonneg (t ^ 2 + c))) tendsto_id
  have hmaj : Tendsto (fun t : ℝ ↦ 2 * (Real.sqrt (2 * Real.pi))⁻¹ /
      (t + Real.sqrt (t ^ 2 + c))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  have hterm1 : Tendsto (fun t : ℝ ↦ 2 * gaussianPDFReal 0 1 t / (t + Real.sqrt (t ^ 2 + c)))
      atTop (𝓝 0) := by
    have hts (t : ℝ) : 0 < t + Real.sqrt (t ^ 2 + c) :=
      neg_lt_iff_pos_add'.mp (Real.lt_sqrt_of_sq_lt (by rw [neg_sq]; linarith))
    refine squeeze_zero (fun t ↦ ?_) (fun t ↦ ?_) hmaj
    · exact div_nonneg (mul_nonneg zero_le_two (gaussianPDFReal_nonneg 0 1 t)) (hts t).le
    · refine div_le_div_of_nonneg_right ?_ (hts t).le
      rw [gaussianPDFReal_zero_one_eq]
      have hexp : Real.exp (-t ^ 2 / 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
      have hsp : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
      nlinarith
  have hsub := hterm1.sub tendsto_gaussianQ_atTop
  rw [sub_zero] at hsub
  exact hsub.congr fun t ↦ (komatsu_diff_eq hc t).symm

/-- At the origin $x = 0$, the Komatsu–Mitrinović–Borjesson–Sundberg upper bound for
`ProbabilityTheory.gaussianQ` holds with equality. -/
theorem gaussianQ_zero_eq_mitrinovic_zero :
    gaussianQ 0 = 2 * gaussianPDFReal 0 1 0 / (0 + Real.sqrt ((0 : ℝ) ^ 2 + 8 / Real.pi)) := by
  symm
  rw [zero_pow two_ne_zero, zero_add, zero_add, gaussianPDFReal_zero_one_zero, gaussianQ_zero]
  have hc_pos : (0 : ℝ) < 8 / Real.pi := by positivity
  have hs8 : Real.sqrt (8 / Real.pi) ≠ 0 := (Real.sqrt_pos.mpr hc_pos).ne'
  have hs2p : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [div_eq_div_iff hs8 two_ne_zero,
    show 2 * (Real.sqrt (2 * Real.pi))⁻¹ * 2 = 4 * (Real.sqrt (2 * Real.pi))⁻¹ by ring,
    ← sqrt_two_pi_mul_sqrt_eight_div_pi,
    show Real.sqrt (2 * Real.pi) * Real.sqrt (8 / Real.pi) * (Real.sqrt (2 * Real.pi))⁻¹ =
      (Real.sqrt (2 * Real.pi) * (Real.sqrt (2 * Real.pi))⁻¹) * Real.sqrt (8 / Real.pi) by ring,
    mul_inv_cancel₀ hs2p]

private lemma gaussianQ_lt_mitrinovic_aux {x : ℝ} (hx : 0 < x) :
    gaussianQ x < 2 * gaussianPDFReal 0 1 x / (x + Real.sqrt (x ^ 2 + 8 / Real.pi)) := by
  set c : ℝ := 8 / Real.pi
  have hc_pos : 0 < c := by positivity
  have hc_gt2 : 2 < c := (lt_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_lt_four])
  have hc_lt4 : c < 4 := (div_lt_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
  set x₀ : ℝ := (c - 2) / Real.sqrt (4 - c)
  have hx₀_pos : 0 < x₀ :=
    div_pos (sub_pos.mpr hc_gt2) (Real.sqrt_pos.mpr (sub_pos.mpr hc_lt4))
  let M : ℝ → ℝ := fun t ↦
    (2 / c) * (Real.sqrt (t ^ 2 + c) - t) * gaussianPDFReal 0 1 t - gaussianQ t
  have hM_eq : ∀ t : ℝ,
      M t = 2 * gaussianPDFReal 0 1 t / (t + Real.sqrt (t ^ 2 + c)) - gaussianQ t :=
    komatsu_diff_eq hc_pos
  have hM0 : M 0 = 0 := by
    rw [hM_eq 0, ← gaussianQ_zero_eq_mitrinovic_zero, sub_self]
  have hM_deriv := hasDerivAt_komatsu_diff hc_pos
  have hsq_diff : ∀ t : ℝ,
      (t ^ 2 + c - 2) ^ 2 - (t * Real.sqrt (t ^ 2 + c)) ^ 2 = (4 - c) * (x₀ ^ 2 - t ^ 2) := by
    intro t
    have h4c : 0 < 4 - c := sub_pos.mpr hc_lt4
    dsimp only [x₀]
    rw [mul_pow, Real.sq_sqrt (by positivity), div_pow, Real.sq_sqrt h4c.le,
      show (4 - c) * ((c - 2) ^ 2 / (4 - c) - t ^ 2) =
        ((c - 2) ^ 2 / (4 - c) * (4 - c)) - (4 - c) * t ^ 2 by ring,
      div_mul_cancel₀ _ h4c.ne']
    ring
  have hM_cont : Continuous M := Differentiable.continuous fun t ↦ (hM_deriv t).differentiableAt
  have hmono_left : StrictMonoOn M (Set.Icc 0 x₀) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 x₀) hM_cont.continuousOn fun t ht ↦ ?_
    rw [interior_Icc, Set.mem_Ioo] at ht
    rw [(hM_deriv t).deriv]
    have hs_pos : 0 < Real.sqrt (t ^ 2 + c) := Real.sqrt_pos.mpr (by positivity)
    have hts_pos : 0 < t + Real.sqrt (t ^ 2 + c) :=
      neg_lt_iff_pos_add'.mp (Real.lt_sqrt_of_sq_lt (by rw [neg_sq]; linarith))
    have hφ_pos : 0 < gaussianPDFReal 0 1 t := gaussianPDFReal_pos 0 1 t one_ne_zero
    have ht2 : t ^ 2 < x₀ ^ 2 := by nlinarith [ht.1, ht.2, hx₀_pos]
    have h1 : (t * Real.sqrt (t ^ 2 + c)) ^ 2 < (t ^ 2 + c - 2) ^ 2 := by
      nlinarith [hsq_diff t, sub_pos.mpr hc_lt4, sub_pos.mpr ht2]
    have hnum_pos : 0 < t ^ 2 + c - 2 - t * Real.sqrt (t ^ 2 + c) := by
      nlinarith [mul_nonneg ht.1.le hs_pos.le, (by linarith [sq_nonneg t] : 0 < t ^ 2 + c - 2)]
    positivity
  have hanti_right : StrictMonoOn (fun t ↦ -M t) (Set.Ici x₀) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici x₀) hM_cont.neg.continuousOn fun t ht ↦ ?_
    rw [interior_Ici, Set.mem_Ioi] at ht
    rw [((hM_deriv t).fun_neg).deriv]
    have hs_pos : 0 < Real.sqrt (t ^ 2 + c) := Real.sqrt_pos.mpr (by positivity)
    have hts_pos : 0 < t + Real.sqrt (t ^ 2 + c) :=
      neg_lt_iff_pos_add'.mp (Real.lt_sqrt_of_sq_lt (by rw [neg_sq]; linarith))
    have hφ_pos : 0 < gaussianPDFReal 0 1 t := gaussianPDFReal_pos 0 1 t one_ne_zero
    have ht2 : x₀ ^ 2 < t ^ 2 := by nlinarith [ht, hx₀_pos]
    have h1 : (t ^ 2 + c - 2) ^ 2 < (t * Real.sqrt (t ^ 2 + c)) ^ 2 := by
      nlinarith [hsq_diff t, sub_pos.mpr hc_lt4, sub_pos.mpr ht2]
    have hnum_neg : t ^ 2 + c - 2 - t * Real.sqrt (t ^ 2 + c) < 0 := by
      nlinarith [mul_nonneg (hx₀_pos.trans ht).le hs_pos.le,
        (by linarith [sq_nonneg t] : 0 < t ^ 2 + c - 2)]
    have hquot_neg : (t ^ 2 + c - 2 - t * Real.sqrt (t ^ 2 + c)) /
        (Real.sqrt (t ^ 2 + c) * (t + Real.sqrt (t ^ 2 + c))) *
        gaussianPDFReal 0 1 t < 0 :=
      mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hnum_neg (by positivity)) hφ_pos
    exact neg_pos.mpr hquot_neg
  have hMx_pos : 0 < M x := by
    rcases le_total x x₀ with hxx₀ | hx₀x
    · rw [← hM0]
      exact hmono_left ⟨le_rfl, hx₀_pos.le⟩ ⟨hx.le, hxx₀⟩ hx
    · have hx1_mem : x + 1 ∈ Set.Ici x₀ := hx₀x.trans (lt_add_one x).le
      have hlt := hanti_right hx₀x hx1_mem (lt_add_one x)
      have hneg_tendsto : Tendsto (fun t ↦ -M t) atTop (𝓝 0) := by
        simpa only [neg_zero] using (tendsto_komatsu_diff_atTop hc_pos).neg
      have hle_zero : -M (x + 1) ≤ 0 :=
        ge_of_tendsto hneg_tendsto (eventually_atTop.mpr ⟨x + 1, fun y hy ↦
          hanti_right.monotoneOn hx1_mem (hx1_mem.trans hy) hy⟩)
      linarith
  rw [hM_eq x] at hMx_pos
  exact sub_pos.mp hMx_pos

private lemma gaussianQ_le_mitrinovic_aux {x : ℝ} (hx : 0 ≤ x) :
    gaussianQ x ≤ 2 * gaussianPDFReal 0 1 x / (x + Real.sqrt (x ^ 2 + 8 / Real.pi)) := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · exact gaussianQ_zero_eq_mitrinovic_zero.le
  · exact (gaussianQ_lt_mitrinovic_aux hx_pos).le

/-- **Gordon's upper bound (tail-density form)**: for every $x \in \mathbb{R}$,
$x\,Q(x) < \phi(x)$. -/
theorem mul_gaussianQ_lt_gaussianPDFReal (x : ℝ) :
    x * gaussianQ x < gaussianPDFReal 0 1 x := by
  rcases le_or_gt x 0 with hx | hx
  · exact (mul_nonpos_of_nonpos_of_nonneg hx (gaussianQ_nonneg x)).trans_lt
      (gaussianPDFReal_pos 0 1 x one_ne_zero)
  · set s : ℝ := Real.sqrt (x ^ 2 + 8 / Real.pi)
    have hxs : x < s := by
      dsimp only [s]
      rw [Real.lt_sqrt hx.le]
      linarith [div_pos (by norm_num : (0 : ℝ) < 8) Real.pi_pos]
    have hden : 0 < x + s := by linarith
    have hφ : 0 < gaussianPDFReal 0 1 x := gaussianPDFReal_pos 0 1 x one_ne_zero
    calc
      x * gaussianQ x ≤ x * (2 * gaussianPDFReal 0 1 x / (x + s)) :=
        mul_le_mul_of_nonneg_left (gaussianQ_le_mitrinovic_aux hx.le) hx.le
      _ = 2 * x * gaussianPDFReal 0 1 x / (x + s) := by ring
      _ < gaussianPDFReal 0 1 x := (div_lt_iff₀ hden).mpr (by nlinarith)

/-- **Gordon's upper bound (product form)**: for every $x \in \mathbb{R}$, $x\,R(x) < 1$. -/
theorem mul_millsRatio_lt_one (x : ℝ) : x * millsRatio x < 1 := by
  have hφ : 0 < gaussianPDFReal 0 1 x := gaussianPDFReal_pos 0 1 x one_ne_zero
  rw [millsRatio_def, ← mul_div_assoc, div_lt_iff₀ hφ, one_mul]
  exact mul_gaussianQ_lt_gaussianPDFReal x

end ProbabilityTheory

end
