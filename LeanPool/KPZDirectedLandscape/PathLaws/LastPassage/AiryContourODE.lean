/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

/-
Copyright Scott Armstrong
SPDX-License-Identifier: Apache-2.0
Adapted from Airy/Derivatives/{AiryEquation,Differentiate,GaussianMoments}.lean
at commit 9facc8a2301391f391fdee6c0897e3b1c270164c.
License: docs/directed-landscape/ARMSTRONG-APACHE-2.0.txt
-/
module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryContourFirstDerivative
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Airy contour ODE -/

@[expose] public section

namespace PathLaws
open Filter MeasureTheory Set
open scoped Topology
noncomputable section

private theorem quadratic_gaussian :
    Integrable (fun t : ℝ => (1 + |t|) ^ 2 * Real.exp (-(1 : ℝ) * t ^ 2)) := by
  -- Control the quadratic polynomial by the zeroth and second moments.
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := (1 : ℝ)) zero_lt_one
    (show (-1 : ℝ) < ((2 : ℕ) : ℝ) by norm_num)
  have h2 : Integrable (fun t : ℝ => |t| ^ 2 * Real.exp (-(1 : ℝ) * t ^ 2)) := by
    simpa only [Real.rpow_natCast, Real.norm_eq_abs, norm_mul, norm_pow,
      Real.norm_of_nonneg (Real.exp_pos _).le, abs_pow] using h.norm
  have hm := ((integrable_exp_neg_mul_sq zero_lt_one).add h2).const_mul 2
  refine hm.mono' (by fun_prop) (Eventually.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hp : (1 + |t|) ^ 2 ≤ 2 * (1 + |t| ^ 2) := by nlinarith [sq_nonneg (|t| - 1)]
  calc
    _ ≤ (2 * (1 + |t| ^ 2)) * Real.exp (-(1 : ℝ) * t ^ 2) :=
      mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
    _ = _ := by dsimp; ring

private theorem second_moment (x : ℝ) :
    Integrable (fun t : ℝ => (1 + (t : ℂ) * Complex.I) ^ 2 * airyVertical x 1 t) ∧
    HasDerivAt (fun y : ℝ => ∫ t : ℝ,
      -(1 + (t : ℂ) * Complex.I) * airyVertical y 1 t)
      (∫ t : ℝ, (1 + (t : ℂ) * Complex.I) ^ 2 * airyVertical x 1 t) x := by
  let C : ℝ := Real.exp (1 / 3 - x + 1)
  let bound : ℝ → ℝ := fun t => C * ((1 + |t|) ^ 2 * Real.exp (-(1 : ℝ) * t ^ 2))
  have hb : Integrable bound := quadratic_gaussian.const_mul C
  have hc (y : ℝ) : Continuous (fun t : ℝ =>
      -(1 + (t : ℂ) * Complex.I) * airyVertical y 1 t) := by
    unfold airyVertical airyEntire
    fun_prop
  have hc2 (y : ℝ) : Continuous (fun t : ℝ =>
      (1 + (t : ℂ) * Complex.I) ^ 2 * airyVertical y 1 t) := by
    unfold airyVertical airyEntire
    fun_prop
  have hbound (t y : ℝ) (hy : y ∈ Metric.ball x 1) :
      ‖(1 + (t : ℂ) * Complex.I) ^ 2 * airyVertical y 1 t‖ ≤ bound t := by
    -- The neighborhood changes only the constant in the Gaussian estimate.
    have hy' : |y - x| < 1 := by simpa only [Metric.mem_ball, Real.dist_eq] using hy
    have hz : ‖(1 : ℂ) + (t : ℂ) * Complex.I‖ ≤ 1 + |t| := by
      simpa only [norm_one, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs] using norm_add_le (1 : ℂ) ((t : ℂ) * Complex.I)
    rw [norm_mul, norm_pow, norm_airyVertical]
    have he : Real.exp (1 ^ 3 / 3 - y * 1 - 1 * t ^ 2) ≤
        C * Real.exp (-(1 : ℝ) * t ^ 2) := by
      dsimp [C]
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have := neg_abs_le (y - x)
      nlinarith
    calc
      _ ≤ (1 + |t|) ^ 2 * (C * Real.exp (-(1 : ℝ) * t ^ 2)) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz _) he (Real.exp_pos _).le (by positivity)
      _ = bound t := by dsimp [bound]; ring
  have hp (y t : ℝ) : HasDerivAt (fun v : ℝ =>
      -(1 + (t : ℂ) * Complex.I) * airyVertical v 1 t)
      ((1 + (t : ℂ) * Complex.I) ^ 2 * airyVertical y 1 t) y := by
    -- Differentiate the first spectral moment pointwise.
    let z : ℂ := 1 + (t : ℂ) * Complex.I
    have h : HasDerivAt (fun w : ℂ => ((1 / 3 : ℝ) : ℂ) * z ^ 3 - w * z)
        (-z) (y : ℂ) := by
      simpa only [id_eq, one_mul, zero_sub] using
        ((hasDerivAt_id (y : ℂ)).mul_const z).const_sub (((1 / 3 : ℝ) : ℂ) * z ^ 3)
    have hd := h.cexp.comp_ofReal |>.const_mul (-z)
    convert hd using 1 <;> simp only [airyVertical, airyEntire, Complex.ofReal_one, z]; ring
  -- Dominate the pointwise derivatives and differentiate under the integral.
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun y t => -(1 + (t : ℂ) * Complex.I) * airyVertical y 1 t)
    (F' := fun y t => (1 + (t : ℂ) * Complex.I) ^ 2 * airyVertical y 1 t)
    (bound := bound) (Metric.ball_mem_nhds x one_pos)
    (Eventually.of_forall fun y => (hc y).aestronglyMeasurable)
    (hasDerivAt_airyVertical_integral x).2.1 (hc2 x).aestronglyMeasurable
    (Eventually.of_forall hbound) hb (Eventually.of_forall fun t y _ => hp y t)
  exact ⟨hd.1, hd.2⟩

private theorem tangent_deriv (x t : ℝ) :
    HasDerivAt (airyVertical x 1)
      (Complex.I * ((1 + (t : ℂ) * Complex.I) ^ 2 - (x : ℂ)) * airyVertical x 1 t) t := by
  -- Differentiate the phase along the vertical line.
  have hz : HasDerivAt (fun s : ℝ => 1 + (s : ℂ) * Complex.I) Complex.I t := by
    simpa only [id_eq, Complex.ofReal_one, one_mul] using
      (((hasDerivAt_id t).ofReal_comp).mul_const Complex.I).const_add (1 : ℂ)
  have hd := (((hz.pow 3).div_const (3 : ℂ)).sub (hz.const_mul (x : ℂ))).cexp
  convert hd using 1
  · funext s
    simp only [airyVertical, airyEntire, Complex.ofReal_one, Pi.sub_apply, Pi.pow_apply]
    congr 1; norm_num; ring
  · simp only [airyVertical, airyEntire, Complex.ofReal_one, Pi.sub_apply, Pi.pow_apply]
    norm_num
    have he : (1 / 3 : ℂ) * (1 + (t : ℂ) * Complex.I) ^ 3 =
        (1 + (t : ℂ) * Complex.I) ^ 3 / 3 := by norm_num; ring
    rw [he]
    ring

private theorem endpoint_decay (x : ℝ) :
    Tendsto (airyVertical x 1) atTop (𝓝 0) ∧
      Tendsto (fun R : ℝ => airyVertical x 1 (-R)) atTop (𝓝 0) := by
  -- The norm of the exponential is a Gaussian at both ends.
  have hnorm (t : ℝ) : ‖airyVertical x 1 t‖ = Real.exp (1 / 3 - t ^ 2 - x) := by
    rw [norm_airyVertical]
    congr 1; ring
  have hs : Tendsto (fun R : ℝ => R ^ 2) atTop atTop := tendsto_pow_atTop two_ne_zero
  have he : Tendsto (fun R : ℝ => Real.exp (1 / 3 - R ^ 2 - x)) atTop (𝓝 0) := by
    apply Real.tendsto_exp_atBot.comp
    refine tendsto_atBot.2 fun M => ?_
    filter_upwards [hs.eventually_ge_atTop (1 / 3 - x - M)] with R hR
    linarith
  constructor
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [hnorm] using he
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [hnorm, neg_sq] using he

private theorem moment_identity (x : ℝ) :
    (∫ t : ℝ, (1 + (t : ℂ) * Complex.I) ^ 2 * airyVertical x 1 t) =
      (x : ℂ) * ∫ t : ℝ, airyVertical x 1 t := by
  let f : ℝ → ℂ := fun t => (1 + (t : ℂ) * Complex.I) ^ 2 * airyVertical x 1 t
  let g : ℝ → ℂ := airyVertical x 1
  let tangent : ℝ → ℂ := fun t => Complex.I * (f t - (x : ℂ) * g t)
  have hf : Integrable f := (second_moment x).1
  have hg : Integrable g := integrable_airyVertical x zero_lt_one
  have ht : Integrable tangent := (hf.sub (hg.const_mul (x : ℂ))).const_mul _
  -- Integrate the tangential derivative on symmetric finite intervals.
  have hfull : Tendsto (fun R : ℝ => ∫ t in -R..R, tangent t) atTop
      (𝓝 (∫ t, tangent t)) :=
    intervalIntegral_tendsto_integral ht tendsto_neg_atTop_atBot tendsto_id
  obtain ⟨hpos, hneg⟩ := endpoint_decay x
  have hends : Tendsto (fun R : ℝ => airyVertical x 1 R - airyVertical x 1 (-R))
      atTop (𝓝 0) := by simpa only [sub_zero] using hpos.sub hneg
  have hzero := hends.congr fun R =>
    (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => by convert tangent_deriv x t using 1; dsimp [tangent, f, g]; ring)
      ht.intervalIntegrable).symm
  have h : ∫ t, tangent t = 0 := tendsto_nhds_unique hfull hzero
  -- Passing to the limit identifies the two spectral moments.
  dsimp only [tangent] at h
  rw [integral_const_mul, integral_sub hf (hg.const_mul (x : ℂ)), integral_const_mul] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left Complex.I_ne_zero)

/-- Armstrong's `Airy/Derivatives/AiryEquation.lean`, with the physical contour
and normalization of `hasDerivAt_airyContour_physical`. The zeroth, first and
second integrands are integrable, and the derivative of the first derivative is
`x` times the same contour. -/
private theorem hasDerivAt_deriv_airyContour (x : ℝ) :
    Integrable (fun t : ℝ => (airyVertical x 1 t).re) ∧
    Integrable (fun t : ℝ => (-(1 + (t : ℂ) * Complex.I) * airyVertical x 1 t).re) ∧
    Integrable (fun t : ℝ => ((1 + (t : ℂ) * Complex.I)^2 * airyVertical x 1 t).re) ∧
    HasDerivAt (deriv (fun y : ℝ => (2 * Real.pi)⁻¹ * ∫ t : ℝ, (airyVertical y 1 t).re))
      (x * ((2 * Real.pi)⁻¹ * ∫ t : ℝ, (airyVertical x 1 t).re)) x := by
  obtain ⟨h0, h1, _⟩ := hasDerivAt_airyContour x
  obtain ⟨h2, hd⟩ := second_moment x
  refine ⟨h0, h1, h2.re, ?_⟩
  -- The accepted first derivative gives the function to differentiate.
  have heq : deriv (fun y : ℝ => (2 * Real.pi)⁻¹ * ∫ t : ℝ, (airyVertical y 1 t).re) =
      fun y : ℝ => (2 * Real.pi)⁻¹ * ∫ t : ℝ,
        (-(1 + (t : ℂ) * Complex.I) * airyVertical y 1 t).re :=
    funext fun y => (hasDerivAt_airyContour y).2.2.deriv
  rw [heq]
  have hr := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd).const_mul ((2 * Real.pi)⁻¹)
  have hfirst (y : ℝ) : (∫ t : ℝ, (-(1 + (t : ℂ) * Complex.I) * airyVertical y 1 t).re) =
      (∫ t : ℝ, -(1 + (t : ℂ) * Complex.I) * airyVertical y 1 t).re :=
    integral_re (hasDerivAt_airyVertical_integral y).2.1
  simp_rw [hfirst]
  have hval : (2 * Real.pi)⁻¹ * (∫ t : ℝ,
      (1 + (t : ℂ) * Complex.I)^2 * airyVertical x 1 t).re =
      x * ((2 * Real.pi)⁻¹ * ∫ t : ℝ, (airyVertical x 1 t).re) := by
    rw [moment_identity, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      ]
    have hi := integral_re (integrable_airyVertical x zero_lt_one)
    change (∫ t : ℝ, (airyVertical x 1 t).re) = (∫ t : ℝ, airyVertical x 1 t).re at hi
    rw [hi]
    ring
  rw [← hval]
  simpa only [Function.comp_def, Complex.reCLM_apply] using hr


/-- Armstrong's `Airy/Derivatives/AiryEquation.lean`: the physical unit
contour satisfies the Airy equation, with integrability of its first three
spectral moments and the normalization of `hasDerivAt_airyContour_physical`. -/
theorem hasDerivAt_deriv_airyContour_physical (x : ℝ) :
    Integrable (fun t : ℝ => (Complex.exp ((1 + (t : ℂ) * Complex.I)^3 / 3 -
      (x : ℂ) * (1 + (t : ℂ) * Complex.I))).re) ∧
    Integrable (fun t : ℝ => (-(1 + (t : ℂ) * Complex.I) *
      Complex.exp ((1 + (t : ℂ) * Complex.I)^3 / 3 -
      (x : ℂ) * (1 + (t : ℂ) * Complex.I))).re) ∧
    Integrable (fun t : ℝ => ((1 + (t : ℂ) * Complex.I)^2 *
      Complex.exp ((1 + (t : ℂ) * Complex.I)^3 / 3 -
      (x : ℂ) * (1 + (t : ℂ) * Complex.I))).re) ∧
    HasDerivAt (deriv (fun y : ℝ => (2 * Real.pi)⁻¹ * ∫ t : ℝ,
      (Complex.exp ((1 + (t : ℂ) * Complex.I)^3 / 3 -
      (y : ℂ) * (1 + (t : ℂ) * Complex.I))).re))
      (x * ((2 * Real.pi)⁻¹ * ∫ t : ℝ,
      (Complex.exp ((1 + (t : ℂ) * Complex.I)^3 / 3 -
      (x : ℂ) * (1 + (t : ℂ) * Complex.I))).re)) x := by
  -- Rewrite the accepted unit line in the physical contour notation.
  have hv (y : ℝ) : airyVertical y 1 = fun t : ℝ => Complex.exp
      ((1 + (t : ℂ) * Complex.I)^3 / 3 - (y : ℂ) * (1 + (t : ℂ) * Complex.I)) := by
    funext t
    simp only [airyVertical, airyEntire, Complex.ofReal_one]
    congr 1
    norm_num
    ring
  simpa only [hv] using hasDerivAt_deriv_airyContour x

end
end PathLaws
