/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

/-
Copyright 2026 Yuchen Liao
SPDX-License-Identifier: Apache-2.0
Adapted from SixVertexJams/AiryDecay.lean at commit
f8bbc66a5d513a59247c13ac9effc37bc0d7af61. Local changes: use the
Hermite contour convention and expose its real-part formula.
License: docs/airy-line-uniqueness/UPSTREAM-APACHE-2.0.txt
-/
module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Airy contour shift -/

@[expose] public section

namespace PathLaws
open MeasureTheory Set Filter Complex
open scoped Topology Interval
noncomputable section

/-- The contour integrand `AiryKernel.airyEntire`. -/
def airyEntire (x : ℝ) (z : ℂ) : ℂ := Complex.exp (((1 / 3 : ℝ) : ℂ) * z ^ 3 - (x : ℂ) * z)
/-- The vertical contour parametrization `AiryKernel.airyVertical`. -/
def airyVertical (x c u : ℝ) : ℂ := airyEntire x ((c : ℂ) + (u : ℂ) * Complex.I)
/-- Gaussian norm of the contour integrand, from `AiryDecay.norm_airyVertical`. -/
theorem norm_airyVertical (x c u : ℝ) : ‖airyVertical x c u‖ =
    Real.exp (c ^ 3 / 3 - x * c - c * u ^ 2) := by
  -- Expand the cubic phase to obtain the Gaussian norm.
  rw [airyVertical, airyEntire, Complex.norm_exp, pow_succ, pow_two]
  congr 1
  simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im]
  ring

/-- Absolute contour integrability from `AiryDecay.integrable_airyVertical`. -/
theorem integrable_airyVertical (x : ℝ) {c : ℝ} (hc : 0 < c) : Integrable (airyVertical x c) := by
  -- Dominate the continuous contour integrand by a Gaussian.
  have h : Continuous (airyVertical x c) := by unfold airyVertical airyEntire; fun_prop
  apply ((integrable_exp_neg_mul_sq hc).const_mul (Real.exp (c ^ 3 / 3 - x * c))).mono'
    h.aestronglyMeasurable
  filter_upwards with u
  rw [norm_airyVertical, show c ^ 3 / 3 - x * c - c * u ^ 2 = c ^ 3 / 3 - x * c + -c * u ^ 2 by
    ring,
    Real.exp_add]

private theorem tendsto_airyHorizontal (x : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (sgn : ℝ)
    (hsgn : sgn ^ 2 = 1) :
    (∀ T : ℝ, IntervalIntegrable (fun r => airyVertical x r (sgn * T)) volume a b) ∧
    Tendsto (fun T : ℝ => ∫ r in a..b, airyVertical x r (sgn * T)) atTop (𝓝 0) := by
  refine ⟨fun T => ?_, ?_⟩
  · have h : Continuous (fun r : ℝ => airyVertical x r (sgn * T)) := by
      unfold airyVertical airyEntire
      fun_prop
    exact h.intervalIntegrable _ _
  -- Bound the horizontal sides uniformly by a decaying Gaussian.
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image
    (show ContinuousOn (fun u : ℝ => u ^ 3 / 3 - x * u) (Icc a b) by fun_prop)
  have hLe (T : ℝ) : ‖∫ r in a..b, airyVertical x r (sgn * T)‖ ≤
      Real.exp (M - a * T ^ 2) * |b - a| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro r hr
    rw [uIoc_of_le hab] at hr
    have hh := hM (mem_image_of_mem (fun r : ℝ => r ^ 3 / 3 - x * r) (Ioc_subset_Icc_self hr))
    rw [norm_airyVertical, mul_pow, hsgn, one_mul]
    exact Real.exp_le_exp.mpr (sub_le_sub hh (mul_le_mul_of_nonneg_right hr.1.le (sq_nonneg T)))
  apply squeeze_zero_norm hLe
  have hA : Tendsto (fun T : ℝ => a * T ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).const_mul_atTop ha
  have hB : Tendsto (fun T : ℝ => M - a * T ^ 2) atTop atBot := by
    simpa only [sub_eq_add_neg, Function.comp_def] using tendsto_atBot_add_const_left _ M
      (tendsto_neg_atTop_atBot.comp hA)
  simpa only [zero_mul, Function.comp_def] using (Real.tendsto_exp_atBot.comp hB).mul_const |b - a|

/-- Positive contour shifts agree by `AiryDecay.integral_airyVertical_eq`;
the equality is the second projection of the second projection. -/
theorem integral_airyVertical_eq (x : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (airyVertical x a) ∧ Integrable (airyVertical x b) ∧
    (∫ t : ℝ, airyVertical x a t) = ∫ t : ℝ, airyVertical x b t := by
  refine ⟨integrable_airyVertical x ha, integrable_airyVertical x hb, ?_⟩
  -- Order the offsets, then integrate around a rectangle.
  suffices h : ∀ {c d : ℝ}, 0 < c → c ≤ d → (∫ t : ℝ, airyVertical x c t) = ∫ t : ℝ, airyVertical x
    d t by
    rcases le_total a b with h₁ | h₁
    · exact h ha h₁
    · exact (h hb h₁).symm
  intro c d hc hcd
  have hd : 0 < d := hc.trans_le hcd
  let Hminus (T : ℝ) := ∫ u in c..d, airyVertical x u (-T)
  let Hplus (T : ℝ) := ∫ u in c..d, airyVertical x u T
  let Vc (T : ℝ) := ∫ u in -T..T, airyVertical x c u
  let Vd (T : ℝ) := ∫ u in -T..T, airyVertical x d u
  have hHol : Differentiable ℂ (airyEntire x) := by unfold airyEntire; fun_prop
  have hRect (T : ℝ) : Hminus T - Hplus T + I • Vd T - I • Vc T = 0 := by
    simpa only [Hminus, Hplus, Vc, Vd, airyVertical] using
      Complex.integral_boundary_rect_eq_zero_of_differentiableOn (airyEntire x) (⟨c, -T⟩ : ℂ)
        (⟨d, T⟩ : ℂ) hHol.differentiableOn
  -- The horizontal sides vanish and the vertical sides converge absolutely.
  have h₁ : Tendsto Hminus atTop (𝓝 0) := by
    simpa only [Hminus, neg_one_mul] using (tendsto_airyHorizontal x hc hcd (-1) (by norm_num)).2
  have h₂ : Tendsto Hplus atTop (𝓝 0) := by
    simpa only [Hplus, one_mul] using (tendsto_airyHorizontal x hc hcd 1 (by norm_num)).2
  have h₃ : Tendsto Vd atTop (𝓝 (∫ t : ℝ, airyVertical x d t)) :=
    intervalIntegral_tendsto_integral (integrable_airyVertical x hd) tendsto_neg_atTop_atBot
      tendsto_id
  have h₄ : Tendsto Vc atTop (𝓝 (∫ t : ℝ, airyVertical x c t)) :=
    intervalIntegral_tendsto_integral (integrable_airyVertical x hc) tendsto_neg_atTop_atBot
      tendsto_id
  have hlim := ((h₁.sub h₂).add (h₃.const_smul I)).sub (h₄.const_smul I)
  have hz : I • (∫ t : ℝ, airyVertical x d t) - I • (∫ t : ℝ, airyVertical x c t) = 0 := by
    simpa only [sub_self, zero_add] using tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun T
      => (hRect T).symm)
  rw [← smul_sub, smul_eq_mul, mul_eq_zero] at hz
  exact (sub_eq_zero.mp (hz.resolve_left I_ne_zero)).symm

/-- The physical Airy contour integral is independent of its positive offset,
by the rectangle argument in Yuchen Liao's `AiryDecay.integral_airyVertical_eq`.
The contour equality is the second projection of the second projection. -/
theorem airyContour_shift (x : ℝ) {c : ℝ} (hc : 0 < c) :
    Integrable (fun t : ℝ => (Complex.exp (((c : ℂ) + (t : ℂ) * Complex.I)^3 / 3 -
      (x : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I))).re) ∧
    Integrable (fun t : ℝ => (Complex.exp ((1 + (t : ℂ) * Complex.I)^3 / 3 -
      (x : ℂ) * (1 + (t : ℂ) * Complex.I))).re) ∧
    (∫ t : ℝ, (Complex.exp ((1 + (t : ℂ) * Complex.I)^3 / 3 -
      (x : ℂ) * (1 + (t : ℂ) * Complex.I))).re) =
    ∫ t : ℝ, (Complex.exp (((c : ℂ) + (t : ℂ) * Complex.I)^3 / 3 -
      (x : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I))).re := by
  -- Both vertical lines are integrable, and their complex integrals agree.
  have h (a : ℝ) : airyVertical x a = fun t : ℝ => Complex.exp
      (((a : ℂ) + (t : ℂ) * Complex.I)^3 / 3 -
        (x : ℂ) * ((a : ℂ) + (t : ℂ) * Complex.I)) := by
    funext t
    simp only [airyVertical, airyEntire]
    congr 1
    norm_num
    ring
  have hi (a : ℝ) (ha : 0 < a) :
      Integrable (fun t : ℝ => (airyVertical x a t).re) := by
    exact (integrable_airyVertical x ha).re
  have he : (∫ t : ℝ, (airyVertical x 1 t).re) =
      ∫ t : ℝ, (airyVertical x c t).re := by
    change (∫ t : ℝ, RCLike.re (airyVertical x 1 t)) =
      ∫ t : ℝ, RCLike.re (airyVertical x c t)
    rw [integral_re (integrable_airyVertical x zero_lt_one),
      integral_re (integrable_airyVertical x hc), (integral_airyVertical_eq x zero_lt_one hc).2.2]
  exact ⟨by simpa only [h] using hi c hc,
    by simpa only [h, Complex.ofReal_one] using hi 1 zero_lt_one,
    by simpa only [h, Complex.ofReal_one] using he⟩

/-- The physical Airy contour has every positive exponential bound, as in
`AiryDecay.exists_ai_exp_bound`; the Gaussian majorant is integrable. -/
theorem exists_airyContour_exp_bound {c : ℝ} (hc : 0 < c) :
    Integrable (fun u : ℝ => Real.exp (-c * u ^ 2)) ∧
    (∀ x : ℝ, Integrable (airyVertical x 1) ∧ Integrable (airyVertical x c)) ∧
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ,
      |(∫ t : ℝ, airyVertical x 1 t).re / (2 * Real.pi)| ≤ K * Real.exp (-c * x) := by
  -- The norm on the shifted line is an integrable Gaussian.
  refine ⟨integrable_exp_neg_mul_sq hc, fun x => ⟨integrable_airyVertical x zero_lt_one,
    integrable_airyVertical x hc⟩, ?_⟩
  let G := ∫ u : ℝ, Real.exp (-c * u ^ 2)
  let K := Real.exp (c ^ 3 / 3) * G / (2 * Real.pi)
  have hG : 0 ≤ G := integral_nonneg fun _ => Real.exp_nonneg _
  have hPi : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  refine ⟨K, div_nonneg (mul_nonneg (Real.exp_nonneg _) hG) hPi.le, ?_⟩
  intro x
  -- Shift the contour and integrate the exact norm.
  rw [(integral_airyVertical_eq x zero_lt_one hc).2.2, abs_div, abs_of_pos hPi]
  calc
    _ ≤ (∫ t : ℝ, ‖airyVertical x c t‖) / (2 * Real.pi) :=
      div_le_div_of_nonneg_right ((Complex.abs_re_le_norm _).trans (norm_integral_le_integral_norm
        _)) hPi.le
    _ = _ := by
      simp_rw [norm_airyVertical, show ∀ u : ℝ, c ^ 3 / 3 - x * c - c * u ^ 2 =
        (c ^ 3 / 3 + -(c * x)) + -(c * u ^ 2) from fun _ => by ring, Real.exp_add, ← neg_mul]
      rw [integral_const_mul]
      dsimp [K, G]
      ring

end
end PathLaws
