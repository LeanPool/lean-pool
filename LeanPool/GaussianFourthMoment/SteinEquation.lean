/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

/- Modified by Lean Pool contributors when importing this project. -/

/- Ported from PaperLib, release v4.36.0.
https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Probability/SteinMethod/NormalEquation/Basic.lean
-/

public import Mathlib.Probability.Distributions.Gaussian.Real

import TauCeti.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# The normal Stein equation

This file defines the Stein operator of the standard Gaussian measure on `ℝ` and the canonical
solution of the Stein equation for a test function `h`. It proves that this solution is `C¹` and
solves the equation when `h` is continuous and integrable, that bounded solutions are unique, and
that the solution and its derivative are bounded when `h` is bounded.

## Main declarations

* `ProbabilityTheory.normalSteinOp`, `ProbabilityTheory.normalSteinSol`: the Stein operator and the
  canonical solution.
* `ProbabilityTheory.normalSteinSol_eq_inv_gaussianPDFReal_mul_integral`,
  `ProbabilityTheory.normalSteinSol_eq_neg_exp_mul_setIntegral_Ioi`: formulas for the solution with
  the lower and the upper tail.
* `ProbabilityTheory.hasDerivAt_normalSteinSol`, `ProbabilityTheory.contDiff_one_normalSteinSol`,
  `ProbabilityTheory.normalSteinOp_normalSteinSol`: derivative and regularity of the solution, and
  the Stein equation.
* `ProbabilityTheory.eq_of_normalSteinOp_eq_of_bounded`: uniqueness of bounded differentiable
  solutions.
* `ProbabilityTheory.mul_exp_setIntegral_Ioi_exp_neg_half_sq_le_one`,
  `ProbabilityTheory.exp_mul_setIntegral_Ioi_exp_neg_half_sq_le_sqrt_pi_div_two`,
  `ProbabilityTheory.neg_mul_exp_setIntegral_Iic_exp_neg_half_sq_le_one`,
  `ProbabilityTheory.exp_mul_setIntegral_Iic_exp_neg_half_sq_le_sqrt_pi_div_two`: bounds for the
  Gaussian tails.
* `ProbabilityTheory.abs_normalSteinSol_le_of_abs_sub_integral_le`,
  `ProbabilityTheory.abs_mul_normalSteinSol_le_of_abs_sub_integral_le`,
  `ProbabilityTheory.abs_deriv_normalSteinSol_le_of_abs_sub_integral_le`: bounds for the solution
  `f`, for `x * f x` and for the derivative of `f` in terms of a bound for `h - ∫ h`.
* `ProbabilityTheory.abs_normalSteinSol_le_of_abs_le`,
  `ProbabilityTheory.abs_deriv_normalSteinSol_le_of_abs_le`,
  `ProbabilityTheory.abs_deriv_normalSteinSol_le_of_mem_Icc`: the same kind of bounds when
  `|h| ≤ B`, and a derivative bound when `h` takes values in an interval.
* `ProbabilityTheory.contDiff_one_normalSteinSol_of_lipschitzWith`,
  `ProbabilityTheory.normalSteinOp_normalSteinSol_of_lipschitzWith`: regularity and the Stein
  equation for a Lipschitz test function.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Real Set
open scoped ContDiff NNReal Topology

namespace ProbabilityTheory
/-! ### Gaussian Stein Operator and Canonical Normal Stein Solution -/
section Definitions

/-- The standard normal Stein differential operator `𝒜` associated with `gaussianReal 0 1`. -/
def normalSteinOp (f : ℝ → ℝ) (x : ℝ) : ℝ := deriv f x - x * f x

/-- Pointwise evaluation of `normalSteinOp f` at `x : ℝ`. -/
@[simp, grind =] theorem normalSteinOp_apply (f : ℝ → ℝ) (x : ℝ) :
    normalSteinOp f x = deriv f x - x * f x := rfl

/-- The canonical normal Stein solution `f_h : ℝ → ℝ` associated with `h : ℝ → ℝ`. -/
def normalSteinSol (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  exp (x ^ 2 / 2) * ∫ u in Iic x, (h u - ∫ z, h z ∂gaussianReal 0 1) * exp (-(u ^ 2 / 2))

/-- Pointwise evaluation of `normalSteinSol h` at `x : ℝ`. -/
@[simp, grind =] theorem normalSteinSol_apply (h : ℝ → ℝ) (x : ℝ) :
    normalSteinSol h x = exp (x ^ 2 / 2) *
      ∫ u in Iic x, (h u - ∫ z, h z ∂gaussianReal 0 1) * exp (-(u ^ 2 / 2)) := rfl
private lemma pull_gaussianPDFReal_const {s : Set ℝ} (hs : MeasurableSet s) (f : ℝ → ℝ) :
    (∫ u in s, f u * gaussianPDFReal 0 1 u) =
      (sqrt (2 * π))⁻¹ * ∫ u in s, f u * exp (-(u ^ 2 / 2)) := by
  simp_rw [TauCeti.Probability.gaussianPDFReal_zero_one, ← integral_const_mul]
  exact setIntegral_congr_fun hs fun _ _ ↦ by ring

/-- Density representation of `normalSteinSol` via `gaussianPDFReal 0 1`. -/
theorem normalSteinSol_eq_inv_gaussianPDFReal_mul_integral (h : ℝ → ℝ) (x : ℝ) :
    normalSteinSol h x = (gaussianPDFReal 0 1 x)⁻¹ *
      ∫ u in Iic x, (h u - ∫ z, h z ∂gaussianReal 0 1) * gaussianPDFReal 0 1 u := by
  have hc : (sqrt (2 * π))⁻¹ ≠ 0 := inv_ne_zero (sqrt_pos.mpr (by positivity)).ne'
  rw [pull_gaussianPDFReal_const measurableSet_Iic, TauCeti.Probability.gaussianPDFReal_zero_one,
    mul_inv, inv_inv, exp_neg, inv_inv, normalSteinSol_apply]; field_simp [hc]
private lemma integrable_exp_neg_half_sq : Integrable (fun u : ℝ ↦ exp (-(u ^ 2 / 2))) volume :=
  (integrable_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by positivity)).congr
    (ae_of_all _ fun _ ↦ by ring_nf)
private lemma integrable_gaussianReal_iff_exp_neg_half_sq {g : ℝ → ℝ} :
    Integrable g (gaussianReal 0 1) ↔ Integrable (fun u ↦ g u * exp (-(u ^ 2 / 2))) volume := by
  rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul one_ne_zero]
  have hc : (sqrt (2 * π))⁻¹ ≠ 0 := inv_ne_zero (sqrt_pos.mpr (by positivity)).ne'
  exact ⟨fun hg ↦ (hg.const_mul (sqrt (2 * π))).congr (ae_of_all _ fun u ↦ by
      simp only [TauCeti.Probability.gaussianPDFReal_zero_one, smul_eq_mul]; field_simp [hc]),
    fun hg ↦ (hg.const_mul (sqrt (2 * π))⁻¹).congr (ae_of_all _ fun u ↦ by
      simp only [TauCeti.Probability.gaussianPDFReal_zero_one, smul_eq_mul]; ring)⟩

/-- Multiplying `h` by a constant scales `normalSteinSol` by the same constant. -/
theorem normalSteinSol_const_mul (c : ℝ) (h : ℝ → ℝ) (x : ℝ) :
    normalSteinSol (fun u ↦ c * h u) x = c * normalSteinSol h x := by
  simp only [normalSteinSol_apply, integral_const_mul]
  rw [show (fun u ↦ (c * h u - c * ∫ z, h z ∂gaussianReal 0 1) * exp (-(u ^ 2 / 2))) =
    fun u ↦ c * ((h u - ∫ z, h z ∂gaussianReal 0 1) * exp (-(u ^ 2 / 2))) from
    funext fun _ ↦ by ring, integral_const_mul]; ring

/-- Negating `h` negates `normalSteinSol`. -/
theorem normalSteinSol_neg (h : ℝ → ℝ) (x : ℝ) : normalSteinSol (-h) x = -normalSteinSol h x := by
  rw [show (-h : ℝ → ℝ) = fun u ↦ (-1 : ℝ) * h u from funext fun _ ↦ by simp,
    normalSteinSol_const_mul, neg_one_mul]

/-- `normalSteinSol` is additive on `gaussianReal 0 1`-integrable functions. -/
theorem normalSteinSol_add {h₁ h₂ : ℝ → ℝ}
    (hh₁ : Integrable h₁ (gaussianReal 0 1)) (hh₂ : Integrable h₂ (gaussianReal 0 1)) (x : ℝ) :
    normalSteinSol (fun u ↦ h₁ u + h₂ u) x = normalSteinSol h₁ x + normalSteinSol h₂ x := by
  have hi₁ : Integrable (fun u ↦ (h₁ u - ∫ z, h₁ z ∂gaussianReal 0 1) * exp (-(u ^ 2 / 2))) :=
    integrable_gaussianReal_iff_exp_neg_half_sq.mp (hh₁.sub (integrable_const _))
  have hi₂ : Integrable (fun u ↦ (h₂ u - ∫ z, h₂ z ∂gaussianReal 0 1) * exp (-(u ^ 2 / 2))) :=
    integrable_gaussianReal_iff_exp_neg_half_sq.mp (hh₂.sub (integrable_const _))
  simp only [normalSteinSol_apply, integral_add hh₁ hh₂]
  rw [← mul_add, ← integral_add hi₁.integrableOn hi₂.integrableOn]; congr 1; congr with u; ring

/-- `normalSteinSol` commutes with subtraction on `gaussianReal 0 1`-integrable functions. -/
theorem normalSteinSol_sub {h₁ h₂ : ℝ → ℝ}
    (hh₁ : Integrable h₁ (gaussianReal 0 1)) (hh₂ : Integrable h₂ (gaussianReal 0 1)) (x : ℝ) :
    normalSteinSol (fun u ↦ h₁ u - h₂ u) x = normalSteinSol h₁ x - normalSteinSol h₂ x := by
  rw [show (fun u ↦ h₁ u - h₂ u) = fun u ↦ h₁ u + (-h₂) u from funext fun _ ↦ sub_eq_add_neg _ _,
    normalSteinSol_add hh₁ hh₂.neg, normalSteinSol_neg, sub_eq_add_neg]
end Definitions
/-! ### Two-Sided Tail Representation, Exact ODE Solution, and Gaussian Mills Bounds -/
section TailODEAndMills

/-- Two-sided Gaussian tail balance for every `gaussianReal 0 1`-integrable `h`. -/
theorem setIntegral_Iic_sub_integral_gaussianPDFReal_eq_neg_Ioi {h : ℝ → ℝ}
    (hh : Integrable h (gaussianReal 0 1)) (x : ℝ) :
    (∫ u in Iic x, (h u - ∫ z, h z ∂gaussianReal 0 1) * gaussianPDFReal 0 1 u) =
      -∫ u in Ioi x, (h u - ∫ z, h z ∂gaussianReal 0 1) * gaussianPDFReal 0 1 u := by
  have hint : Integrable (fun u ↦ (h u - ∫ z, h z ∂gaussianReal 0 1) * gaussianPDFReal 0 1 u) :=
    ((TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      (μ := 0) (v := 1) one_ne_zero).mp
      (hh.sub (integrable_const (∫ z, h z ∂gaussianReal 0 1)))).congr
      (ae_of_all _ fun _ ↦ by simp [mul_comm])
  have hsum := integral_add_compl (s := Iic x) measurableSet_Iic hint
  have htot : (∫ u, (h u - ∫ z, h z ∂gaussianReal 0 1) * gaussianPDFReal 0 1 u) = 0 := by
    rw [show (fun u ↦ (h u - ∫ z, h z ∂gaussianReal 0 1) * gaussianPDFReal 0 1 u) =
      fun u ↦ gaussianPDFReal 0 1 u • (h u - ∫ z, h z ∂gaussianReal 0 1) from
      funext fun _ ↦ by simp [mul_comm], ← integral_gaussianReal_eq_integral_smul one_ne_zero,
      integral_sub hh (integrable_const _), integral_const]; simp
  rw [compl_Iic, htot] at hsum; linarith

/-- Upper-tail representation of `normalSteinSol h` for `gaussianReal 0 1`-integrable `h`. -/
theorem normalSteinSol_eq_neg_exp_mul_setIntegral_Ioi {h : ℝ → ℝ}
    (hh : Integrable h (gaussianReal 0 1)) (x : ℝ) :
    normalSteinSol h x = -exp (x ^ 2 / 2) *
      ∫ u in Ioi x, (h u - ∫ z, h z ∂gaussianReal 0 1) * exp (-(u ^ 2 / 2)) := by
  have hc : (sqrt (2 * π))⁻¹ ≠ 0 := inv_ne_zero (sqrt_pos.mpr (by positivity)).ne'
  rw [normalSteinSol_eq_inv_gaussianPDFReal_mul_integral,
    setIntegral_Iic_sub_integral_gaussianPDFReal_eq_neg_Ioi hh,
    pull_gaussianPDFReal_const measurableSet_Ioi, TauCeti.Probability.gaussianPDFReal_zero_one,
    mul_inv, inv_inv, exp_neg, inv_inv]; field_simp [hc]
private lemma hasDerivAt_setIntegral_Iic_of_integrableOn {f : ℝ → ℝ} {x : ℝ}
    (hf : IntegrableOn f (Iic (x + 1)) volume) (hcont : ContinuousAt f x) :
    HasDerivAt (fun y ↦ ∫ u in Iic y, f u) (f x) x := by
  have hca : ContinuousAt ((Iic (x + 1)).indicator f) x :=
    hcont.congr_of_eventuallyEq (Filter.mem_of_superset (Iio_mem_nhds (lt_add_one x))
      fun w (hw : w < x + 1) ↦ indicator_of_mem (mem_Iic.mpr hw.le) f)
  have hd := (((integrable_indicator_iff measurableSet_Iic).mpr hf).integrableOn
    (s := Ioi (x - 1))).hasDerivAt_integral_Ioi hca (sub_one_lt x)
  rw [indicator_of_mem (mem_Iic.mpr (lt_add_one x).le)] at hd
  refine ((hd.const_sub (∫ w in Iic (x + 1), f w)).congr_of_eventuallyEq ?_).congr_deriv (neg_neg _)
  filter_upwards [Iio_mem_nhds (lt_add_one x)] with s (hs : s < x + 1)
  have h1 := setIntegral_sdiff measurableSet_Iic hf (Iic_subset_Iic.mpr hs.le)
  rw [show Iic (x + 1) \ Iic s = Ioi s ∩ Iic (x + 1) by
    ext w; simp only [Set.mem_sdiff, mem_Iic, not_le, mem_inter_iff, mem_Ioi]; tauto,
    ← setIntegral_indicator measurableSet_Iic] at h1; linarith

/-- Exact derivative of `normalSteinSol h` for continuous `gaussianReal 0 1`-integrable `h`. -/
theorem hasDerivAt_normalSteinSol {h : ℝ → ℝ} (hcont : Continuous h)
    (hh : Integrable h (gaussianReal 0 1)) (x : ℝ) :
    HasDerivAt (normalSteinSol h)
      (x * normalSteinSol h x + (h x - ∫ z, h z ∂gaussianReal 0 1)) x := by
  let g : ℝ → ℝ := fun u ↦ (h u - ∫ z, h z ∂gaussianReal 0 1) * exp (-(u ^ 2 / 2))
  have hg_int : Integrable g :=
    integrable_gaussianReal_iff_exp_neg_half_sq.mp (hh.sub (integrable_const _))
  have hd_exp : HasDerivAt (fun y : ℝ ↦ exp (y ^ 2 / 2)) (x * exp (x ^ 2 / 2)) x := by
    convert (((hasDerivAt_pow 2 x).div_const 2).exp) using 1; ring
  refine (hd_exp.mul (hasDerivAt_setIntegral_Iic_of_integrableOn hg_int.integrableOn
    (by dsimp only [g]; fun_prop : Continuous g).continuousAt)).congr_deriv ?_
  dsimp only [normalSteinSol, g]
  have hexp : exp (x ^ 2 / 2) * exp (-(x ^ 2 / 2)) = 1 := by
    rw [← exp_add, add_neg_cancel, exp_zero]
  linear_combination (h x - ∫ z, h z ∂gaussianReal 0 1) * hexp

/-- For continuous `gaussianReal 0 1`-integrable `h`, `normalSteinSol h` is differentiable. -/
theorem differentiable_normalSteinSol {h : ℝ → ℝ} (hcont : Continuous h)
    (hh : Integrable h (gaussianReal 0 1)) : Differentiable ℝ (normalSteinSol h) :=
  fun x ↦ (hasDerivAt_normalSteinSol hcont hh x).differentiableAt

/-- Explicit formula for `deriv (normalSteinSol h) x` for continuous `γ`-integrable `h`. -/
theorem deriv_normalSteinSol {h : ℝ → ℝ} (hcont : Continuous h)
    (hh : Integrable h (gaussianReal 0 1)) (x : ℝ) :
    deriv (normalSteinSol h) x = x * normalSteinSol h x + (h x - ∫ z, h z ∂gaussianReal 0 1) :=
  (hasDerivAt_normalSteinSol hcont hh x).deriv

/-- For continuous `gaussianReal 0 1`-integrable `h`, `normalSteinSol h` belongs to `C¹(ℝ)`. -/
theorem contDiff_one_normalSteinSol {h : ℝ → ℝ} (hcont : Continuous h)
    (hh : Integrable h (gaussianReal 0 1)) : ContDiff ℝ 1 (normalSteinSol h) := by
  have hd := differentiable_normalSteinSol hcont hh
  exact contDiff_one_iff_deriv.mpr ⟨hd, (funext (deriv_normalSteinSol hcont hh)) ▸
    (continuous_id.mul hd.continuous).add (hcont.sub continuous_const)⟩

/-- Exact Stein ODE identity for continuous `gaussianReal 0 1`-integrable `h`. -/
theorem normalSteinOp_normalSteinSol {h : ℝ → ℝ} (hcont : Continuous h)
    (hh : Integrable h (gaussianReal 0 1)) (x : ℝ) :
    normalSteinOp (normalSteinSol h) x = h x - ∫ z, h z ∂gaussianReal 0 1 := by
  rw [normalSteinOp_apply, deriv_normalSteinSol hcont hh]; ring

/-- Uniqueness of bounded everywhere-differentiable solutions to the normal Stein ODE. -/
theorem eq_of_normalSteinOp_eq_of_bounded {u₁ u₂ : ℝ → ℝ}
    (hu₁ : Differentiable ℝ u₁) (hu₂ : Differentiable ℝ u₂)
    (hb₁ : ∃ B₁, ∀ x, |u₁ x| ≤ B₁) (hb₂ : ∃ B₂, ∀ x, |u₂ x| ≤ B₂)
    (heq : ∀ x, normalSteinOp u₁ x = normalSteinOp u₂ x) : u₁ = u₂ := by
  obtain ⟨B₁, hB₁⟩ := hb₁; obtain ⟨B₂, hB₂⟩ := hb₂
  let G : ℝ → ℝ := fun x ↦ exp (-(x ^ 2 / 2)) * (u₁ x - u₂ x)
  have hG_deriv : ∀ x, HasDerivAt G 0 x := fun x ↦ by
    have hd_exp : HasDerivAt (fun y : ℝ ↦ exp (-(y ^ 2 / 2))) (-x * exp (-(x ^ 2 / 2))) x := by
      convert ((((hasDerivAt_pow 2 x).div_const 2).fun_neg).exp) using 1; ring
    refine (hd_exp.mul ((hu₁ x).hasDerivAt.sub (hu₂ x).hasDerivAt)).congr_deriv ?_
    have hx := heq x; simp only [normalSteinOp_apply] at hx; simp only [Pi.sub_apply]
    linear_combination exp (-(x ^ 2 / 2)) * hx
  have hG_const : ∀ x, G x = G 0 := fun x ↦
    is_const_of_deriv_eq_zero (fun y ↦ (hG_deriv y).differentiableAt)
      (fun y ↦ (hG_deriv y).deriv) x 0
  have hG0 : G 0 = 0 := by
    by_contra hne; have hpos : 0 < |G 0| := abs_pos.mpr hne
    have hB_nn : 0 ≤ B₁ + B₂ := by linarith [abs_nonneg (u₁ 0), hB₁ 0, abs_nonneg (u₂ 0), hB₂ 0]
    set r := log ((B₁ + B₂ + 1) / |G 0|); set x₀ : ℝ := sqrt (2 * (max 0 r + 1))
    have hx₀_sq : x₀ ^ 2 / 2 = max 0 r + 1 := by
      dsimp only [x₀]; rw [sq_sqrt (by positivity)]; ring
    have hexp_gt : (B₁ + B₂ + 1) / |G 0| < exp (x₀ ^ 2 / 2) := by
      rw [hx₀_sq, ← exp_log (by positivity : 0 < (B₁ + B₂ + 1) / |G 0|)]
      exact exp_lt_exp.mpr (by linarith [le_max_right 0 r])
    have hwx₀ : u₁ x₀ - u₂ x₀ = G 0 * exp (x₀ ^ 2 / 2) := by
      have h := congrArg (· * exp (x₀ ^ 2 / 2)) (hG_const x₀)
      have hc : G x₀ * exp (x₀ ^ 2 / 2) = u₁ x₀ - u₂ x₀ := by
        dsimp only [G]; rw [mul_right_comm, ← exp_add, neg_add_cancel, exp_zero, one_mul]
      linarith
    have habs_gt : B₁ + B₂ + 1 < |u₁ x₀ - u₂ x₀| := by
      rw [hwx₀, abs_mul, abs_of_pos (exp_pos _)]; exact (div_lt_iff₀' hpos).mp hexp_gt
    linarith [(abs_sub (u₁ x₀) (u₂ x₀)).trans (add_le_add (hB₁ x₀) (hB₂ x₀))]
  funext x
  exact sub_eq_zero.mp ((mul_eq_zero.mp ((hG_const x).trans hG0)).resolve_left (exp_ne_zero _))
private lemma integrable_mul_gaussianPDFReal :
    Integrable (fun u ↦ u * gaussianPDFReal 0 1 u) volume :=
  ((TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
    (μ := 0) (v := 1) one_ne_zero).mp
    ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).mono' measurable_id.aestronglyMeasurable
      (ae_of_all _ fun _ ↦ le_rfl))).congr (ae_of_all _ fun _ ↦ by simp [mul_comm])
private lemma tendsto_pow_mul_gaussianPDFReal_atTop (n : ℕ) :
    Tendsto (fun t : ℝ ↦ t ^ n * gaussianPDFReal 0 1 t) atTop (𝓝 0) := by
  have hsq : Tendsto (fun t : ℝ ↦ t ^ 2 / 2) atTop atTop :=
    (tendsto_pow_atTop (α := ℝ) two_ne_zero).atTop_div_const two_pos
  have h1 : Tendsto (fun t : ℝ ↦ (2 : ℝ) ^ n * (sqrt (2 * π))⁻¹ *
      ((t ^ 2 / 2) ^ n * exp (-(t ^ 2 / 2)))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ((tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
      hsq).const_mul ((2 : ℝ) ^ n * (sqrt (2 * π))⁻¹)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    ((eventually_ge_atTop (1 : ℝ)).mono fun t ht ↦
      mul_nonneg (pow_nonneg (zero_le_one.trans ht) n) (gaussianPDFReal_nonneg 0 1 t))
    ((eventually_ge_atTop (1 : ℝ)).mono fun t ht ↦ ?_)
  rw [TauCeti.Probability.gaussianPDFReal_zero_one]
  have hpow : t ^ n ≤ (2 : ℝ) ^ n * (t ^ 2 / 2) ^ n := by
    rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero n two_ne_zero), ← pow_mul]
    exact pow_le_pow_right₀ ht (by omega)
  exact (mul_le_mul_of_nonneg_right hpow (by positivity)).trans_eq (by ring)

/-- Lower-tail first moment of the standard Gaussian density. -/
theorem setIntegral_Iic_mul_gaussianPDFReal (x : ℝ) :
    ∫ u in Iic x, u * gaussianPDFReal 0 1 u = -gaussianPDFReal 0 1 x := by
  have hd : ∀ u ∈ Iic x, HasDerivAt (fun t ↦ -gaussianPDFReal 0 1 t)
      (u * gaussianPDFReal 0 1 u) u := fun u _ ↦ by
    convert (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 u).neg using 1; simp
  have h0 : Tendsto (fun t : ℝ ↦ gaussianPDFReal 0 1 (-t)) atTop (𝓝 0) := by
    simp_rw [TauCeti.Probability.gaussianPDFReal_zero_neg]
    simpa using tendsto_pow_mul_gaussianPDFReal_atTop 0
  have hlim : Tendsto (fun t ↦ -gaussianPDFReal 0 1 t) atBot (𝓝 0) := by
    simpa [Function.comp_def] using (h0.comp tendsto_neg_atBot_atTop).neg
  simpa using integral_Iic_of_hasDerivAt_of_tendsto' hd integrable_mul_gaussianPDFReal.integrableOn
    hlim

/-- Upper-tail first moment of the standard Gaussian density. -/
theorem setIntegral_Ioi_mul_gaussianPDFReal (x : ℝ) :
    ∫ u in Ioi x, u * gaussianPDFReal 0 1 u = gaussianPDFReal 0 1 x := by
  have h := integral_comp_neg_Ioi x (fun u ↦ u * gaussianPDFReal 0 1 u)
  simp only [TauCeti.Probability.gaussianPDFReal_zero_neg, neg_mul] at h; rw [integral_neg] at h
  have h2 := setIntegral_Iic_mul_gaussianPDFReal (-x)
  rw [TauCeti.Probability.gaussianPDFReal_zero_neg] at h2; linarith
private lemma setIntegral_mul_exp_neg_half_sq (x : ℝ) :
    (∫ u in Iic x, u * exp (-(u ^ 2 / 2))) = -exp (-(x ^ 2 / 2)) ∧
      (∫ u in Ioi x, u * exp (-(u ^ 2 / 2))) = exp (-(x ^ 2 / 2)) := by
  have hc : (sqrt (2 * π))⁻¹ ≠ 0 := inv_ne_zero (sqrt_pos.mpr (by positivity)).ne'
  have h1 := setIntegral_Iic_mul_gaussianPDFReal x
  have h2 := setIntegral_Ioi_mul_gaussianPDFReal x
  rw [pull_gaussianPDFReal_const measurableSet_Iic, TauCeti.Probability.gaussianPDFReal_zero_one]
    at h1
  rw [pull_gaussianPDFReal_const measurableSet_Ioi, TauCeti.Probability.gaussianPDFReal_zero_one]
    at h2
  exact ⟨mul_left_cancel₀ hc (by linarith), mul_left_cancel₀ hc h2⟩

/-- Upper-tail Gaussian Mills bound (`x * exp (x ^ 2 / 2) * ∫ u in Ioi x, ... ≤ 1`). -/
theorem mul_exp_setIntegral_Ioi_exp_neg_half_sq_le_one (x : ℝ) :
    x * exp (x ^ 2 / 2) * (∫ u in Ioi x, exp (-(u ^ 2 / 2))) ≤ 1 := by
  have h1 : Integrable (fun u : ℝ ↦ u) (gaussianReal 0 1) :=
    (TauCeti.Probability.integrable_abs_gaussianReal 0 1).mono' measurable_id.aestronglyMeasurable
      (ae_of_all _ fun _ ↦ le_rfl)
  have hmono : x * (∫ u in Ioi x, exp (-(u ^ 2 / 2))) ≤ exp (-(x ^ 2 / 2)) := by
    rw [← integral_const_mul, ← (setIntegral_mul_exp_neg_half_sq x).2]
    exact setIntegral_mono_on (integrable_exp_neg_half_sq.const_mul x).integrableOn
      (integrable_gaussianReal_iff_exp_neg_half_sq.mp h1).integrableOn measurableSet_Ioi
      fun u (hu : x < u) ↦ mul_le_mul_of_nonneg_right hu.le (exp_pos _).le
  calc x * exp (x ^ 2 / 2) * (∫ u in Ioi x, exp (-(u ^ 2 / 2)))
      = exp (x ^ 2 / 2) * (x * ∫ u in Ioi x, exp (-(u ^ 2 / 2))) := by ring
    _ ≤ exp (x ^ 2 / 2) * exp (-(x ^ 2 / 2)) := mul_le_mul_of_nonneg_left hmono (exp_pos _).le
    _ = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]

/-- Upper-tail uniform Gaussian Mills bound for `x ≥ 0`. -/
theorem exp_mul_setIntegral_Ioi_exp_neg_half_sq_le_sqrt_pi_div_two {x : ℝ} (hx : 0 ≤ x) :
    exp (x ^ 2 / 2) * (∫ u in Ioi x, exp (-(u ^ 2 / 2))) ≤ sqrt (π / 2) := by
  let D : ℝ → ℝ := fun t ↦ sqrt (π / 2) * exp (-(t ^ 2 / 2)) - ∫ u in Ioi t, exp (-(u ^ 2 / 2))
  have hD0 : D 0 = 0 := by
    dsimp only [D]; have h2 : sqrt 2 ≠ 0 := (sqrt_pos.mpr two_pos).ne'
    have h0 : (∫ u in Ioi (0 : ℝ), exp (-(u ^ 2 / 2))) = sqrt (π / 2) := by
      rw [setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ show exp (-(u ^ 2 / 2)) =
        exp (-(1 / 2 : ℝ) * u ^ 2) by ring_nf, integral_gaussian_Ioi (1 / 2 : ℝ),
        show π / (1 / 2 : ℝ) = 2 * π by ring, sqrt_mul zero_le_two, sqrt_div pi_pos.le]
      field_simp [h2]; exact sq_sqrt zero_le_two
    simp [h0]
  have hD_deriv : ∀ t : ℝ, HasDerivAt D ((1 - t * sqrt (π / 2)) * exp (-(t ^ 2 / 2))) t :=
    fun t ↦ ((((((hasDerivAt_pow 2 t).div_const 2).fun_neg).exp).const_mul
      (sqrt (π / 2))).congr_deriv (show _ = sqrt (π / 2) * (-t * exp (-(t ^ 2 / 2))) by ring) |>.sub
      ((integrable_exp_neg_half_sq.integrableOn
        (s := Ioi (t - 1))).hasDerivAt_integral_Ioi (by fun_prop) (sub_one_lt t))).congr_deriv
      (by ring)
  have hD_diff : Differentiable ℝ D := fun t ↦ (hD_deriv t).differentiableAt
  set t₀ : ℝ := (sqrt (π / 2))⁻¹
  have ht₀_pos : 0 < t₀ := inv_pos.mpr (sqrt_pos.mpr (by positivity))
  have hmono : MonotoneOn D (Icc 0 t₀) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 t₀) hD_diff.continuous.continuousOn
      hD_diff.differentiableOn fun t ht ↦ by
        rw [interior_Icc] at ht; rw [(hD_deriv t).deriv]
        exact mul_nonneg (sub_nonneg.mpr ((mul_le_mul_of_nonneg_right ht.2.le
          (sqrt_nonneg _)).trans_eq (inv_mul_cancel₀ (sqrt_pos.mpr (by positivity)).ne')))
          (exp_pos _).le
  have hanti : AntitoneOn D (Ici t₀) :=
    antitoneOn_of_deriv_nonpos (convex_Ici t₀) hD_diff.continuous.continuousOn
      hD_diff.differentiableOn fun t ht ↦ by
        rw [interior_Ici] at ht; rw [(hD_deriv t).deriv]
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
          ((inv_mul_cancel₀ (sqrt_pos.mpr (by positivity)).ne').symm.trans_le
            (mul_le_mul_of_nonneg_right ht.le (sqrt_nonneg _)))) (exp_pos _).le
  have hD_lim : Tendsto D atTop (𝓝 0) := by
    have hexp0 := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      ((tendsto_pow_atTop (α := ℝ) two_ne_zero).atTop_div_const two_pos))
    have h2 : Tendsto (fun t ↦ ∫ u in Ioi t, exp (-(u ^ 2 / 2))) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp0
        (Eventually.of_forall fun _ ↦
          setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ (exp_pos _).le)
        ((eventually_ge_atTop (1 : ℝ)).mono fun t ht ↦ by
          have hpos : 0 ≤ ∫ u in Ioi t, exp (-(u ^ 2 / 2)) :=
            setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ (exp_pos _).le
          have hle1 : exp (t ^ 2 / 2) * (∫ u in Ioi t, exp (-(u ^ 2 / 2))) ≤ 1 := by
            nlinarith [mul_exp_setIntegral_Ioi_exp_neg_half_sq_le_one t]
          calc ∫ u in Ioi t, exp (-(u ^ 2 / 2)) = exp (-(t ^ 2 / 2)) * (exp (t ^ 2 / 2) *
                  ∫ u in Ioi t, exp (-(u ^ 2 / 2))) := by
                rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]
            _ ≤ exp (-(t ^ 2 / 2)) := by simpa using mul_le_mul_of_nonneg_left hle1 (exp_pos _).le)
    simpa [D] using (by simpa using hexp0.const_mul (sqrt (π / 2)) :
      Tendsto (fun t ↦ sqrt (π / 2) * exp (-(t ^ 2 / 2))) atTop (𝓝 0)).sub h2
  have hDx_nn : 0 ≤ D x := by
    by_cases hxt₀ : x ≤ t₀
    · exact hD0 ▸ hmono ⟨le_rfl, ht₀_pos.le⟩ ⟨hx, hxt₀⟩ hx
    · push Not at hxt₀; exact le_of_tendsto hD_lim (eventually_atTop.mpr ⟨x, fun y hy ↦
        hanti hxt₀.le (hxt₀.le.trans hy) hy⟩)
  calc exp (x ^ 2 / 2) * (∫ u in Ioi x, exp (-(u ^ 2 / 2)))
      ≤ exp (x ^ 2 / 2) * (sqrt (π / 2) * exp (-(x ^ 2 / 2))) :=
        mul_le_mul_of_nonneg_left (sub_nonneg.mp hDx_nn) (exp_pos _).le
    _ = sqrt (π / 2) := by rw [mul_left_comm, ← exp_add, add_neg_cancel, exp_zero, mul_one]

/-- Lower-tail Gaussian Mills bound (`(-x) * exp (x ^ 2 / 2) * ∫ u in Iic x, ... ≤ 1`). -/
theorem neg_mul_exp_setIntegral_Iic_exp_neg_half_sq_le_one (x : ℝ) :
    (-x) * exp (x ^ 2 / 2) * (∫ u in Iic x, exp (-(u ^ 2 / 2))) ≤ 1 := by
  have hrefl : (∫ u in Iic x, exp (-(u ^ 2 / 2))) = ∫ u in Ioi (-x), exp (-(u ^ 2 / 2)) := by
    have h := integral_comp_neg_Iic x (fun u ↦ exp (-(u ^ 2 / 2))); simpa only [neg_sq] using h
  rw [hrefl, ← neg_sq x]; exact mul_exp_setIntegral_Ioi_exp_neg_half_sq_le_one (-x)

/-- Lower-tail uniform Gaussian Mills bound for `x ≤ 0`. -/
theorem exp_mul_setIntegral_Iic_exp_neg_half_sq_le_sqrt_pi_div_two {x : ℝ} (hx : x ≤ 0) :
    exp (x ^ 2 / 2) * (∫ u in Iic x, exp (-(u ^ 2 / 2))) ≤ sqrt (π / 2) := by
  have hrefl : (∫ u in Iic x, exp (-(u ^ 2 / 2))) = ∫ u in Ioi (-x), exp (-(u ^ 2 / 2)) := by
    have h := integral_comp_neg_Iic x (fun u ↦ exp (-(u ^ 2 / 2))); simpa only [neg_sq] using h
  rw [hrefl, ← neg_sq x]
  exact exp_mul_setIntegral_Ioi_exp_neg_half_sq_le_sqrt_pi_div_two (neg_nonneg.mpr hx)
end TailODEAndMills
/-! ### Stein Regularity Bounds for Bounded and Lipschitz Test Functions -/
section RegularityBounds
private lemma abs_setIntegral_le_of_le {f g : ℝ → ℝ} {s : Set ℝ} (hs : MeasurableSet s)
    (hf : IntegrableOn f s volume) (hg : IntegrableOn g s volume) (hle : ∀ u ∈ s, |f u| ≤ g u) :
    |∫ u in s, f u| ≤ ∫ u in s, g u :=
  (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm f).trans
    (setIntegral_mono_on hf.norm hg hs fun u hu ↦ by rw [Real.norm_eq_abs]; exact hle u hu)
private lemma integrable_of_abs_sub_integral_le {h : ℝ → ℝ} (hcont : Continuous h) {M : ℝ}
    (hM : ∀ u, |h u - ∫ z, h z ∂gaussianReal 0 1| ≤ M) : Integrable h (gaussianReal 0 1) :=
  Integrable.of_bound hcont.aestronglyMeasurable (M + |∫ z, h z ∂gaussianReal 0 1|)
    (ae_of_all _ fun u ↦ by
      rw [Real.norm_eq_abs]
      linarith [abs_sub_abs_le_abs_sub (h u) (∫ z, h z ∂gaussianReal 0 1), hM u])
private lemma abs_centered_tail_le {h : ℝ → ℝ} (hcont : Continuous h) {M : ℝ}
    (hM : ∀ u, |h u - ∫ z, h z ∂gaussianReal 0 1| ≤ M) {s : Set ℝ} (hs : MeasurableSet s) :
    |∫ u in s, (h u - ∫ z, h z ∂gaussianReal 0 1) * exp (-(u ^ 2 / 2))| ≤
      M * ∫ u in s, exp (-(u ^ 2 / 2)) := by
  have hg_int : Integrable (fun u ↦ (h u - ∫ z, h z ∂gaussianReal 0 1) * exp (-(u ^ 2 / 2))) :=
    integrable_gaussianReal_iff_exp_neg_half_sq.mp
      ((integrable_of_abs_sub_integral_le hcont hM).sub (integrable_const _))
  rw [← integral_const_mul]
  exact abs_setIntegral_le_of_le hs hg_int.integrableOn
    (integrable_exp_neg_half_sq.const_mul M).integrableOn fun u _ ↦ by
      rw [abs_mul, abs_of_pos (exp_pos _)]; exact mul_le_mul_of_nonneg_right (hM u) (exp_pos _).le

/-- Uniform bound `|normalSteinSol h x| ≤ √(π / 2) * M` under centered bound `≤ M`. -/
theorem abs_normalSteinSol_le_of_abs_sub_integral_le {h : ℝ → ℝ} (hcont : Continuous h) {M : ℝ}
    (hM : ∀ u, |h u - ∫ z, h z ∂gaussianReal 0 1| ≤ M) (x : ℝ) :
    |normalSteinSol h x| ≤ sqrt (π / 2) * M := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  rcases le_or_gt x 0 with hx | hx
  · rw [normalSteinSol_apply, abs_mul, abs_of_pos (exp_pos _)]
    exact ((mul_le_mul_of_nonneg_left (abs_centered_tail_le hcont hM measurableSet_Iic)
      (exp_pos _).le).trans_eq (by ring)).trans (mul_le_mul_of_nonneg_right
        (exp_mul_setIntegral_Iic_exp_neg_half_sq_le_sqrt_pi_div_two hx) hM0)
  · rw [normalSteinSol_eq_neg_exp_mul_setIntegral_Ioi (integrable_of_abs_sub_integral_le hcont hM),
      abs_mul, abs_neg, abs_of_pos (exp_pos _)]
    exact ((mul_le_mul_of_nonneg_left (abs_centered_tail_le hcont hM measurableSet_Ioi)
      (exp_pos _).le).trans_eq (by ring)).trans (mul_le_mul_of_nonneg_right
        (exp_mul_setIntegral_Ioi_exp_neg_half_sq_le_sqrt_pi_div_two hx.le) hM0)

/-- Uniform bound `|x * normalSteinSol h x| ≤ M` under centered bound `≤ M`. -/
theorem abs_mul_normalSteinSol_le_of_abs_sub_integral_le {h : ℝ → ℝ} (hcont : Continuous h) {M : ℝ}
    (hM : ∀ u, |h u - ∫ z, h z ∂gaussianReal 0 1| ≤ M) (x : ℝ) :
    |x * normalSteinSol h x| ≤ M := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  rcases le_or_gt x 0 with hx | hx
  · rw [abs_mul, abs_of_nonpos hx, normalSteinSol_apply, abs_mul, abs_of_pos (exp_pos _)]
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (abs_centered_tail_le hcont hM (s := Iic x) measurableSet_Iic)
      (exp_pos (x ^ 2 / 2)).le) (neg_nonneg.mpr hx)
    have h2 := mul_le_mul_of_nonneg_right
      (neg_mul_exp_setIntegral_Iic_exp_neg_half_sq_le_one x) hM0
    linarith [show (-x) * (exp (x ^ 2 / 2) * (M * ∫ u in Iic x, exp (-(u ^ 2 / 2)))) =
      ((-x) * exp (x ^ 2 / 2) * ∫ u in Iic x, exp (-(u ^ 2 / 2))) * M by ring]
  · rw [abs_mul, abs_of_pos hx, normalSteinSol_eq_neg_exp_mul_setIntegral_Ioi
      (integrable_of_abs_sub_integral_le hcont hM), abs_mul, abs_neg, abs_of_pos (exp_pos _)]
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (abs_centered_tail_le hcont hM (s := Ioi x) measurableSet_Ioi)
      (exp_pos (x ^ 2 / 2)).le) hx.le
    have h2 := mul_le_mul_of_nonneg_right (mul_exp_setIntegral_Ioi_exp_neg_half_sq_le_one x) hM0
    linarith [show x * (exp (x ^ 2 / 2) * (M * ∫ u in Ioi x, exp (-(u ^ 2 / 2)))) =
      (x * exp (x ^ 2 / 2) * ∫ u in Ioi x, exp (-(u ^ 2 / 2))) * M by ring]

/-- Uniform derivative bound `|deriv (normalSteinSol h) x| ≤ 2 * M` under centered bound `≤ M`. -/
theorem abs_deriv_normalSteinSol_le_of_abs_sub_integral_le {h : ℝ → ℝ} (hcont : Continuous h)
    {M : ℝ} (hM : ∀ u, |h u - ∫ z, h z ∂gaussianReal 0 1| ≤ M) (x : ℝ) :
    |deriv (normalSteinSol h) x| ≤ 2 * M := by
  rw [deriv_normalSteinSol hcont (integrable_of_abs_sub_integral_le hcont hM)]
  linarith [abs_add_le (x * normalSteinSol h x) (h x - ∫ z, h z ∂gaussianReal 0 1),
    abs_mul_normalSteinSol_le_of_abs_sub_integral_le hcont hM x, hM x]
private lemma abs_sub_integral_le_two_mul_of_abs_le {h : ℝ → ℝ} {B : ℝ}
    (hB : ∀ u, |h u| ≤ B) (u : ℝ) : |h u - ∫ z, h z ∂gaussianReal 0 1| ≤ 2 * B := by
  have hmean : |∫ z, h z ∂gaussianReal 0 1| ≤ B := by
    simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const (μ := gaussianReal 0 1)
      (f := h) (C := B) (ae_of_all _ fun z ↦ by simpa [Real.norm_eq_abs] using hB z)
  linarith [abs_sub (h u) (∫ z, h z ∂gaussianReal 0 1), hB u]

/-- Uniform bound `|normalSteinSol h x| ≤ 2 * √(π / 2) * B` for continuous `h` with `|h| ≤ B`. -/
theorem abs_normalSteinSol_le_of_abs_le {h : ℝ → ℝ} (hcont : Continuous h) {B : ℝ}
    (hB : ∀ u, |h u| ≤ B) (x : ℝ) : |normalSteinSol h x| ≤ 2 * sqrt (π / 2) * B := by
  linarith [abs_normalSteinSol_le_of_abs_sub_integral_le hcont
    (abs_sub_integral_le_two_mul_of_abs_le hB) x]

/-- Uniform derivative bound `|deriv (normalSteinSol h) x| ≤ 4 * B` for `|h| ≤ B`. -/
theorem abs_deriv_normalSteinSol_le_of_abs_le {h : ℝ → ℝ} (hcont : Continuous h) {B : ℝ}
    (hB : ∀ u, |h u| ≤ B) (x : ℝ) : |deriv (normalSteinSol h) x| ≤ 4 * B := by
  linarith [abs_deriv_normalSteinSol_le_of_abs_sub_integral_le hcont
    (abs_sub_integral_le_two_mul_of_abs_le hB) x]
private lemma abs_sub_integral_le_sub_of_mem_Icc {h : ℝ → ℝ} (hcont : Continuous h) {a b : ℝ}
    (hab : ∀ u, a ≤ h u ∧ h u ≤ b) (u : ℝ) : |h u - ∫ z, h z ∂gaussianReal 0 1| ≤ b - a := by
  have hint : Integrable h (gaussianReal 0 1) :=
    Integrable.of_bound hcont.aestronglyMeasurable (max |a| |b|) (ae_of_all _ fun z ↦ by
      rw [Real.norm_eq_abs]; exact abs_le.mpr
        ⟨by linarith [(hab z).1, neg_abs_le a, le_max_left |a| |b|],
          by linarith [(hab z).2, le_abs_self b, le_max_right |a| |b|]⟩)
  have hlo : a ≤ ∫ z, h z ∂gaussianReal 0 1 := by
    simpa using integral_mono (integrable_const a) hint fun z ↦ (hab z).1
  have hhi : ∫ z, h z ∂gaussianReal 0 1 ≤ b := by
    simpa using integral_mono hint (integrable_const b) fun z ↦ (hab z).2
  exact abs_le.mpr ⟨by linarith [(hab u).1], by linarith [(hab u).2]⟩

/-- Uniform derivative bound `|deriv (normalSteinSol h) x| ≤ 2 * (b - a)` on `[a, b]`. -/
theorem abs_deriv_normalSteinSol_le_of_mem_Icc {h : ℝ → ℝ} (hcont : Continuous h) {a b : ℝ}
    (hab : ∀ u, a ≤ h u ∧ h u ≤ b) (x : ℝ) : |deriv (normalSteinSol h) x| ≤ 2 * (b - a) :=
  abs_deriv_normalSteinSol_le_of_abs_sub_integral_le hcont
    (abs_sub_integral_le_sub_of_mem_Icc hcont hab) x

/-- Every `L`-Lipschitz function `h : ℝ → ℝ` is integrable under `gaussianReal m v`. -/
theorem integrable_gaussianReal_of_lipschitzWith {h : ℝ → ℝ} {L : ℝ≥0}
    (hL : LipschitzWith L h) (m : ℝ) (v : ℝ≥0) : Integrable h (gaussianReal m v) := by
  refine ((integrable_const |h 0|).add
    ((TauCeti.Probability.integrable_abs_gaussianReal m v).const_mul (L : ℝ))).mono'
    hL.continuous.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs]; have hlip := hL.dist_le_mul x 0
  rw [Real.dist_eq, Real.dist_eq, sub_zero] at hlip; dsimp only [Pi.add_apply]
  linarith [abs_sub_abs_le_abs_sub (h x) (h 0)]

/-- For every `L`-Lipschitz function `h : ℝ → ℝ`, `normalSteinSol h` belongs to `C¹(ℝ)`. -/
theorem contDiff_one_normalSteinSol_of_lipschitzWith {h : ℝ → ℝ} {L : ℝ≥0}
    (hL : LipschitzWith L h) : ContDiff ℝ 1 (normalSteinSol h) :=
  contDiff_one_normalSteinSol hL.continuous (integrable_gaussianReal_of_lipschitzWith hL 0 1)

/-- For every `L`-Lipschitz function `h : ℝ → ℝ`, `normalSteinSol h` solves the normal Stein ODE. -/
theorem normalSteinOp_normalSteinSol_of_lipschitzWith {h : ℝ → ℝ} {L : ℝ≥0}
    (hL : LipschitzWith L h) (x : ℝ) :
    normalSteinOp (normalSteinSol h) x = h x - ∫ z, h z ∂gaussianReal 0 1 :=
  normalSteinOp_normalSteinSol hL.continuous (integrable_gaussianReal_of_lipschitzWith hL 0 1) x
end RegularityBounds
end ProbabilityTheory
