/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Probability.Moments.MGFAnalytic

/-! A fourth-order error bound for the expectation of a Gaussian perturbation. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

private theorem density_taylor_pointwise (g : ℝ → ℝ) (hg : ContDiff ℝ 4 g) (M : ℝ)
    (hM : ∀ x, |iteratedDeriv 4 g x| ≤ M) (c y : ℝ) :
    |g (c + y) - (g c + iteratedDeriv 1 g c * y +
      (iteratedDeriv 2 g c / 2) * y ^ 2 + (iteratedDeriv 3 g c / 6) * y ^ 3)| ≤
      M * y ^ 4 / 24 := by
  by_cases hy : y = 0
  · simp [hy]
  have hcy : c ≠ c + y := by intro h; exact hy (by linarith)
  obtain ⟨z, _, hz⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (n := 3) hcy hg.contDiffOn
  have hw (j : ℕ) (hj : j ≤ 4) :
      iteratedDerivWithin j g (uIcc c (c + y)) c = iteratedDeriv j g c :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hcy)
      (hg.contDiffAt.of_le (by exact_mod_cast hj)) left_mem_uIcc
  have hd : c + y - c = y := by ring
  have hTaylor : taylorWithinEval g 3 (uIcc c (c + y)) c (c + y) =
      g c + iteratedDeriv 1 g c * y + (iteratedDeriv 2 g c / 2) * y ^ 2 +
      (iteratedDeriv 3 g c / 6) * y ^ 3 := by
    rw [taylorWithinEval_succ g 2, taylorWithinEval_succ g 1, taylorWithinEval_succ g 0]
    simp only [taylor_within_zero_eval, hd, smul_eq_mul]
    rw [hw 1 (by decide), hw 2 (by decide), hw 3 (by decide)]
    norm_num [Nat.factorial]
    ring
  rw [hTaylor, hd] at hz
  rw [hz, abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ y ^ 4)]
  norm_num [Nat.factorial]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hM z) (by positivity)) (by norm_num)

private theorem density_gaussian_integrable_pow (τ : ℝ≥0) (n : ℕ) :
    Integrable (fun y : ℝ => y ^ n) (gaussianReal 0 τ) :=
  integrable_pow_of_mem_interior_integrableExpSet (X := fun y : ℝ => y) (by simp) n

private theorem density_gaussian_second_moment (τ : ℝ≥0) :
    ∫ y, y ^ 2 ∂gaussianReal 0 τ = (τ : ℝ) := by
  simpa only [variance_eq_integral (by fun_prop : AEMeasurable (fun x : ℝ => x)
    (gaussianReal 0 τ)), integral_id_gaussianReal, sub_zero] using
    (variance_fun_id_gaussianReal (μ := 0) (v := τ))

private theorem density_gaussian_third_moment (τ : ℝ≥0) :
    ∫ y, y ^ 3 ∂gaussianReal 0 τ = 0 := by
  have hm : (gaussianReal 0 τ).map (fun y => -y) = gaussianReal 0 τ := by
    rw [gaussianReal_map_neg, neg_zero]
  have h := integral_map (μ := gaussianReal 0 τ)
    (φ := fun y : ℝ => -y) (f := fun y : ℝ => y ^ 3) (by fun_prop) (by fun_prop)
  rw [hm] at h
  simp only [show ∀ y : ℝ, (-y) ^ 3 = -(y ^ 3) by intro y; ring, integral_neg] at h
  linarith

private theorem density_gaussian_fourth_moment (τ : ℝ≥0) :
    ∫ y, y ^ 4 ∂gaussianReal 0 τ = 3 * (τ : ℝ) ^ 2 := by
  let v : ℝ := τ
  let e : ℝ → ℝ := fun t => Real.exp (v * t ^ 2 / 2)
  have he : deriv e = fun t => v * t * e t := by
    ext t
    change deriv (fun s : ℝ => Real.exp (v * s ^ 2 / 2)) t = _
    rw [deriv_exp (by fun_prop)]
    simp only [deriv_div_const, deriv_const_mul_field, deriv_pow_field, e]
    ring
  have h₂ : deriv (fun t => v * t * e t) = fun t => (v + v ^ 2 * t ^ 2) * e t := by
    ext t
    have hdiff : DifferentiableAt ℝ e t := by dsimp [e]; fun_prop
    rw [deriv_fun_mul (by fun_prop) hdiff, he]
    rw [show (HMul.hMul v : ℝ → ℝ) = (fun s : ℝ => v * id s) from rfl,
      deriv_const_mul_field, deriv_id]
    dsimp only [id]
    ring
  have h₃ : deriv (fun t => (v + v ^ 2 * t ^ 2) * e t) =
      fun t => (3 * v ^ 2 * t + v ^ 3 * t ^ 3) * e t := by
    ext t
    have hdiff : DifferentiableAt ℝ e t := by dsimp [e]; fun_prop
    rw [deriv_fun_mul (by fun_prop) hdiff, he]
    simp only [deriv_const_add, deriv_const_mul_field, deriv_pow_field]
    ring
  have h₄ : deriv (fun t => (3 * v ^ 2 * t + v ^ 3 * t ^ 3) * e t) 0 = 3 * v ^ 2 := by
    have hdiff : DifferentiableAt ℝ e 0 := by dsimp [e]; fun_prop
    rw [deriv_fun_mul (by fun_prop) hdiff, he, deriv_fun_add (by fun_prop) (by fun_prop)]
    rw [show (HMul.hMul (3 * v ^ 2) : ℝ → ℝ) = (fun s : ℝ => (3 * v ^ 2) * id s) from rfl]
    simp only [deriv_const_mul_field, deriv_id, deriv_pow_field, e]
    norm_num
  have hm : mgf id (gaussianReal 0 τ) = e := by
    simp only [mgf_id_gaussianReal, zero_mul, zero_add, e, v]
  have hmoment := iteratedDeriv_mgf_zero (μ := gaussianReal 0 τ) (X := id) (by simp) 4
  change iteratedDeriv 4 (mgf id (gaussianReal 0 τ)) 0 = (∫ y, y ^ 4 ∂gaussianReal 0 τ) at hmoment
  rw [← hmoment, hm]
  rw [show iteratedDeriv 4 e = deriv (deriv (deriv (deriv e))) by
    rw [iteratedDeriv_succ (n := 3), iteratedDeriv_succ (n := 2),
      iteratedDeriv_succ (n := 1), iteratedDeriv_one], he, h₂, h₃, h₄]

theorem abs_integral_gaussianReal_add_sub_le (g : ℝ → ℝ) (hg : ContDiff ℝ 4 g) (M : ℝ)
    (hM : ∀ x, |iteratedDeriv 4 g x| ≤ M) (τ : ℝ≥0) (c : ℝ) :
    Integrable (fun y => g (c + y)) (gaussianReal 0 τ) ∧
    |(∫ y, g (c + y) ∂gaussianReal 0 τ) - g c - (τ : ℝ) / 2 * iteratedDeriv 2 g c| ≤
      M * (τ : ℝ) ^ 2 / 8 := by
  let μ := gaussianReal 0 τ
  let p : ℝ → ℝ := fun y => g c + iteratedDeriv 1 g c * y +
    (iteratedDeriv 2 g c / 2) * y ^ 2 + (iteratedDeriv 3 g c / 6) * y ^ 3
  have hi₁ : Integrable (fun y : ℝ => y) μ := by
    simpa only [pow_one] using density_gaussian_integrable_pow τ 1
  have hi₁' : Integrable (fun y : ℝ => iteratedDeriv 1 g c * y) μ := hi₁.const_mul _
  have hi₂ := (density_gaussian_integrable_pow τ 2).const_mul (iteratedDeriv 2 g c / 2)
  have hi₃ := (density_gaussian_integrable_pow τ 3).const_mul (iteratedDeriv 3 g c / 6)
  have hi₄ := (density_gaussian_integrable_pow τ 4).const_mul (M / 24)
  have hi₀ : Integrable (fun _ : ℝ => g c) μ := integrable_const _
  have hp : Integrable p μ := (((hi₀.add hi₁').add hi₂).add hi₃)
  have hr : Integrable (fun y => g (c + y) - p y) μ := by
    refine hi₄.mono' ?_ (ae_of_all _ fun y => ?_)
    · exact ((hg.continuous.comp (by fun_prop)).sub (by dsimp [p]; fun_prop)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, show M / 24 * y ^ 4 = M * y ^ 4 / 24 by ring]
      exact density_taylor_pointwise g hg M hM c y
  have hgi : Integrable (fun y => g (c + y)) μ := by
    exact (hr.add hp).congr (ae_of_all _ fun y => sub_add_cancel _ _)
  refine ⟨hgi, ?_⟩
  have hpi : ∫ y, p y ∂μ = g c + (τ : ℝ) / 2 * iteratedDeriv 2 g c := by
    dsimp only [p]
    have h₁ := integral_add hi₀ hi₁'
    have h₂ := integral_add (hi₀.add hi₁') hi₂
    have h₃ := integral_add ((hi₀.add hi₁').add hi₂) hi₃
    simp only [Pi.add_apply] at h₂ h₃
    have hzero : (∫ y : ℝ, iteratedDeriv 1 g c * y ∂μ) = 0 := by
      calc
        _ = iteratedDeriv 1 g c * (∫ y : ℝ, y ∂μ) := integral_const_mul _ id
        _ = 0 := by simp only [μ, integral_id_gaussianReal, mul_zero]
    rw [h₃, h₂, h₁, hzero]
    simp only [integral_const, probReal_univ, one_smul, integral_const_mul, μ,
      density_gaussian_second_moment, density_gaussian_third_moment]
    ring
  have hrem : ∫ y, (g (c + y) - p y) ∂μ =
      (∫ y, g (c + y) ∂μ) - g c - (τ : ℝ) / 2 * iteratedDeriv 2 g c := by
    rw [integral_sub hgi hp, hpi]
    ring
  rw [← hrem, ← Real.norm_eq_abs]
  calc
    ‖∫ y, (g (c + y) - p y) ∂μ‖ ≤ ∫ y, M / 24 * y ^ 4 ∂μ := by
      exact norm_integral_le_of_norm_le hi₄ (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, show M / 24 * y ^ 4 = M * y ^ 4 / 24 by ring]
        exact density_taylor_pointwise g hg M hM c y)
    _ = M * (τ : ℝ) ^ 2 / 8 := by rw [integral_const_mul, density_gaussian_fourth_moment]; ring

end FPPCurvature
