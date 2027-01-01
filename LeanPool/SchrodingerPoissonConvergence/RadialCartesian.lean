/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.GroundStateTaylor
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! # Cartesian derivatives of a smooth squared-radius profile -/

@[expose] public section

namespace C19SchrodingerPoisson

open Finset C19Core.CoarseGraining
open scoped ContDiff
noncomputable section

/-- Squared Euclidean radius of a continuum comparison point. -/
def radiusSq (x : MacroPoint) : ℝ := ∑ j, (x j) ^ 2

/-- Cartesian profile defined by evaluating a function of squared radius. -/
def radialCartesian (U : ℝ → ℝ) (x : MacroPoint) : ℝ := U (radiusSq x)

theorem radius_sq_nonnegative (x : MacroPoint) : 0 ≤ radiusSq x :=
  sum_nonneg (fun _ _ => sq_nonneg _)

theorem radial_cartesian_smooth (U : ℝ → ℝ)
    (hU : ∀ z ≥ 0, ContDiffAt ℝ ∞ U z) : ContDiff ℝ ∞ (radialCartesian U) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have hR : ContDiff ℝ ∞ radiusSq := by unfold radiusSq; fun_prop
  exact (hU _ (radius_sq_nonnegative x)).comp x hR.contDiffAt

/-- First derivative of squared radius along a straight line. -/
def lineSlope (x v : MacroPoint) (t : ℝ) : ℝ := 2*∑ j, (x j + t * v j) * v j

/-- Constant second derivative of squared radius along a straight line. -/
def lineCurvature (v : MacroPoint) : ℝ := 2 * radiusSq v

private theorem line_slope_deriv (x v : MacroPoint) (s : ℝ) :
    HasDerivAt (lineSlope x v) (lineCurvature v) s := by
  have h := (HasDerivAt.fun_sum (u := univ) (fun j _ =>
    (((hasDerivAt_id s).mul_const (v j)).const_add (x j)).mul_const (v j))).const_mul 2
  convert h using 1
  · rfl
  · simp only [one_mul, lineCurvature, radiusSq, pow_two]

private theorem line_radius_deriv (x v : MacroPoint) (s : ℝ) :
    HasDerivAt (fun t : ℝ => radiusSq (x + t • v)) (lineSlope x v s) s := by
  have h := HasDerivAt.fun_sum (u := univ) (fun j _ =>
    (((hasDerivAt_id s).mul_const (v j)).const_add (x j)).pow 2)
  convert h using 1
  · rfl
  · norm_num [lineSlope, mul_sum, mul_assoc]

theorem radial_cartesian_line_jets (U : ℝ → ℝ)
    (hU : ∀ z ≥ 0, ContDiffAt ℝ ∞ U z) (x v : MacroPoint) (t : ℝ) :
    let y := radiusSq (x + t • v)
    let L := lineSlope x v t
    let C := lineCurvature v
    let g := fun s : ℝ => radialCartesian U (x + s • v)
    deriv g t = deriv U y * L ∧
    iteratedDeriv 2 g t = deriv (deriv U) y * L ^ 2 + deriv U y * C ∧
    iteratedDeriv 4 g t =
      deriv (deriv (deriv (deriv U))) y * L ^ 4 +
      6 * deriv (deriv (deriv U)) y * L ^ 2 * C + 3 * deriv (deriv U) y * C ^ 2 := by
  let y := fun s : ℝ => radiusSq (x + s • v)
  let L := lineSlope x v
  let C := lineCurvature v
  let D₁ := deriv U
  let D₂ := deriv D₁
  let D₃ := deriv D₂
  let D₄ := deriv D₃
  let g := fun s : ℝ => radialCartesian U (x + s • v)
  have hD (z : ℝ) (hz : 0 ≤ z) :
      HasDerivAt U (D₁ z) z ∧ HasDerivAt D₁ (D₂ z) z ∧
      HasDerivAt D₂ (D₃ z) z ∧ HasDerivAt D₃ (D₄ z) z := by
    have h₀ := hU z hz
    have h₁ : ContDiffAt ℝ ∞ D₁ z := h₀.derivWithin (by simp)
    have h₂ : ContDiffAt ℝ ∞ D₂ z := h₁.derivWithin (by simp)
    have h₃ : ContDiffAt ℝ ∞ D₃ z := h₂.derivWithin (by simp)
    exact ⟨(h₀.differentiableAt (by simp)).hasDerivAt, (h₁.differentiableAt (by simp)).hasDerivAt,
      (h₂.differentiableAt (by simp)).hasDerivAt, (h₃.differentiableAt (by simp)).hasDerivAt⟩
  have hy (s : ℝ) : 0 ≤ y s := radius_sq_nonnegative _
  have hY (s : ℝ) : HasDerivAt y (L s) s := line_radius_deriv x v s
  have hL (s : ℝ) : HasDerivAt L C s := line_slope_deriv x v s
  have eq₁ : deriv g = fun s => D₁ (y s) * L s := by
    funext s
    exact ((hD _ (hy s)).1.comp s (hY s)).deriv
  have eq₂ : iteratedDeriv 2 g = fun s => D₂ (y s) * (L s) ^ 2 + D₁ (y s) * C := by
    funext s
    change iteratedDeriv (1 + 1) g s = _
    rw [iteratedDeriv_succ, iteratedDeriv_one, eq₁]
    have h := (((hD _ (hy s)).2.1.comp s (hY s)).mul (hL s)).deriv
    convert h using 1
    · apply congrArg (fun k => deriv k s)
      funext z
      rfl
    · norm_num [Function.comp_apply, Pi.mul_apply, Pi.add_apply, Pi.pow_apply]
      ring
  have eq₃ : iteratedDeriv 3 g = fun s => D₃ (y s) * (L s) ^ 3 + 3 * D₂ (y s) * L s * C := by
    funext s
    change iteratedDeriv (2 + 1) g s = _
    rw [iteratedDeriv_succ, eq₂]
    have h := ((((hD _ (hy s)).2.2.1.comp s (hY s)).mul ((hL s).pow 2)).add
      (((hD _ (hy s)).2.1.comp s (hY s)).mul_const C)).deriv
    convert h using 1
    · apply congrArg (fun k => deriv k s)
      funext z
      rfl
    · norm_num [Function.comp_apply, Pi.mul_apply, Pi.add_apply, Pi.pow_apply]
      ring
  have eq₄ : iteratedDeriv 4 g = fun s =>
      D₄ (y s) * (L s) ^ 4 + 6 * D₃ (y s) * (L s) ^ 2 * C + 3 * D₂ (y s) * C ^ 2 := by
    funext s
    change iteratedDeriv (3 + 1) g s = _
    rw [iteratedDeriv_succ, eq₃]
    have h := ((((hD _ (hy s)).2.2.2.comp s (hY s)).mul ((hL s).pow 3)).add
      (((((hD _ (hy s)).2.2.1.comp s (hY s)).const_mul 3).mul (hL s)).mul_const C)).deriv
    convert h using 1
    · apply congrArg (fun k => deriv k s)
      funext z
      rfl
    · norm_num [Function.comp_apply, Pi.mul_apply, Pi.add_apply, Pi.pow_apply]
      ring
  exact ⟨congrFun eq₁ t, congrFun eq₂ t, congrFun eq₄ t⟩

/-- The coordinate specialization of the C19Core affine-line second derivative
calculation in LongWaveEquations, reused for radial Cartesian Hessians. -/
theorem affine_diagonal (f : MacroPoint → ℝ) (x v : MacroPoint)
    (hf : ContDiff ℝ 2 f) :
    iteratedDeriv 2 (fun t : ℝ => f (x + t • v)) 0 = fderiv ℝ (fderiv ℝ f) x v v := by
  have hline (s : ℝ) : HasDerivAt (fun a : ℝ => x + a • v) v s := by
    simpa using ((hasDerivAt_id s).smul_const v).const_add x
  have hfirst : deriv (fun s : ℝ => f (x + s • v)) = fun s => fderiv ℝ f (x + s • v) v := by
    funext s
    exact (((hf.differentiable two_ne_zero (x + s • v)).hasFDerivAt).comp_hasDerivAt s
      (hline s)).deriv
  rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one, hfirst]
  have hgrad : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hcomp := (hgrad (x + (0 : ℝ) • v)).hasFDerivAt.comp_hasDerivAt 0 (hline 0)
  have h := ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt 0 hcomp).deriv
  change deriv (fun s : ℝ => fderiv ℝ f (x + s • v) v) 0 =
    fderiv ℝ (fderiv ℝ f) (x + (0 : ℝ) • v) v v at h
  simpa only [zero_smul, add_zero] using h

theorem radial_cartesian_laplacian (U : ℝ → ℝ)
    (hU : ∀ z ≥ 0, ContDiffAt ℝ ∞ U z) (x : MacroPoint) :
    continuumLap (radialCartesian U) x =
      4 * radiusSq x * deriv (deriv U) (radiusSq x) + 6 * deriv U (radiusSq x) := by
  have hF := radial_cartesian_smooth U hU
  have he (j : Fin 3) : macroHessian (radialCartesian U) x j j =
      deriv (deriv U) (radiusSq x) * (2 * x j) ^ 2 + deriv U (radiusSq x) * 2 := by
    let v : MacroPoint := Pi.single j 1
    have h := (radial_cartesian_line_jets U hU x v 0).2.1
    rw [affine_diagonal _ _ _ (hF.of_le (by simp))] at h
    have hR : radiusSq (x + (0 : ℝ) • v) = radiusSq x := by simp
    have hL : lineSlope x v 0 = 2 * x j := by
      simp [lineSlope, v, Pi.single_apply, mul_ite]
    have hC : lineCurvature v = 2 := by
      simp [lineCurvature, radiusSq, v, Pi.single_apply, ite_pow]
    rwa [hR, hL, hC] at h
  simp only [continuumLap, C19Core.CoarseGraining.trace, he, sum_add_distrib,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [show (∑ j, deriv (deriv U) (radiusSq x) * (2 * x j) ^ 2) =
      4 * radiusSq x * deriv (deriv U) (radiusSq x) by
    simp only [radiusSq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)]
  ring

end
end C19SchrodingerPoisson
