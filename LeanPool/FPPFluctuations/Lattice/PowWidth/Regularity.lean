/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowWidth.Defs
import LeanPool.FPPFluctuations.Lattice.C1.ComplexNorm
import LeanPool.FPPFluctuations.Lattice.Convex.Secant
import LeanPool.FPPFluctuations.Lattice.Convex.Strict
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Regularity of the derivative in the slope chart

Positive homogeneity makes the gradient invariant under radial normalization.
On the slope chart the normalization is Lipschitz, since the norm of every
chart vector is at least one.
-/

public section

namespace FPPLattice

open CurvatureVariance Set

private theorem pow_complex_fderiv_smul (μ : PtNorm 1)
    (hd : ∀ z : ℂ, z ≠ 0 → DifferentiableAt ℝ (latticeComplexNorm μ) z)
    {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ≠ 0) :
    fderiv ℝ (latticeComplexNorm μ) (r • z) = fderiv ℝ (latticeComplexNorm μ) z := by
  let L : ℂ →L[ℝ] ℂ := r • ContinuousLinearMap.id ℝ ℂ
  have hL : HasFDerivAt L L z := L.hasFDerivAt
  have hz' : r • z ≠ 0 := smul_ne_zero hr.ne' hz
  have hcomp := (hd _ hz').hasFDerivAt.comp z hL
  have hmul := (hd z hz).hasFDerivAt.const_smul r
  have hfun : (latticeComplexNorm μ ∘ L) = fun w => r • latticeComplexNorm μ w := by
    funext w
    change latticeComplexNorm μ (r • w) = r * latticeComplexNorm μ w
    rw [latticeComplexNorm_smul, abs_of_pos hr]
  change HasFDerivAt (latticeComplexNorm μ ∘ L) _ z at hcomp
  rw [hfun] at hcomp
  have heq := hcomp.unique hmul
  ext w
  have hw := DFunLike.congr_fun heq w
  change fderiv ℝ (latticeComplexNorm μ) (r • z) (r • w) =
    r * fderiv ℝ (latticeComplexNorm μ) z w at hw
  rw [map_smul] at hw
  exact mul_left_cancel₀ hr.ne' hw

private theorem pow_normalized_sub_le {z w : ℂ} (hz : 1 ≤ ‖z‖) (hw : 1 ≤ ‖w‖) :
    ‖‖z‖⁻¹ • z - ‖w‖⁻¹ • w‖ ≤ 2 * ‖z - w‖ := by
  have hzpos : 0 < ‖z‖ := zero_lt_one.trans_le hz
  have hwpos : 0 < ‖w‖ := zero_lt_one.trans_le hw
  have heq : ‖z‖⁻¹ • z - ‖w‖⁻¹ • w =
      ‖z‖⁻¹ • (z - w) + (‖z‖⁻¹ - ‖w‖⁻¹) • w := by
    simp only [smul_sub, sub_smul]
    abel
  have hscalar : (‖z‖⁻¹ - ‖w‖⁻¹) * ‖w‖ = ‖z‖⁻¹ * (‖w‖ - ‖z‖) := by
    field_simp
  have hinv : ‖z‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hz
  rw [heq]
  calc
    _ ≤ ‖‖z‖⁻¹ • (z - w)‖ + ‖(‖z‖⁻¹ - ‖w‖⁻¹) • w‖ := norm_add_le _ _
    _ = ‖z‖⁻¹ * ‖z - w‖ + ‖z‖⁻¹ * |‖w‖ - ‖z‖| := by
      have habs := congrArg abs hscalar
      rw [abs_mul, abs_mul, abs_of_pos hwpos, abs_of_pos (inv_pos.mpr hzpos)] at habs
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hzpos), habs]
    _ ≤ ‖z - w‖ + ‖z - w‖ := by
      apply add_le_add
      · exact mul_le_of_le_one_left (norm_nonneg _) hinv
      · exact (mul_le_of_le_one_left (abs_nonneg _) hinv).trans
          (by simpa only [abs_sub_comm ‖w‖ ‖z‖] using abs_norm_sub_norm_le z w)
    _ = _ := by ring

/-- Circle regularity gives differentiability and a global quarter-Hölder bound in the slope chart.
-/
theorem pow_slopeCost_deriv_holder (μ : PtNorm 1) (hC1 : IsC1HolderOnCircle μ (1 / 4)) :
    Differentiable ℝ (slopeCost μ) ∧ ∃ H : ℝ, 0 < H ∧
      ∀ s t : ℝ, |deriv (slopeCost μ) s - deriv (slopeCost μ) t| ≤ H * |s - t| ^ (1 / 4 : ℝ) := by
  obtain ⟨hd, C, hC⟩ := (isC1HolderOnCircle_iff_complex μ (1 / 4)).mp hC1
  let z : ℝ → ℂ := fun t => 1 + t • Complex.I
  have hzre (t : ℝ) : (z t).re = 1 := by simp [z]
  have hzim (t : ℝ) : (z t).im = t := by simp [z]
  have hzn (t : ℝ) : 1 ≤ ‖z t‖ := by
    simpa only [hzre, abs_one] using Complex.abs_re_le_norm (z t)
  have hz0 (t : ℝ) : z t ≠ 0 := norm_ne_zero_iff.mp (zero_lt_one.trans_le (hzn t)).ne'
  have heq : latticeComplexNorm μ ∘ z = slopeCost μ := by
    funext t
    rw [Function.comp_apply, latticeComplexNorm, latticeComplexToPt_apply, hzre, hzim]
    rfl
  have hder (t : ℝ) : HasDerivAt (slopeCost μ)
      (fderiv ℝ (latticeComplexNorm μ) (z t) Complex.I) t := by
    have hz' : HasDerivAt z Complex.I t := by
      simpa only [z, id_eq, one_smul] using ((hasDerivAt_id t).smul_const Complex.I).const_add (1 :
        ℂ)
    simpa only [heq] using (hd (z t) (hz0 t)).hasFDerivAt.comp_hasDerivAt t hz'
  refine ⟨fun t => (hder t).differentiableAt, max C 1 * (2 : ℝ) ^ (1 / 4 : ℝ),
    mul_pos (zero_lt_one.trans_le (le_max_right _ _)) (Real.rpow_pos_of_pos (by norm_num) _),
    fun s t => ?_⟩
  let n : ℝ → ℂ := fun u => ‖z u‖⁻¹ • z u
  have hn (u : ℝ) : ‖n u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (zero_lt_one.trans_le (hzn u))),
      inv_mul_cancel₀ (zero_lt_one.trans_le (hzn u)).ne']
  have hgrad (u : ℝ) : fderiv ℝ (latticeComplexNorm μ) (n u) =
      fderiv ℝ (latticeComplexNorm μ) (z u) :=
    pow_complex_fderiv_smul μ hd (inv_pos.mpr (zero_lt_one.trans_le (hzn u))) (hz0 u)
  have hdist : ‖n s - n t‖ ≤ 2 * |s - t| := by
    have h : ‖z s - z t‖ = |s - t| := by
      change ‖1 + s • Complex.I - (1 + t • Complex.I)‖ = _
      rw [add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Complex.norm_I, mul_one, Real.norm_eq_abs]
    exact (pow_normalized_sub_le (hzn s) (hzn t)).trans_eq (congrArg (2 * ·) h)
  rw [(hder s).deriv, (hder t).deriv, ← hgrad s, ← hgrad t]
  let A := fderiv ℝ (latticeComplexNorm μ) (n s) - fderiv ℝ (latticeComplexNorm μ) (n t)
  calc
    _ = ‖A Complex.I‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖A‖ := by simpa only [Complex.norm_I, mul_one] using A.le_opNorm Complex.I
    _ ≤ C * ‖n s - n t‖ ^ (1 / 4 : ℝ) := hC _ _ (hn s) (hn t)
    _ ≤ max C 1 * (2 * |s - t|) ^ (1 / 4 : ℝ) :=
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (norm_nonneg _) _)).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hdist (by norm_num))
          (zero_le_one.trans (le_max_right _ _)))
    _ = _ := by rw [Real.mul_rpow (by norm_num) (abs_nonneg _), mul_assoc]

/-- The derivative of the strictly convex norm is strictly increasing in the slope chart. -/
theorem pow_slopeCost_deriv_strictMono (μ : PtNorm 1)
    (hS : StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1}) (hd : Differentiable ℝ (slopeCost μ)) :
    StrictMono (deriv (slopeCost μ)) := by
  intro x y hxy
  let u := (y - x) / 2
  have hu : 0 < u := half_pos (sub_pos.mpr hxy)
  have hy : x + u + u = y := by dsimp [u]; ring
  have hx : x + u - u = x := add_sub_cancel_right x u
  have hmid := secondDiff_pos_of_strictConvex μ hS (x + u) hu.ne'
  rw [secondDiff, hx, hy] at hmid
  have hl := (secant_sub_deriv_bounds μ hu (hd x)).1
  have hh := (deriv_sub_secant_bounds μ hu (hd (x + u + u))).1
  rw [hy] at hh
  have hsl : (slopeCost μ (x + u) - slopeCost μ x) / u <
      (slopeCost μ y - slopeCost μ (x + u)) / u :=
    div_lt_div_of_pos_right (by linarith only [hmid]) hu
  linarith only [hl, hh, hsl]

end FPPLattice
