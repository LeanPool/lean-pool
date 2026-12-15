/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.C1.ComplexNorm
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.OperatorNorm

/-!
# Differential in the slope chart

On the open right half-plane the norm is the horizontal coordinate times the slope cost.
The estimates apply on the closed sector where the slope lies in `[-1, 1]`, including
the two boundary rays.
-/

public section

namespace FPPLattice

open CurvatureVariance
open scoped NNReal Topology

private theorem slopeCost_eq_complex (μ : PtNorm 1) (t : ℝ) :
    slopeCost μ t = latticeComplexNorm μ (1 + t • Complex.I) := by
  rw [latticeComplexNorm, latticeComplexToPt_apply, slopeCost]
  simp

private theorem slopeCost_lipschitz {μ : PtNorm 1} {K : ℝ≥0}
    (hK : LipschitzWith K (latticeComplexNorm μ)) : LipschitzWith K (slopeCost μ) := by
  refine LipschitzWith.of_dist_le_mul fun s t => ?_
  rw [slopeCost_eq_complex, slopeCost_eq_complex]
  have h := hK.dist_le_mul (1 + s • Complex.I) (1 + t • Complex.I)
  simpa only [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul,
    Complex.norm_I, mul_one] using h

/-- The differential at a point in the right half-plane with differentiable slope cost. -/
theorem latticeComplexNorm_hasFDerivAt_of_slopeCost (μ : PtNorm 1) {z : ℂ} (hz : 0 < z.re)
    (hd : DifferentiableAt ℝ (slopeCost μ) (z.im / z.re)) :
    HasFDerivAt (latticeComplexNorm μ)
      ((slopeCost μ (z.im / z.re) - (z.im / z.re) * deriv (slopeCost μ) (z.im / z.re)) •
          Complex.reCLM + deriv (slopeCost μ) (z.im / z.re) • Complex.imCLM) z := by
  have he : ∀ᶠ w : ℂ in 𝓝 z, latticeComplexNorm μ w = w.re * slopeCost μ (w.im / w.re) := by
    filter_upwards [Filter.Tendsto.eventually_const_lt hz Complex.continuous_re.continuousAt] with
      w hw
    rw [slopeCost_eq_complex]
    have hcoord : w = w.re • (1 + (w.im / w.re) • Complex.I) := by
      conv_lhs => rw [lattice_complex_decompose w]
      rw [smul_add, smul_smul, mul_div_cancel₀ _ (ne_of_gt (show 0 < w.re from hw))]
    conv_lhs => rw [hcoord, latticeComplexNorm_smul, abs_of_pos hw]
  have ha : HasFDerivAt Complex.re Complex.reCLM z := Complex.reCLM.hasFDerivAt
  have hb : HasFDerivAt Complex.im Complex.imCLM z := Complex.imCLM.hasFDerivAt
  let Q : ℂ →L[ℝ] ℝ :=
    z.im • ((ContinuousLinearMap.toSpanSingleton ℝ (-(z.re ^ 2)⁻¹)).comp Complex.reCLM) +
      z.re⁻¹ • Complex.imCLM
  have hq : HasFDerivAt (fun w : ℂ => w.im / w.re) Q z := by
    rw [show (fun w : ℂ => w.im / w.re) = fun w : ℂ => w.im * w.re⁻¹ by
      funext w
      exact div_eq_mul_inv _ _]
    exact hb.mul ((hasFDerivAt_inv hz.ne').comp z ha)
  have hg := hd.hasDerivAt.comp_hasFDerivAt z hq
  have hm := ha.mul hg
  refine (hm.congr_of_eventuallyEq he).congr_fderiv ?_
  ext w
  simp only [Q, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, smul_apply, Complex.reCLM_apply,
    Complex.imCLM_apply, smul_eq_mul, Function.comp_apply]
  field_simp [hz.ne']
  ring

private theorem re_lower_of_sector {z : ℂ} (hz : (1 / 2 : ℝ) ≤ ‖z‖) (hcone : |z.im| ≤ z.re) :
    (1 / 4 : ℝ) ≤ z.re := by
  have hnon := (abs_nonneg z.im).trans hcone
  have h := Complex.norm_le_abs_re_add_abs_im z
  rw [abs_of_nonneg hnon] at h
  linarith only [hz, hcone, h]

theorem lattice_slope_mem_Icc {z : ℂ} (hz : 0 < z.re) (hcone : |z.im| ≤ z.re) :
    z.im / z.re ∈ Set.Icc (-1 : ℝ) 1 := by
  apply abs_le.mp
  rw [abs_div, abs_of_pos hz, div_le_iff₀ hz, one_mul]
  exact hcone

private theorem slope_sub_bound {z w : ℂ} (hz : (1 / 4 : ℝ) ≤ z.re)
    (hw : 0 < w.re) (hcone : |w.im| ≤ w.re) :
    |z.im / z.re - w.im / w.re| ≤ 8 * ‖z - w‖ := by
  have hz0 : 0 < z.re := by linarith only [hz]
  let t := w.im / w.re
  have ht : |t| ≤ 1 := abs_le.mpr (lattice_slope_mem_Icc hw hcone)
  have he : z.im / z.re - t = ((z - w).im - t * (z - w).re) / z.re := by
    dsimp [t]
    field_simp [hz0.ne', hw.ne']
    ring
  change |z.im / z.re - t| ≤ _
  rw [he, abs_div, abs_of_pos hz0, div_le_iff₀ hz0]
  have hmul := mul_le_mul ht (Complex.abs_re_le_norm (z - w)) (abs_nonneg _) zero_le_one
  rw [one_mul] at hmul
  have hb : |(z - w).im - t * (z - w).re| ≤ |(z - w).im| + |t| * |(z - w).re| := by
    rw [← abs_mul]
    exact abs_sub _ _
  have hr := Complex.abs_im_le_norm (z - w)
  have hscale := mul_le_mul_of_nonneg_left hz (norm_nonneg (z - w))
  nlinarith only [hb, hr, hmul, hscale]

/-- On one closed sector, away from the origin, the derivative estimate follows from the
slope-coordinate estimate. The constants are independent of the two points in the sector. -/
theorem latticeComplexNorm_chart_holder (μ : PtNorm 1) {α : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1)
    (hd : ∀ t ∈ Set.Icc (-1 : ℝ) 1, DifferentiableAt ℝ (slopeCost μ) t)
    (hH : ∃ C : ℝ, ∀ s ∈ Set.Icc (-1 : ℝ) 1, ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      |deriv (slopeCost μ) s - deriv (slopeCost μ) t| ≤ C * |s - t| ^ α) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z w : ℂ, (1 / 2 : ℝ) ≤ ‖z‖ → (1 / 2 : ℝ) ≤ ‖w‖ →
      |z.im| ≤ z.re → |w.im| ≤ w.re →
      ‖fderiv ℝ (latticeComplexNorm μ) z - fderiv ℝ (latticeComplexNorm μ) w‖ ≤ B * ‖z - w‖ ^ α :=
      by
  obtain ⟨K, hK⟩ := latticeComplexNorm_exists_lipschitz μ
  obtain ⟨C, hC⟩ := hH
  let g := slopeCost μ
  have hlip := slopeCost_lipschitz hK
  have hK0 : 0 ≤ (K : ℝ) := K.coe_nonneg
  refine ⟨(4 * K + 2 * max C 0) * (8 : ℝ) ^ α, by positivity, ?_⟩
  intro z w hz hw hzc hwc
  have hzre := re_lower_of_sector hz hzc
  have hwre := re_lower_of_sector hw hwc
  have hzpos : 0 < z.re := by linarith only [hzre]
  have hwpos : 0 < w.re := by linarith only [hwre]
  let s := z.im / z.re
  let t := w.im / w.re
  have hs := lattice_slope_mem_Icc hzpos hzc
  have ht := lattice_slope_mem_Icc hwpos hwc
  have hsz : |s| ≤ 1 := abs_le.mpr hs
  have hst : |s - t| ≤ 2 := by
    apply abs_le.mpr
    exact ⟨by linarith only [hs.1, ht.2], by linarith only [ht.1, hs.2]⟩
  have hstpow : |s - t| ≤ 2 * |s - t| ^ α := by
    by_cases h : |s - t| ≤ 1
    · have hself := Real.self_le_rpow_of_le_one (abs_nonneg _) h hα₁
      linarith only [hself, Real.rpow_nonneg (abs_nonneg (s - t)) α]
    · have hone := Real.one_le_rpow (le_of_not_ge h) hα.le
      linarith only [hone, hst]
  have hg : |g s - g t| ≤ K * |s - t| := by
    simpa only [Real.dist_eq] using hlip.dist_le_mul s t
  have hdt : |deriv g t| ≤ K := by
    rw [← Real.norm_eq_abs]
    exact norm_deriv_le_of_lipschitz hlip
  have hdif : |deriv g s - deriv g t| ≤ max C 0 * |s - t| ^ α :=
    (hC s hs t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (abs_nonneg _) _))
  have hprod : |s * deriv g s - t * deriv g t| ≤
      |deriv g s - deriv g t| + K * |s - t| := by
    rw [show s * deriv g s - t * deriv g t =
      s * (deriv g s - deriv g t) + (s - t) * deriv g t by ring]
    exact (abs_add_le ..).trans (by
      rw [abs_mul, abs_mul, mul_comm (K : ℝ)]
      exact add_le_add
        (by simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hsz (abs_nonneg (deriv g s - deriv g t)))
        (mul_le_mul_of_nonneg_left hdt (abs_nonneg _)))
  have hcoef : |(g s - s * deriv g s) - (g t - t * deriv g t)| ≤
      |g s - g t| + |s * deriv g s - t * deriv g t| := by
    rw [show (g s - s * deriv g s) - (g t - t * deriv g t) =
      (g s - g t) - (s * deriv g s - t * deriv g t) by ring]
    exact abs_sub _ _
  rw [(latticeComplexNorm_hasFDerivAt_of_slopeCost μ hzpos (hd s hs)).fderiv,
    (latticeComplexNorm_hasFDerivAt_of_slopeCost μ hwpos (hd t ht)).fderiv]
  change ‖((g s - s * deriv g s) • Complex.reCLM + deriv g s • Complex.imCLM) -
    ((g t - t * deriv g t) • Complex.reCLM + deriv g t • Complex.imCLM)‖ ≤ _
  rw [add_sub_add_comm, ← sub_smul (g s - s * deriv g s) (g t - t * deriv g t) Complex.reCLM,
    ← sub_smul (deriv g s) (deriv g t) Complex.imCLM]
  calc
    _ ≤ |(g s - s * deriv g s) - (g t - t * deriv g t)| + |deriv g s - deriv g t| := by
      apply (norm_add_le _ _).trans
      rw [norm_smul, norm_smul, Complex.reCLM_norm, Complex.imCLM_norm, mul_one, mul_one,
        Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ (4 * K + 2 * max C 0) * |s - t| ^ α := by
      have hh := mul_le_mul_of_nonneg_left hstpow hK0
      nlinarith only [hcoef, hprod, hg, hdif, hh]
    _ ≤ (4 * K + 2 * max C 0) * (8 * ‖z - w‖) ^ α :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg _) (slope_sub_bound hzre hwpos hwc) hα.le) (by positivity)
    _ = _ := by rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 8) (norm_nonneg _), ← mul_assoc]

end FPPLattice
