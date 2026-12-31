/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import LeanPool.FPPFluctuations.Lattice.RegFlat.Support
import LeanPool.FPPFluctuations.Lattice.Scale
import LeanPool.FPPFluctuations.Lattice.ScScale.Testing
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Uniform lower scale and one-step cost constants

Differentiability gives the large-scale threshold used to absorb a single
lattice edge at a cut in regularity.tex, line 298.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

private theorem regStop_secondDiff_hasDerivAt (μ : PtNorm 1)
    (hd : Differentiable ℝ (slopeCost μ)) (t : ℝ) :
    HasDerivAt (secondDiff μ t) 0 0 := by
  have hg := (hd t).hasDerivAt
  have hplus : HasDerivAt (fun u : ℝ => t + u) 1 0 :=
    (hasDerivAt_id (0 : ℝ)).const_add t
  have hminus : HasDerivAt (fun u : ℝ => t - u) (-1) 0 :=
    (hasDerivAt_id (0 : ℝ)).const_sub t
  have hp := (show HasDerivAt (slopeCost μ) _ (t + 0) by rw [add_zero]; exact hg).scomp 0 hplus
  have hn := (show HasDerivAt (slopeCost μ) _ (t - 0) by rw [sub_zero]; exact hg).scomp 0 hminus
  have hp' : HasDerivAt (fun u => slopeCost μ (t + u)) (deriv (slopeCost μ) t) 0 := by
    simpa only [one_smul, Function.comp_def] using hp
  have hn' : HasDerivAt (fun u => slopeCost μ (t - u)) (-deriv (slopeCost μ) t) 0 := by
    simpa only [neg_smul, one_smul, Function.comp_def] using hn
  have heq : secondDiff μ t = fun u =>
      (slopeCost μ (t + u) + slopeCost μ (t - u)) / 2 - slopeCost μ t := by
    funext u
    rw [secondDiff]
  rw [heq]
  simpa only [Pi.add_apply, add_neg_cancel, zero_div] using
    ((hp'.add hn').div_const 2).sub_const (slopeCost μ t)

private theorem regStop_eventually_admissible (μ : PtNorm 1)
    (hd : Differentiable ℝ (slopeCost μ)) (t : ℝ) {R : ℝ} (hR : 0 < R) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) * secondDiff μ t (R ^ 2 / n) < R := by
  have hh := (regStop_secondDiff_hasDerivAt μ hd t).tendsto_slope_zero
  have hd0 : Tendsto (fun u => secondDiff μ t u / u) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    simpa only [zero_add, secondDiff_zero_right, sub_zero, smul_eq_mul, ← div_eq_inv_mul]
      using hh
  have hu : Tendsto (fun n : ℕ => R ^ 2 / (n : ℝ)) atTop (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_const_div_atTop_nhds_zero_nat _, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    exact (div_pos (sq_pos_of_pos hR) (by exact_mod_cast (show 0 < n by omega))).ne'
  have hlim := hd0.comp hu
  have hsmall := hlim.eventually (gt_mem_nhds (show 0 < 1 / R by positivity))
  filter_upwards [hsmall, eventually_ge_atTop (1 : ℕ)] with n hn hn1
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  change secondDiff μ t (R ^ 2 / (n : ℝ)) / (R ^ 2 / (n : ℝ)) < 1 / R at hn
  have h := (div_lt_iff₀ (div_pos (sq_pos_of_pos hR) hnpos)).mp hn
  have hrw : 1 / R * (R ^ 2 / (n : ℝ)) = R / (n : ℝ) := by
    field_simp
  rw [hrw] at h
  exact mul_comm (n : ℝ) _ ▸ (lt_div_iff₀ hnpos).mp h

/-- A fixed radius becomes admissible uniformly on the compact slope chart. -/
theorem regStop_scaleR_uniform_lower (μ : PtNorm 1)
    (hd : Differentiable ℝ (slopeCost μ)) {R : ℝ} (hR : 0 < R) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ m : ℕ, N ≤ m → ∀ t : ℝ, |t| ≤ 1 → R ≤ scaleR μ m t := by
  classical
  let U (n : ℕ) := {t : ℝ | (n : ℝ) * secondDiff μ t (R ^ 2 / n) < R}
  have hU (n : ℕ) : IsOpen (U n) := by
    have hg := hd.continuous
    have hf : Continuous (fun t => (n : ℝ) * secondDiff μ t (R ^ 2 / n)) := by
      unfold secondDiff
      exact continuous_const.mul ((((hg.comp (continuous_id.add continuous_const)).add
        (hg.comp (continuous_id.sub continuous_const))).div_const 2).sub hg)
    exact isOpen_lt hf continuous_const
  have hcover : Icc (-1 : ℝ) 1 ⊆ ⋃ n : {n : ℕ // 2 ≤ n}, U n := by
    intro t _
    obtain ⟨n, hn, ht⟩ := ((eventually_ge_atTop (2 : ℕ)).and
      (regStop_eventually_admissible μ hd t hR)).exists
    exact mem_iUnion.mpr ⟨⟨n, hn⟩, ht⟩
  obtain ⟨K, hK⟩ := isCompact_Icc.elim_finite_subcover (fun n : {n : ℕ // 2 ≤ n} => U n)
    (fun n => hU n) hcover
  refine ⟨max 2 (K.sup Subtype.val), le_max_left _ _, fun m hm t ht => ?_⟩
  obtain ⟨n, hnK, hn⟩ := mem_iUnion₂.mp (hK (abs_le.mp ht))
  have hnm : n.val ≤ m := (Finset.le_sup hnK).trans ((le_max_right _ _).trans hm)
  have hnpos : 0 < (n.val : ℝ) := by exact_mod_cast (show 0 < n.val from lt_of_lt_of_le (by decide)
    n.property)
  refine le_trans ?_ (scaleR_mono μ hnpos (by exact_mod_cast hnm) t)
  change (n.val : ℝ) * secondDiff μ t (R ^ 2 / (n.val : ℝ)) < R at hn
  rw [← scaleRA_one]
  apply le_scaleRA_of_mul_secondDiff_le μ (by norm_num : (0 : ℝ) < 1) hnpos t hR
  simpa only [one_pow, one_mul] using hn.le

/-- A bound for the supporting slope in terms of the vertical unit norm. -/
theorem regStop_abs_deriv_le (μ : PtNorm 1) {t : ℝ}
    (hd : DifferentiableAt ℝ (slopeCost μ) t) :
    |deriv (slopeCost μ) t| ≤ μ.val (pt2 0 1) := by
  have hp := reg_deriv_supporting_slope μ hd (t + 1)
  have hm := reg_deriv_supporting_slope μ hd (t - 1)
  have hplus := (abs_le.mp (abs_slopeCost_sub_le μ (t + 1) t)).2
  have hminus := (abs_le.mp (abs_slopeCost_sub_le μ (t - 1) t)).2
  rw [add_sub_cancel_left, mul_one] at hp
  rw [sub_sub_cancel_left, mul_neg_one] at hm
  rw [add_sub_cancel_left, abs_one, mul_one] at hplus
  rw [sub_sub_cancel_left, abs_neg, abs_one, mul_one] at hminus
  exact abs_le.mpr ⟨by linarith only [hm, hminus], by linarith only [hp, hplus]⟩

end FPPLattice
