/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import LeanPool.FPPFluctuations.Lattice.C1.Chart
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import LeanPool.FPPFluctuations.Lattice.Convex.Secant
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Differentiability and Hölder regularity from second differences

The secant argument in the proof of Theorem B in the pinned `scales.tex`,
line 648, first gives regularity in the slope chart and then on the circle.
-/

public section

namespace FPPLattice

open CurvatureVariance Set Filter
open scoped Topology

/-- The gap between the right and left secants controls the gap between the one-sided derivatives.
-/
private theorem scRegDet_derivWithin_gap_le (μ : PtNorm 1) (t : ℝ) {u : ℝ} (hu : 0 < u) :
    derivWithin (slopeCost μ) (Ioi t) t - derivWithin (slopeCost μ) (Iio t) t ≤
      2 * secondDiff μ t u / u := by
  have hc := slopeCost_convexOn μ
  have ht : t ∈ interior (univ : Set ℝ) := by simp only [interior_univ, mem_univ]
  have hr := hc.rightDeriv_le_slope_of_mem_interior ht (mem_univ (t + u)) (lt_add_of_pos_right _ hu)
  have hl := hc.slope_le_leftDeriv_of_mem_interior (mem_univ (t - u)) ht (sub_lt_self _ hu)
  rw [slope_def_field, add_sub_cancel_left] at hr
  rw [slope_def_field, sub_sub_cancel] at hl
  calc
    _ ≤ (slopeCost μ (t + u) - slopeCost μ t) / u -
        (slopeCost μ t - slopeCost μ (t - u)) / u := sub_le_sub hr hl
    _ = _ := by rw [← sub_div, secondDiff]; ring

private theorem scRegDet_le_zero_of_eventually_le_rpow {b K α : ℝ} (hα : 0 < α)
    (h : ∀ u : ℝ, 0 < u → u ≤ 1 → b ≤ K * u ^ α) : b ≤ 0 := by
  have hcont : ContinuousAt (fun u : ℝ => K * u ^ α) 0 :=
    continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inr hα.le))
  have hlim : Tendsto (fun u : ℝ => K * u ^ α) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow hα.ne', mul_zero] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto hlim
  have hsmall : ∀ᶠ u in 𝓝[>] (0 : ℝ), u < 1 :=
    (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hsmall] with u hu hu₁
  exact h u hu hu₁.le

private theorem scRegDet_differentiableAt_of_derivWithin_eq (μ : PtNorm 1) (t : ℝ)
    (heq : derivWithin (slopeCost μ) (Iio t) t = derivWithin (slopeCost μ) (Ioi t) t) :
    DifferentiableAt ℝ (slopeCost μ) t := by
  have hc := slopeCost_convexOn μ
  have ht : t ∈ interior (univ : Set ℝ) := by simp only [interior_univ, mem_univ]
  have hl := hc.hasDerivWithinAt_leftDeriv_of_mem_interior ht
  have hr := hc.hasDerivWithinAt_rightDeriv_of_mem_interior ht
  have hlt : t ∉ Iio t := lt_irrefl t
  have hgt : t ∉ Ioi t := lt_irrefl t
  rw [heq] at hl
  have hderiv : HasDerivAt (slopeCost μ) (derivWithin (slopeCost μ) (Ioi t) t) t :=
    hasDerivAt_iff_tendsto_slope_left_right.mpr
      ⟨(hasDerivWithinAt_iff_tendsto_slope' hlt).mp hl,
        (hasDerivWithinAt_iff_tendsto_slope' hgt).mp hr⟩
  exact hderiv.differentiableAt

/-- A second-difference bound with exponent greater than one forces the one-sided derivatives
to agree at every point where the bound holds. -/
theorem differentiableAt_slopeCost_of_secondDiff_le_rpow (μ : PtNorm 1) {e C T : ℝ}
    (he : 1 < e) (h : ∀ t : ℝ, |t| ≤ T → ∀ u : ℝ, 0 < u → u ≤ 1 → secondDiff μ t u ≤ C * u ^ e) :
    ∀ t : ℝ, |t| ≤ T → DifferentiableAt ℝ (slopeCost μ) t := by
  intro t ht
  have hc := slopeCost_convexOn μ
  have hti : t ∈ interior (univ : Set ℝ) := by simp only [interior_univ, mem_univ]
  apply scRegDet_differentiableAt_of_derivWithin_eq
  refine le_antisymm (hc.leftDeriv_le_rightDeriv_of_mem_interior hti) (sub_nonpos.mp ?_)
  apply scRegDet_le_zero_of_eventually_le_rpow (K := 2 * C) (sub_pos.mpr he)
  intro u hu hu₁
  calc
    _ ≤ 2 * secondDiff μ t u / u := scRegDet_derivWithin_gap_le μ t hu
    _ ≤ 2 * (C * u ^ e) / u :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (h t ht u hu hu₁) (by norm_num)) hu.le
    _ = _ := by rw [Real.rpow_sub_one hu.ne', ← mul_div_assoc, mul_assoc]

private theorem scRegDet_abs_deriv_le (μ : PtNorm 1) (t : ℝ) :
    |deriv (slopeCost μ) t| ≤ μ.val (pt2 0 1) := by
  rw [← Real.norm_eq_abs]
  apply norm_deriv_le_of_lip' (apply_nonneg _ _)
  filter_upwards with s
  simpa only [Real.norm_eq_abs] using abs_slopeCost_sub_le μ s t

/-- Short secants give the Hölder bound locally, and the bound on the derivative covers distances
greater than one. -/
theorem abs_deriv_slopeCost_sub_le_of_secondDiff_le_rpow (μ : PtNorm 1) {e C : ℝ} (he : 1 < e)
    (h : ∀ t : ℝ, |t| ≤ 2 → ∀ u : ℝ, 0 < u → u ≤ 1 → secondDiff μ t u ≤ C * u ^ e) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ s ∈ Icc (-2 : ℝ) 2, ∀ t ∈ Icc (-2 : ℝ) 2,
      |deriv (slopeCost μ) s - deriv (slopeCost μ) t| ≤ C' * |s - t| ^ (e - 1) := by
  let L : ℝ := μ.val (pt2 0 1)
  have hL : 0 ≤ L := apply_nonneg _ _
  let M : ℝ := max (4 * C) (2 * L + 1)
  have hM : 0 < M := (by linarith only [hL] : 0 < 2 * L + 1).trans_le (le_max_right _ _)
  have hd := differentiableAt_slopeCost_of_secondDiff_le_rpow μ he h
  have hordered (s t : ℝ) (hs : |s| ≤ 2) (ht : |t| ≤ 2) (hst : t < s) :
      |deriv (slopeCost μ) s - deriv (slopeCost μ) t| ≤ M * |s - t| ^ (e - 1) := by
    let u := s - t
    have hu : 0 < u := sub_pos.mpr hst
    have htu : t + u = s := by dsimp [u]; ring
    rw [abs_of_pos hu]
    by_cases hshort : u ≤ 1
    · have hsec := abs_deriv_sub_deriv_le μ hu (hd t ht) (htu ▸ hd s hs)
      rw [htu] at hsec
      calc
        _ ≤ 2 * (secondDiff μ t u + secondDiff μ s u) / u := hsec
        _ ≤ 2 * (C * u ^ e + C * u ^ e) / u :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (add_le_add (h t ht u hu hshort) (h s hs u hu hshort))
              (by norm_num)) hu.le
        _ = 4 * C * u ^ (e - 1) := by rw [Real.rpow_sub_one hu.ne']; ring
        _ ≤ M * u ^ (e - 1) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hu.le _)
    · have hpow : 1 ≤ u ^ (e - 1) := Real.one_le_rpow (le_of_not_ge hshort) (sub_nonneg.mpr he.le)
      calc
        _ ≤ |deriv (slopeCost μ) s| + |deriv (slopeCost μ) t| := by
          simpa only [sub_zero, zero_sub, abs_neg] using
            abs_sub_le (deriv (slopeCost μ) s) 0 (deriv (slopeCost μ) t)
        _ ≤ L + L := add_le_add (scRegDet_abs_deriv_le μ s) (scRegDet_abs_deriv_le μ t)
        _ ≤ M * 1 := by
          rw [mul_one]
          exact (by linarith : L + L ≤ 2 * L + 1).trans (le_max_right _ _)
        _ ≤ M * u ^ (e - 1) := mul_le_mul_of_nonneg_left hpow hM.le
  refine ⟨M, hM, fun s hs t ht => ?_⟩
  have hs' : |s| ≤ 2 := abs_le.mpr hs
  have ht' : |t| ≤ 2 := abs_le.mpr ht
  rcases lt_trichotomy t s with hlt | rfl | hgt
  · exact hordered s t hs' ht' hlt
  · simp only [sub_self, abs_zero, Real.zero_rpow (sub_pos.mpr he).ne', mul_zero, le_refl]
  · simpa only [abs_sub_comm t s, abs_sub_comm (deriv (slopeCost μ) t) (deriv (slopeCost μ) s)]
      using hordered t s ht' hs' hgt

/-- Restrict the slope estimates to the charts used to cover the Euclidean circle. -/
theorem isC1HolderOnCircle_of_secondDiff_le_rpow (μ : PtNorm 1)
    (hswap : ∀ a b : ℝ, μ.val (pt2 a b) = μ.val (pt2 b a))
    (hrefl : ∀ a b : ℝ, μ.val (pt2 a b) = μ.val (pt2 a (-b))) {e C : ℝ} (he : 1 < e) (he' : e ≤ 2)
    (h : ∀ t : ℝ, |t| ≤ 2 → ∀ u : ℝ, 0 < u → u ≤ 1 → secondDiff μ t u ≤ C * u ^ e) :
    IsC1HolderOnCircle μ (e - 1) := by
  have hsub : Icc (-1 : ℝ) 1 ⊆ Icc (-2 : ℝ) 2 :=
    Icc_subset_Icc (by norm_num) (by norm_num)
  apply isC1HolderOnCircle_of_slopeCost μ (sub_pos.mpr he) (by linarith only [he']) hswap hrefl
  · exact fun t ht => differentiableAt_slopeCost_of_secondDiff_le_rpow μ he h t
      (abs_le.mpr (hsub ht))
  · obtain ⟨C', _, hC'⟩ := abs_deriv_slopeCost_sub_le_of_secondDiff_le_rpow μ he h
    exact ⟨C', fun s hs t ht => hC' s (hsub hs) t (hsub ht)⟩

end FPPLattice
