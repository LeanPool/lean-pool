/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowWidth.Defs
import LeanPool.FPPFluctuations.Lattice.PowWidth.Comparison
import LeanPool.FPPFluctuations.Lattice.PowShrink.Secant
import LeanPool.FPPFluctuations.Lattice.PowShrink.Chart
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-! Power-type inverse estimates from the constant-delay width bound. -/

public section

namespace FPPLattice

open CurvatureVariance Set Filter

private theorem pow_shrink_exp_neg_log {d α : ℝ} (hd : 0 < d) :
    Real.exp (-α * (-Real.log d)) = d ^ α := by
  rw [Real.rpow_def_of_pos hd]
  congr 1; ring

private theorem pow_shrink_log_ge_of_le_exp {d l : ℝ} (hd : 0 < d) (h : d ≤ Real.exp (-l)) :
    l ≤ -Real.log d := by
  have hh := (Real.log_le_iff_le_exp hd).mpr h
  linarith only [hh]

/-- An exponential width bound gives a power lower bound on the tangent remainder. -/
theorem pow_shrink_tangent_power (μ : PtNorm 1) (hd : Differentiable ℝ (slopeCost μ))
    (hm : StrictMono (deriv (slopeCost μ))) {C α : ℝ} (hC : 0 < C) (hα : 0 < α) (hα₁ : α ≤ 1)
    (hwidth : ∀ᶠ l : ℝ in atTop, ∀ t : Icc (-1 : ℝ) 1, powWidth μ t l ≤ C * Real.exp (-α * l)) :
    ∃ p c : ℝ, 2 ≤ p ∧ 0 < c ∧
      ∀ t : ℝ, |t| ≤ 1 → ∀ u : ℝ, |u| ≤ 1 →
        c * |u| ^ p ≤ slopeCost μ (t + u) - slopeCost μ t - deriv (slopeCost μ) t * u := by
  obtain ⟨l₀, hl₀⟩ := eventually_atTop.mp hwidth
  let δ := Real.exp (-l₀)
  let A := max C (3 / δ ^ α)
  have hδ : 0 < δ := Real.exp_pos _
  have hA : 0 < A := hC.trans_le (le_max_left ..)
  have hinv (t : Icc (-1 : ℝ) 1) (s : ℝ) (hs : s ∈ Icc (-2 : ℝ) 2) :
      |s - t| ≤ A * |deriv (slopeCost μ) s - deriv (slopeCost μ) t| ^ α := by
    let d := |deriv (slopeCost μ) s - deriv (slopeCost μ) t|
    by_cases hzero : d = 0
    · have heq : s = (t : ℝ) := hm.injective (sub_eq_zero.mp (abs_eq_zero.mp hzero))
      rw [heq, sub_self, abs_zero]
      positivity
    have hd₀ : 0 < d := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hzero)
    change |s - t| ≤ A * d ^ α
    by_cases hh : d ≤ δ
    · have hj := pow_shrink_log_ge_of_le_exp hd₀ hh
      have hw : s ∈ powDerivativeWindow μ t (-Real.log d) := by
        exact ⟨hs, by rw [neg_neg, Real.exp_log hd₀]⟩
      refine (pow_abs_sub_center_le_width μ t _ hw).trans ((hl₀ _ hj t).trans ?_)
      rw [pow_shrink_exp_neg_log hd₀]
      exact mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg hd₀.le _)
    · have hdiam : |s - t| ≤ 3 := abs_le.mpr
        ⟨by linarith only [hs.1, t.property.2], by linarith only [hs.2, t.property.1]⟩
      refine hdiam.trans ?_
      calc
        3 = (3 / δ ^ α) * δ ^ α := (div_mul_cancel₀ _ (Real.rpow_pos_of_pos hδ _).ne').symm
        _ ≤ A * δ ^ α := mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg hδ.le _)
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hδ.le (le_of_not_ge hh) hα.le) hA.le
  let q := 1 / α
  have hq : 0 < q := by positivity
  have hq₁ : 1 ≤ q := (le_div_iff₀ hα).mpr (by simpa only [one_mul] using hα₁)
  refine ⟨q + 1, (1 / (2 * A)) ^ q / 2, by linarith only [hq₁], by positivity, ?_⟩
  intro t ht u hu
  let t₀ : Icc (-1 : ℝ) 1 := ⟨t, abs_le.mp ht⟩
  let d := deriv (slopeCost μ) (t + u / 2) - deriv (slopeCost μ) t
  have hmid : t + u / 2 ∈ Icc (-2 : ℝ) 2 := by
    exact ⟨by linarith only [(abs_le.mp ht).1, (abs_le.mp hu).1],
      by linarith only [(abs_le.mp ht).2, (abs_le.mp hu).2]⟩
  have h := hinv t₀ (t + u / 2) hmid
  change |t + u / 2 - t| ≤ A * |d| ^ α at h
  rw [add_sub_cancel_left, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
  have hh : |u| / (2 * A) ≤ |d| ^ α := by
    rw [← div_div, div_le_iff₀ hA]
    simpa only [mul_comm A] using h
  have hp := Real.rpow_le_rpow (by positivity) hh hq.le
  rw [← Real.rpow_mul (abs_nonneg d), mul_one_div, div_self hα.ne', Real.rpow_one] at hp
  have hsign : |d| * |u| = d * u := by
    rcases le_total 0 u with hu₀ | hu₀
    · have hd₀ : 0 ≤ d := sub_nonneg.mpr (hm.monotone (by linarith only [hu₀] : t ≤ t + u / 2))
      rw [abs_of_nonneg hd₀, abs_of_nonneg hu₀]
    · have hd₀ : d ≤ 0 := sub_nonpos.mpr (hm.monotone (by linarith only [hu₀] : t + u / 2 ≤ t))
      rw [abs_of_nonpos hd₀, abs_of_nonpos hu₀, neg_mul_neg]
  have hprod := mul_le_mul_of_nonneg_right hp (abs_nonneg u)
  rw [hsign] at hprod
  have htan := pow_shrink_tangent_ge_deriv_gap μ hd t u
  change d * (u / 2) ≤ _ at htan
  calc
    _ = (|u| / (2 * A)) ^ q * |u| / 2 := by
      rw [Real.rpow_add' (abs_nonneg u) (by linarith only [hq]), Real.rpow_one,
        div_eq_mul_inv |u|, Real.mul_rpow (abs_nonneg u) (by positivity), one_div]
      ring
    _ ≤ _ := by linarith only [hprod, htan]

/-- The exponential width bound gives uniform power control of the inverse support map. -/
theorem pow_shrink_circle_power (μ : PtNorm 1)
    (hS : StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1})
    (hC1 : IsC1HolderOnCircle μ (1 / 4))
    (hs : ∀ a b : ℝ, μ.val (pt2 a b) = μ.val (pt2 b a))
    (hr : ∀ a b : ℝ, μ.val (pt2 a b) = μ.val (pt2 a (-b)))
    {C α : ℝ} (hC : 0 < C) (hα : 0 < α)
    (hwidth : ∀ᶠ l : ℝ in atTop, ∀ t : Icc (-1 : ℝ) 1, powWidth μ t l ≤ C * Real.exp (-α * l)) :
    ∃ A : ℝ, 0 < A ∧ ∀ e e' : Pt 1, ‖e‖ = 1 → ‖e'‖ = 1 →
      ∀ d : ℝ, 0 < d → ‖fderiv ℝ (fun z => μ.val z) e - fderiv ℝ (fun z => μ.val z) e'‖ ≤ d →
        ‖e - e'‖ ≤ A * d ^ α := by
  obtain ⟨θ, hθ, hchart⟩ := pow_shrink_circle_le_width μ hS hC1 hs hr
  obtain ⟨l₀, hl₀⟩ := eventually_atTop.mp hwidth
  let δ := min θ (Real.exp (-l₀))
  have hδ : 0 < δ := lt_min hθ (Real.exp_pos _)
  let A := max (2 * C) (2 / δ ^ α)
  refine ⟨A, (by positivity : 0 < 2 * C).trans_le (le_max_left ..), fun e e' he he' d hd hD => ?_⟩
  by_cases hh : d ≤ δ
  · have hj := pow_shrink_log_ge_of_le_exp hd (hh.trans (min_le_right ..))
    obtain ⟨t, ht⟩ := hchart e e' he he' (-Real.log d) (hD.trans (hh.trans (min_le_left ..)))
      (by rwa [neg_neg, Real.exp_log hd])
    refine ht.trans ((mul_le_mul_of_nonneg_left (hl₀ _ hj t) (by norm_num)).trans ?_)
    rw [pow_shrink_exp_neg_log hd, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg hd.le _)
  · have hdiam := norm_sub_le e e'
    rw [he, he'] at hdiam
    norm_num at hdiam
    refine hdiam.trans ?_
    calc
      2 = (2 / δ ^ α) * δ ^ α := (div_mul_cancel₀ _ (Real.rpow_pos_of_pos hδ _).ne').symm
      _ ≤ (2 / δ ^ α) * d ^ α :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hδ.le (le_of_not_ge hh) hα.le) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg hd.le _)

end FPPLattice
