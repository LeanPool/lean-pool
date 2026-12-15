/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.StripCompare.Boxes
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! A fourth power of the logarithm accommodates the finite-box test and its tail. -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

private theorem reg_direction_box_card_sq_le (M n : ℕ) (hn : 1 ≤ n) :
    ((stripCompareBox 0 (M * n)).card : ℝ) ^ 2 ≤
      (2 * (M : ℝ) + 1) ^ 4 * (n : ℝ) ^ 4 := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hc : ((stripCompareBox 0 (M * n)).card : ℝ) ≤ (2 * (M : ℝ) * n + 1) ^ 2 := by
    exact_mod_cast (show (stripCompareBox 0 (M * n)).card ≤ (2 * M * n + 1) ^ 2 by
      simpa only [mul_assoc] using stripCompare_card_box_le 0 (M * n))
  have hr : 2 * (M : ℝ) * n + 1 ≤ (2 * (M : ℝ) + 1) * n := by
    rw [add_mul, one_mul]
    exact add_le_add_right hn' _
  calc
    _ ≤ ((2 * (M : ℝ) * n + 1) ^ 2) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hc 2
    _ ≤ (((2 * (M : ℝ) + 1) * n) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) hr 2) 2
    _ = _ := by ring

/-- At the fourth-log-power cutoff the pair-test error, including the number of ordered
pairs in the box, and the exponential localization error both decay faster than any power. -/
theorem reg_direction_eventually_cutoff (M : ℕ) {c T p : ℝ}
    (hc : 0 < c) (hT : 1 ≤ T) :
    ∀ᶠ n : ℕ in atTop,
      let R := Real.log n ^ (4 : ℕ)
      T ≤ R ∧ R ≤ (n : ℝ) / 4 ∧
        ((stripCompareBox 0 (M * n)).card : ℝ) ^ 2 * Real.exp (-Real.sqrt R) ≤
          (2 * (M : ℝ) + 1) ^ 4 * (n : ℝ) ^ (-p) ∧
        Real.exp (-(c * n)) ≤ (n : ℝ) ^ (-p) := by
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop := Real.tendsto_log_atTop.comp hnat
  have hsmall := ((Real.isLittleO_pow_log_id_atTop (n := 4)).comp_tendsto hnat).bound
    (show (0 : ℝ) < 1 / 4 by norm_num)
  have htail := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p c hc).comp hnat).eventually
    (eventually_lt_nhds (show (0 : ℝ) < 1 from one_pos))
  filter_upwards [hlog.eventually_ge_atTop (max T (p + 4)), hsmall, htail,
    eventually_ge_atTop (1 : ℕ)] with n hlogn hclose htailn hn
  let R := Real.log n ^ (4 : ℕ)
  let q := p + 4
  have hlogT : T ≤ Real.log n := (le_max_left _ _).trans hlogn
  have hlogq : q ≤ Real.log n := (le_max_right _ _).trans hlogn
  have hs : 1 ≤ Real.log n := hT.trans hlogT
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans_le hn'
  have hR : T ≤ R := hlogT.trans (by
    simpa only [pow_one] using (pow_le_pow_right₀ hs (by decide : (1 : ℕ) ≤ 4)))
  have hRn : R ≤ (n : ℝ) / 4 := by
    change ‖R‖ ≤ (1 / 4 : ℝ) * ‖(n : ℝ)‖ at hclose
    rw [Real.norm_of_nonneg (by dsimp [R]; positivity), Real.norm_of_nonneg hn₀.le] at hclose
    linarith only [hclose]
  have hsqrt : Real.sqrt R = Real.log n ^ (2 : ℕ) := by
    rw [show R = (Real.log n ^ (2 : ℕ)) ^ (2 : ℕ) by dsimp [R]; ring,
      Real.sqrt_sq (sq_nonneg _)]
  have he : Real.exp (-Real.sqrt R) ≤ (n : ℝ) ^ (-q) := by
    rw [hsqrt, Real.rpow_def_of_pos hn₀]
    apply Real.exp_le_exp.mpr
    dsimp only [q] at hlogq ⊢
    linarith only [mul_le_mul_of_nonneg_right hlogq (zero_le_one.trans hs)]
  refine ⟨hR, hRn, ?_, ?_⟩
  · have hpoly : (n : ℝ) ^ 4 * Real.exp (-Real.sqrt R) ≤ (n : ℝ) ^ (-p) := by
      calc
        _ ≤ (n : ℝ) ^ 4 * (n : ℝ) ^ (-q) := mul_le_mul_of_nonneg_left he (by positivity)
        _ = (n : ℝ) ^ (-p) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hn₀]
          congr 1
          dsimp [q]
          norm_num
    calc
      _ ≤ ((2 * (M : ℝ) + 1) ^ 4 * (n : ℝ) ^ 4) * Real.exp (-Real.sqrt R) :=
        mul_le_mul_of_nonneg_right (reg_direction_box_card_sq_le M n hn) (Real.exp_nonneg _)
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hpoly (by positivity)
  · simp only [Function.comp_apply, neg_mul] at htailn
    rw [Real.rpow_neg hn₀.le, ← one_div]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hn₀ p)).2 (by simpa only [mul_comm] using htailn.le)

end FPPLattice
