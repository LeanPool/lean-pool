/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.FixedTargetFourierLimits.TVSecondDifference

public import LeanPool.FixedTargetFourierLimits.C153PoissonSmoothing
/-! # Averaging the fast-process smoothing bound

Appendix D.1's binomial average over eligible triples, followed by its Poisson
average over the number of reset attempts. The connection to the fast physical
displacement requires the separate conditional-law decomposition.
-/

@[expose] public section

open scoped NNReal BigOperators

namespace C153.FastSmoothing

open IntegerSmoothing CXS61Lean3.TV

/-- Averaging the reciprocal reset count includes the event of no attempts. -/
theorem poisson_inverse_count {rate : ℝ≥0} (hrate : 0 < rate) :
    HasSum (fun n : ℕ ↦ poissonNat rate n / ((n : ℝ) + 1))
      ((1 - Real.exp (-(rate : ℝ))) / (rate : ℝ)) := by
  have hrater : (rate : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hrate)
  have h : HasSum (fun n ↦ poissonNat rate (n + 1))
      (1 - Real.exp (-(rate : ℝ))) := by
    have ht := (hasSum_nat_add_iff' (f := poissonNat rate) 1).2 (poissonNat_hasSum rate)
    simpa [poissonNat] using ht
  convert h.div_const (rate : ℝ) using 1
  funext n
  unfold poissonNat
  rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  field_simp

/-- Appendix D.1 scalar bound after the eligible-center conditional law is identified. -/
theorem averaged_second_difference {rate : ℝ≥0} (hrate : 0 < rate)
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    (∑' n : ℕ, poissonNat rate n *
      binExpect ((n + 1) / 3) ((1 - p) ^ 2) (fun k ↦ secondDiffL1 k p)) ≤
      3 * Real.sqrt 2 / ((rate : ℝ) * p * (1 - p) ^ 3) := by
  let A := 3 * Real.sqrt 2 / (p * (1 - p) ^ 3)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hrater : 0 < (rate : ℝ) := by exact_mod_cast hrate
  have hN := (poisson_inverse_count hrate).mul_left A
  have hpoint (n : ℕ) :
      binExpect ((n + 1) / 3) ((1 - p) ^ 2) (fun k ↦ secondDiffL1 k p) ≤
        A / ((n : ℝ) + 1) := by
    let m := (n + 1) / 3
    have hm : (n : ℝ) + 1 ≤ 3 * ((m : ℝ) + 1) := by
      exact_mod_cast (show n + 1 ≤ 3 * (m + 1) by dsimp [m]; omega)
    have hq1 : (1 - p) ^ 2 ≤ 1 := by
      nlinarith only [hp, hp1, mul_nonneg hp.le (sub_nonneg.mpr hp1.le)]
    refine (binomial_averaged_secondDiff_bound m hp hp1 (by positivity) hq1).trans ?_
    have hpc : 0 < p * (1 - p) ^ 3 := by positivity
    have hmR : 0 < (m : ℝ) + 1 := by positivity
    have hnR : 0 < (n : ℝ) + 1 := by positivity
    have hs : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
    unfold A
    rw [show p * (1 - p) * (1 - p) ^ 2 * ((m : ℝ) + 1) =
      (p * (1 - p) ^ 3) * ((m : ℝ) + 1) by ring]
    apply (div_le_div_iff₀ (mul_pos hpc hmR) (by positivity : 0 < (n : ℝ) + 1)).2
    rw [div_mul_eq_mul_div, le_div_iff₀ hpc]
    nlinarith only [mul_le_mul_of_nonneg_left hm (mul_nonneg hs hpc.le)]
  have hnonneg (n : ℕ) :
      0 ≤ poissonNat rate n *
        binExpect ((n + 1) / 3) ((1 - p) ^ 2) (fun k ↦ secondDiffL1 k p) := by
    apply mul_nonneg (poissonNat_nonneg _ _)
    unfold binExpect secondDiffL1
    apply Finset.sum_nonneg
    intro k _
    exact mul_nonneg (binMass_nonneg _ (by positivity)
      (by nlinarith only [hp, hp1, mul_nonneg hp.le (sub_nonneg.mpr hp1.le)]) _)
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hdom (n : ℕ) : poissonNat rate n *
      binExpect ((n + 1) / 3) ((1 - p) ^ 2) (fun k ↦ secondDiffL1 k p) ≤
      A * (poissonNat rate n / ((n : ℝ) + 1)) := by
    calc
      _ ≤ poissonNat rate n * (A / ((n : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left (hpoint n) (poissonNat_nonneg _ _)
      _ = _ := by ring
  have hsumm := Summable.of_nonneg_of_le hnonneg hdom hN.summable
  calc
    _ ≤ ∑' n : ℕ, A * (poissonNat rate n / ((n : ℝ) + 1)) :=
      hsumm.tsum_le_tsum hdom hN.summable
    _ = A * ((1 - Real.exp (-(rate : ℝ))) / (rate : ℝ)) := hN.tsum_eq
    _ ≤ A * (1 / (rate : ℝ)) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (sub_le_self _ (Real.exp_pos _).le) hrater.le) hA
    _ = _ := by simp only [A, div_eq_mul_inv, mul_inv_rev]; ring

/-- The scalar Appendix D.1 estimate with the printed constant and rate binding. -/
theorem averaged_second_difference_le_five {rate : ℝ≥0} (hrate : 0 < rate)
    {p h t : ℝ} (hp : 0 < p) (hp37 : p ≤ 1 / 37)
    (hh : 0 < h) (ht : 0 < t) (hr : (rate : ℝ) * p = h * t) :
    (∑' n : ℕ, poissonNat rate n *
      binExpect ((n + 1) / 3) ((1 - p) ^ 2) (fun k ↦ secondDiffL1 k p)) ≤
      5 / (h * t) := by
  have hp1 : p < 1 := hp37.trans_lt (by norm_num)
  have hs : Real.sqrt 2 ≤ 10 / 7 := by
    rw [Real.sqrt_le_iff]
    norm_num
  have hpow : (36 / 37 : ℝ) ^ 3 ≤ (1 - p) ^ 3 := by
    gcongr
    linarith only [hp37]
  have hconst : 3 * Real.sqrt 2 ≤ 5 * (1 - p) ^ 3 := by
    linarith only [hs, hpow]
  refine (averaged_second_difference hrate hp hp1).trans ?_
  rw [hr]
  calc
    _ ≤ (5 * (1 - p) ^ 3) / (h * t * (1 - p) ^ 3) :=
      div_le_div_of_nonneg_right hconst (by positivity)
    _ = _ := by field_simp

end C153.FastSmoothing
