/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Sieve.Limit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Choosing the sieve depth for exponential accuracy

A depth linear in r suffices for error at most 2⁻ʳ even after an
arbitrary fixed power of the majorization loss. The depth and the
threshold do not depend on the cyclic group or the window. -/

@[expose] public section
noncomputable section
open Filter OAI.Erdos3
open scoped Topology

namespace Chowla.Sieve

private lemma split_error {R t : ℕ} (h : 2 * t ≤ R) :
    (2⁻¹ : ℝ) ^ R ≤ (3 / 4 : ℝ) ^ R * (2⁻¹ : ℝ) ^ t := by
  calc
    _ = (3 / 4 : ℝ) ^ R * (2 / 3 : ℝ) ^ R := by rw [← mul_pow]; norm_num
    _ ≤ (3 / 4 : ℝ) ^ R * (2 / 3 : ℝ) ^ (2 * t) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) h)
        (by positivity)
    _ ≤ _ := by
      rw [pow_mul]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by norm_num) _) (by positivity)

variable {s : ℕ}

theorem calibrate_uniformity (hs : 0 < s) (a : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ r R : ℕ, C * (r + 1) ≤ R →
      ∀ {P N : ℕ} [NeZero N], threshold s R ≤ P → P ≤ N → ∀ lo hi,
        loss s R ^ a * gowersNorm s (fluctuation s R P lo hi (N := N)) ≤ (2⁻¹ : ℝ) ^ r := by
  let A := lossConstant s ^ (a * 2 ^ s) * uniformityConstant s
  let d := 9 * (a * 2 ^ s)
  have hA : 0 ≤ A := mul_nonneg (pow_nonneg (lossConstant_pos s).le _)
    (uniformityConstant_nonneg s)
  have hl : Tendsto (fun R : ℕ => A * ((R : ℝ) ^ d * (3 / 4 : ℝ) ^ R)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_const_mul_const_pow_of_lt_one d (by norm_num : (0 : ℝ) ≤ 3 / 4)
        (by norm_num)).const_mul A
  obtain ⟨B, hB⟩ := eventually_atTop.mp (hl.eventually (gt_mem_nhds zero_lt_one))
  let C := B + 2 * 2 ^ s
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C, hC, ?_⟩
  intro r R hR P N _ hP hN lo hi
  have hCR : C ≤ R := (Nat.le_mul_of_pos_right C (Nat.succ_pos r)).trans hR
  have hR' := hC.trans_le hCR
  have hb := hB R ((Nat.le_add_right B _).trans hCR)
  have hr : 2 * (r * 2 ^ s) ≤ R := by
    refine le_trans ?_ hR
    rw [show 2 * (r * 2 ^ s) = (2 * 2 ^ s) * r by ring]
    exact Nat.mul_le_mul (Nat.le_add_left _ _) (Nat.le_succ _)
  apply le_of_pow_le_pow_left₀ (by positivity : (2 : ℕ) ^ s ≠ 0) (by positivity)
  refine (power_uniformity hs hR' hP hN a lo hi).trans ?_
  calc
    _ ≤ A * ((R : ℝ) ^ d * ((3 / 4 : ℝ) ^ R * (2⁻¹ : ℝ) ^ (r * 2 ^ s))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (split_error hr)
        (by positivity)) hA
    _ = (A * ((R : ℝ) ^ d * (3 / 4 : ℝ) ^ R)) * (2⁻¹ : ℝ) ^ (r * 2 ^ s) := by ring
    _ ≤ _ := by
      rw [← pow_mul]
      exact mul_le_of_le_one_left (by positivity) hb.le

theorem calibrate_loss (hs : 0 < s) :
    ∃ C : ℕ, 0 < C ∧ ∀ r R : ℕ, C * (r + 1) ≤ R →
      ∀ {P N : ℕ} [NeZero N], threshold s R ≤ P → P ≤ N → ∀ lo hi,
        loss s R * gowersNorm s (fluctuation s R P lo hi (N := N)) ≤ (2⁻¹ : ℝ) ^ r := by
  simpa only [pow_one] using calibrate_uniformity hs 1

end Chowla.Sieve
