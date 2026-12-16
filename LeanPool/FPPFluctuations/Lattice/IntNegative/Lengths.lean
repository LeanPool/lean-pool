/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntCoordinates
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform bounds for the integer lengths of the blocks and the remainder. -/

public section

namespace FPPLattice

/-- Each rounded duration is comparable to the test length, uniformly over the finite list. -/
theorem int_negative_duration_bounds (H : Finset ℚ) (hH : ∀ h ∈ H, 0 < h) :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ h ∈ H, ∀ n : ℕ, L ≤ n →
      n ≤ L * intDuration h n ∧ intDuration h n ≤ L * n := by
  let f (h : ℚ) : ℝ := (h : ℝ) + 2 / (h : ℝ)
  obtain ⟨L, hL⟩ := exists_nat_ge (1 + ∑ h ∈ H, f h)
  have hf h (hh : h ∈ H) : 0 ≤ f h := by
    have hh' : 0 < (h : ℝ) := by exact_mod_cast hH h hh
    dsimp [f]
    positivity
  have hL₁ : 1 ≤ L := by
    have hs := Finset.sum_nonneg hf
    exact_mod_cast (show (1 : ℝ) ≤ L by linarith only [hs, hL])
  refine ⟨L, hL₁, fun h hh n hn => ?_⟩
  have hh' : 0 < (h : ℝ) := by exact_mod_cast hH h hh
  have hsum : f h ≤ ∑ j ∈ H, f j := Finset.single_le_sum hf hh
  have hdiv : 2 / (h : ℝ) ≤ L := by
    dsimp [f] at hsum
    linarith only [hL, hsum, hh']
  have hhL : (h : ℝ) ≤ L := by
    dsimp [f] at hsum
    linarith only [hL, hsum, (show 0 ≤ 2 / (h : ℝ) by positivity)]
  have hn' : (L : ℝ) ≤ n := by exact_mod_cast hn
  have htwo : 2 ≤ (h : ℝ) * n := by
    rw [mul_comm]
    exact (div_le_iff₀ hh').mp (hdiv.trans hn')
  have htwoL : 2 ≤ (L : ℝ) * h := (div_le_iff₀ hh').mp hdiv
  have hfloor : (h : ℝ) * n < (intDuration h n : ℝ) + 1 := by
    rw [intDuration, Int.floor_toNat]
    exact Nat.lt_floor_add_one _
  have hlow : (h : ℝ) * n / 2 ≤ (intDuration h n : ℝ) := by
    linarith only [htwo, hfloor]
  have hupp : (intDuration h n : ℝ) ≤ (h : ℝ) * n := by
    rw [intDuration, Int.floor_toNat]
    exact Nat.floor_le (mul_nonneg hh'.le (Nat.cast_nonneg n))
  constructor
  · have hL₀ : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    have hhL' : (1 : ℝ) ≤ L * h / 2 := by linarith only [htwoL]
    have hreal : (n : ℝ) ≤ (L : ℝ) * (intDuration h n : ℝ) := calc
      (n : ℝ) = 1 * n := (one_mul _).symm
      _ ≤ ((L : ℝ) * h / 2) * n := mul_le_mul_of_nonneg_right hhL' (Nat.cast_nonneg n)
      _ = (L : ℝ) * (h * n / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlow hL₀
    exact_mod_cast hreal
  · exact_mod_cast hupp.trans (mul_le_mul_of_nonneg_right hhL (Nat.cast_nonneg n))

/-- Once the test length is positive, the target length is at most twice its quotient scale. -/
theorem int_negative_target_le (N M : ℕ) (hM : 0 < M) (hn : 1 ≤ N / M) :
    N ≤ 2 * M * (N / M) := by
  have hr := Nat.mod_lt N hM
  have hd := Nat.mod_add_div N M
  have hMn : M ≤ M * (N / M) := by
    simpa only [mul_one] using Nat.mul_le_mul_left M hn
  rw [mul_assoc, two_mul]
  omega

/-- A fixed target-to-test ratio gives lower and upper bounds on the block count. -/
theorem int_negative_block_count {N n m L M J : ℕ}
    (hm : 0 < m) (hlower : n ≤ L * m) (hupper : m ≤ L * n)
    (hM : J * L ≤ M) (hnN : M * n ≤ N) (hNn : N ≤ 2 * M * n) :
    J ≤ N / m ∧ N / m ≤ 2 * M * L := by
  constructor
  · apply (Nat.le_div_iff_mul_le hm).mpr
    calc
      J * m ≤ J * (L * n) := Nat.mul_le_mul_left J hupper
      _ = (J * L) * n := (Nat.mul_assoc ..).symm
      _ ≤ M * n := Nat.mul_le_mul_right n hM
      _ ≤ N := hnN
  · refine Nat.le_of_mul_le_mul_right (c := m) ?_ hm
    calc
      N / m * m ≤ N := Nat.div_mul_le_self N m
      _ ≤ 2 * M * n := hNn
      _ ≤ (2 * M) * (L * m) := Nat.mul_le_mul_left _ hlower
      _ = 2 * M * L * m := (Nat.mul_assoc ..).symm

end FPPLattice
