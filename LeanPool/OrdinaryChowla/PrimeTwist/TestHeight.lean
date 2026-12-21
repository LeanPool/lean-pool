/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.PrimeTwist.StripBudget

/-!
# Explicit height at a target edge density

The number of tests is linear in the inverse density. The height
also includes the cells for the simultaneous approximations.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

variable {α : Type*} {Y Q ρ K : ℝ} {A r J : ℕ}

/-- Number of auxiliary frequencies needed at a prescribed density. -/
def testCount (A : ℕ) (ρ : ℝ) := ⌈48 * ((A : ℝ) + 1) * detectionMain / ρ⌉₊ + 1

/-- Number of coordinate cells times the number of tests. -/
def testHeight (r A : ℕ) (K ρ : ℝ) :=
  (cellCount r K : ℝ) ^ r * testCount A ρ

/-- Prime count threshold term in the detection estimate. -/
def primeThreshold (A : ℕ) (Q : ℝ) :=
  48 * ((A : ℝ) + 1) * detectionError * ((dyadicPrimes Q).card : ℝ) ^ (-(2 : ℝ) / 3)

theorem testCount_pos (A : ℕ) (ρ : ℝ) : 0 < testCount A ρ := Nat.succ_pos _

theorem testHeight_nonneg (r A : ℕ) (K ρ : ℝ) : 0 ≤ testHeight r A K ρ := by
  unfold testHeight; positivity

theorem strip_cost_lt (hρ : 0 < ρ) (hQ : primeThreshold A Q ≤ ρ) :
    ((A : ℝ) + 1) * 12 * stripCost Q (testCount A ρ) < ρ := by
  have hcount : 48 * ((A : ℝ) + 1) * detectionMain / ρ < (testCount A ρ : ℝ) := by
    rw [testCount, Nat.cast_add, Nat.cast_one]
    exact (Nat.le_ceil _).trans_lt (lt_add_one _)
  have hj : (0 : ℝ) < testCount A ρ := by exact_mod_cast testCount_pos A ρ
  rw [div_lt_iff₀ hρ] at hcount
  have hmain : ((A : ℝ) + 1) * 12 * (detectionMain * 2 / (testCount A ρ : ℝ)) < ρ / 2 := by
    rw [← mul_div_assoc, div_lt_iff₀ hj]
    linarith
  rw [stripCost, mul_add]
  unfold primeThreshold at hQ
  linarith

theorem testHeight_le (r A : ℕ) (hρ : 0 < ρ) (hK : 1 ≤ K) :
    testHeight r A K ρ ≤
      (32 * ((r : ℝ) + 1) * K + 1) ^ r * (48 * ((A : ℝ) + 1) * detectionMain / ρ + 2) := by
  have hK₀ : 0 < K := by linarith
  have hc : (cellCount r K : ℝ) ≤ 32 * ((r : ℝ) + 1) * K + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hh := detectionMain_pos
  have ht : (testCount A ρ : ℝ) ≤ 48 * ((A : ℝ) + 1) * detectionMain / ρ + 2 := by
    rw [testCount, Nat.cast_add, Nat.cast_one]
    linarith [Nat.ceil_lt_add_one
      (show 0 ≤ 48 * ((A : ℝ) + 1) * detectionMain / ρ by positivity)]
  unfold testHeight
  exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hc _) ht (Nat.cast_nonneg _)
    (by positivity)

end Chowla.PrimeTwist.Spectrum
