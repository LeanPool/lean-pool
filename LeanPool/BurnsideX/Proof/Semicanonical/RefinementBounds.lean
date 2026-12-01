/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Lean.Elab.Tactic.Omega

/-! # Numerical bounds maintaining a long complementary barrier -/

@[expose] public section

namespace BurnsideX.Proof

/-- Under the scan's ambient bound κ+31, the actual complement budget
leaves at least 47 periods. Its upper budget lies below θ when θ≥n/2+15. -/
theorem refinement_complement_bounds (n d u v : ℕ) (hn : 491 ≤ n) (θ κ : ℚ)
    (hθ : (n : ℚ) / 2 + 15 ≤ θ) (hκ : κ ≤ (n : ℚ) - 108)
    (hu : (u : ℚ) ≤ (κ + 31) * d)
    (hlower : (n - 30) * d < u + v)
    (hupper : (v : ℚ) < ((n : ℚ) + 30 - θ) * d) :
    47 * d ≤ v ∧ (v : ℚ) < θ * d := by
  have hcast : ((n - 30 : ℕ) : ℚ) = (n : ℚ) - 30 := by
    rw [Nat.cast_sub (show 30 ≤ n by omega), Nat.cast_ofNat]
  have hbudget : (((n - 30 : ℕ) : ℚ) * d) < (u : ℚ) + v := by exact_mod_cast hlower
  have hpay : (κ + 31) * d + (47 : ℚ) * d ≤ ((n - 30 : ℕ) : ℚ) * d := by
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by rw [hcast]; linarith only [hκ]) (Nat.cast_nonneg _)
  constructor
  · have hq : (47 : ℚ) * d ≤ v := by linarith only [hpay, hbudget, hu]
    exact_mod_cast hq
  · exact hupper.trans_le (mul_le_mul_of_nonneg_right
      (by linarith only [hθ] : (n : ℚ) + 30 - θ ≤ θ) (Nat.cast_nonneg _))

/-- The paper's two concrete scan thresholds satisfy every required bound
at the smallest allowed exponent as well as all larger exponents. -/
theorem refinement_threshold_bounds (n : ℕ) (hn : 491 ≤ n) :
    (n : ℚ) / 2 + 15 + 31 ≤ (n : ℚ) / 2 + 135 ∧
    (n : ℚ) / 2 + 135 ≤ (n : ℚ) - 108 ∧
    (n : ℚ) / 2 + 135 + 31 ≤ (n - 46 : ℕ) := by
  have hnQ : (491 : ℚ) ≤ n := Nat.cast_le.mpr hn
  have hcast : ((n - 46 : ℕ) : ℚ) = (n : ℚ) - 46 := by
    rw [Nat.cast_sub (show 46 ≤ n by omega), Nat.cast_ofNat]
  rw [hcast]
  constructor
  · linarith only
  · constructor <;> linarith only [hnQ]

end BurnsideX.Proof
