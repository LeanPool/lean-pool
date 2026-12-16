/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module
public import LeanPool.ABCConjecture.ScaleBounds

/-!
# Comparing powers at the master scale
-/

public section
namespace OAI.NumberTheory.ABC
namespace Scale

theorem mul_power_le (σ : Scale) {c : ℝ} {a b : ℕ} (hc : c ≤ 10 ^ 10) (hab : a < b) :
    c * σ.S ^ a ≤ σ.S ^ b := by
  calc
    _ ≤ σ.S * σ.S ^ a := mul_le_mul_of_nonneg_right (hc.trans σ.hS)
      (pow_nonneg σ.S_pos.le _)
    _ = σ.S ^ (a+1) := by rw [pow_succ']
    _ ≤ σ.S ^ b := pow_le_pow_right₀ σ.S_gt_one.le hab

end Scale
end OAI.NumberTheory.ABC
