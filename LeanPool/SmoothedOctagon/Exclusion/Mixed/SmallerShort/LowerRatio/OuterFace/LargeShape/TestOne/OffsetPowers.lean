/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

-- Modified by Lean Pool contributors for the Lean and Mathlib port.

module

public import Mathlib.Basic.Real.Basic

/-! # Bounds on offset powers for the outer-face slope certificates -/

@[expose] public section

namespace SmoothedOctagon

/-- Bound successive powers of the nonnegative offset from `x = 3/2`. -/
theorem lro_pow_succ_le_half {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1 / 2) (n : ℕ) :
    z ^ (n + 1) ≤ z ^ n * (1 / 2) := by
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_left hz1 (pow_nonneg hz0 n)

end SmoothedOctagon
