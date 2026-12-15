/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Basic.ENNReal.Inv

/-! Absorption of the moment term with a coefficient bounded by one half
(pl:5126–5131). -/

public section

open scoped NNReal ENNReal

namespace FPPCurvature

/-- Absorption (pl:5126–5131). -/
theorem le_two_mul_add_of_le_add_mul {a b c X : ℝ≥0∞} (hX : X ≠ ⊤) (hc : c ≤ 1 / 2)
    (h : X ≤ a + c * X + b) : X ≤ 2 * a + 2 * b := by
  have hcX : c * X ≤ X / 2 := by
    simpa only [one_div, ENNReal.div_eq_inv_mul] using mul_le_mul_left hc X
  have hhalf : X / 2 ≠ ⊤ := ne_top_of_le_ne_top hX ENNReal.half_le_self
  have hadd : X / 2 + X / 2 ≤ (a + b) + X / 2 := calc
    X / 2 + X / 2 = X := ENNReal.add_halves X
    _ ≤ a + c * X + b := h
    _ ≤ a + X / 2 + b := add_le_add_left (add_le_add_right hcX a) b
    _ = (a + b) + X / 2 := add_right_comm _ _ _
  have hle : X / 2 ≤ a + b := (ENNReal.add_le_add_iff_right hhalf).mp hadd
  calc
    X = X / 2 + X / 2 := (ENNReal.add_halves X).symm
    _ ≤ (a + b) + (a + b) := add_le_add hle hle
    _ = 2 * a + 2 * b := by rw [add_add_add_comm, two_mul, two_mul]

end FPPCurvature
