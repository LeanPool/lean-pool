/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

/-
Modified from vltanh/lean4-opaque-sets for Lean Pool.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-! # Scalar inequalities for the coarea and cone estimates -/

@[expose] public section

namespace OpaqueSets

/-- Removing a coarea normalization factor in (0,1]. -/
theorem unnormalizeGap (area surface factor target : ℝ)
    (hf : 0 < factor) (hf1 : factor ≤ 1)
    (ht : 0 ≤ target)
    (h : target ≤ factor * (area - surface / 2)) :
    target ≤ area - surface / 2 := by
  have hgap : 0 ≤ area - surface / 2 := by
    by_contra! hneg
    have hp := mul_neg_of_pos_of_neg hf hneg
    linarith
  calc
    target ≤ factor * (area - surface / 2) := h
    _ ≤ 1 * (area - surface / 2) :=
      mul_le_mul_of_nonneg_right hf1 hgap
    _ = area - surface / 2 := one_mul _

/-- Squaring the relative John-axis ratio when normalizing the shape scale. -/
theorem normalizeShape (p a b : ℝ) (hb : 0 < b) (hp : 0 < p) :
    (p * a ^ 2 / b) / (p * b) = (a / b) ^ 2 := by
  field_simp [ne_of_gt hb, ne_of_gt hp]


/-- The scalar inequality used in the cone graph-area estimate. -/
theorem sqrtOneAddBound (x : ℝ) (hx : 0 ≤ x) :
    Real.sqrt (1 + x) - 1 ≤ x / 2 := by
  have hnon : 0 ≤ 1 + x := by linarith
  have hs := Real.sq_sqrt hnon
  have hs0 := Real.sqrt_nonneg (1 + x)
  by_contra! h
  have hpos : 0 < Real.sqrt (1 + x) + (1 + x / 2) := by linarith
  have hmul := mul_pos (show 0 < Real.sqrt (1 + x) - (1 + x / 2) by linarith) hpos
  nlinarith [sq_nonneg x]

end OpaqueSets
