/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Int.Init

/-! Uniqueness for the backward difference by induction in both directions. -/

public section

namespace KPZDirectedLandscape.TASEP

/-- Agreement at the anchor propagates left and right when the backward differences agree. -/
theorem anchoredDifference_ext {a : ℤ} {g h : ℤ → ℝ} (hanchor : g a = h a)
    (hdiff : ∀ z, g (z - 1) - g z = h (z - 1) - h z) : g = h := by
  have hoffset (i : ℤ) : g (a + i) = h (a + i) := by
    induction i using Int.induction_on with
    | zero => simpa only [add_zero] using hanchor
    | succ i ih =>
      have hprev : a + ((i : ℤ) + 1) - 1 = a + i := by omega
      have heq := hdiff (a + ((i : ℤ) + 1))
      rw [hprev, ih] at heq
      exact sub_right_inj.mp heq
    | pred i ih =>
      have hprev : a + -(i : ℤ) - 1 = a + (-(i : ℤ) - 1) := by omega
      have heq := hdiff (a + -(i : ℤ))
      rw [hprev, ih] at heq
      exact sub_left_inj.mp heq
  funext z
  have hz : a + (z - a) = z := by omega
  simpa only [hz] using hoffset (z - a)

end KPZDirectedLandscape.TASEP
