/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.MultipleOfThree.SmallConvex

/-! # Small Num C -/

@[expose] public section

namespace Fdf

theorem smallNumC (r : ℕ) (hr : 27 ≤ r) (hR : r ≤ 29) :
    smallRFast r = true := by
  interval_cases r <;> decide +kernel

end Fdf
