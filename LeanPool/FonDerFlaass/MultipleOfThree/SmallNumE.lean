/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.MultipleOfThree.SmallConvex

/-! # Small Num E -/

@[expose] public section

namespace Fdf

theorem smallNumE (r : ℕ) (hr : 32 ≤ r) (hR : r ≤ 33) :
    smallRFast r = true := by
  interval_cases r <;> decide +kernel

end Fdf
