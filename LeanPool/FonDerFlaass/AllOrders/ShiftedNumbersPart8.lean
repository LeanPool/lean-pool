/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.AllOrders.ShiftedCheck
public import Mathlib.Tactic.IntervalCases

/-! # Kernel evaluation of the two finite ranges -/

@[expose] public section

namespace FonDerFlaassV2.ShiftedFinite

private theorem checked_2_36 : checkR 2 36 = true := by
  -- Kernel reduction checks a closed finite Boolean computation.
  decide +kernel

private theorem checked_2_37 : checkR 2 37 = true := by
  -- Kernel reduction checks a closed finite Boolean computation.
  decide +kernel

private theorem checked_2_38 : checkR 2 38 = true := by
  -- Kernel reduction checks a closed finite Boolean computation.
  decide +kernel

private theorem checked_2_39 : checkR 2 39 = true := by
  -- Kernel reduction checks a closed finite Boolean computation.
  decide +kernel

private theorem checked_2_40 : checkR 2 40 = true := by
  -- Kernel reduction checks a closed finite Boolean computation.
  decide +kernel

theorem checkRange8 (r : ℤ) (hr : 36 ≤ r) (hR : r ≤ 40) :
    checkR 2 r = true := by
  interval_cases r
  · exact checked_2_36
  · exact checked_2_37
  · exact checked_2_38
  · exact checked_2_39
  · exact checked_2_40

end FonDerFlaassV2.ShiftedFinite
