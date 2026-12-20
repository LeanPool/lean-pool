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

private theorem checked_1_35 : checkR 1 35 = true := by
  -- Kernel reduction checks a closed finite Boolean computation.
  decide +kernel

private theorem checked_1_36 : checkR 1 36 = true := by
  -- Kernel reduction checks a closed finite Boolean computation.
  decide +kernel

private theorem checked_1_37 : checkR 1 37 = true := by
  -- Kernel reduction checks a closed finite Boolean computation.
  decide +kernel

private theorem checked_1_38 : checkR 1 38 = true := by
  -- Kernel reduction checks a closed finite Boolean computation.
  decide +kernel

private theorem checked_1_39 : checkR 1 39 = true := by
  -- Kernel reduction checks a closed finite Boolean computation.
  decide +kernel

private theorem checked_1_40 : checkR 1 40 = true := by
  -- Kernel reduction checks a closed finite Boolean computation.
  decide +kernel

theorem checkRange3 (r : ℤ) (hr : 35 ≤ r) (hR : r ≤ 40) :
    checkR 1 r = true := by
  interval_cases r
  · exact checked_1_35
  · exact checked_1_36
  · exact checked_1_37
  · exact checked_1_38
  · exact checked_1_39
  · exact checked_1_40

end FonDerFlaassV2.ShiftedFinite
