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

private theorem checked_2_30 : checkR 2 30 = true := by
  -- Kernel reduction checks a closed finite Boolean computation.
  decide +kernel

private theorem checked_2_31 : checkR 2 31 = true := by
  -- Kernel reduction checks a closed finite Boolean computation.
  decide +kernel

private theorem checked_2_32 : checkR 2 32 = true := by
  -- Kernel reduction checks a closed finite Boolean computation.
  decide +kernel

private theorem checked_2_33 : checkR 2 33 = true := by
  -- Kernel reduction checks a closed finite Boolean computation.
  decide +kernel

private theorem checked_2_34 : checkR 2 34 = true := by
  -- Kernel reduction checks a closed finite Boolean computation.
  decide +kernel

private theorem checked_2_35 : checkR 2 35 = true := by
  -- Kernel reduction checks a closed finite Boolean computation.
  decide +kernel

theorem checkRange7 (r : ℤ) (hr : 30 ≤ r) (hR : r ≤ 35) :
    checkR 2 r = true := by
  interval_cases r
  · exact checked_2_30
  · exact checked_2_31
  · exact checked_2_32
  · exact checked_2_33
  · exact checked_2_34
  · exact checked_2_35

end FonDerFlaassV2.ShiftedFinite
