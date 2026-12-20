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

private theorem checked_1_25 : checkR 1 25 = true := by
  -- Kernel reduction checks a closed finite Boolean computation.
  decide +kernel

private theorem checked_1_26 : checkR 1 26 = true := by
  -- Kernel reduction checks a closed finite Boolean computation.
  decide +kernel

private theorem checked_1_27 : checkR 1 27 = true := by
  -- Kernel reduction checks a closed finite Boolean computation.
  decide +kernel

private theorem checked_1_28 : checkR 1 28 = true := by
  -- Kernel reduction checks a closed finite Boolean computation.
  decide +kernel

private theorem checked_1_29 : checkR 1 29 = true := by
  -- Kernel reduction checks a closed finite Boolean computation.
  decide +kernel

private theorem checked_1_30 : checkR 1 30 = true := by
  -- Kernel reduction checks a closed finite Boolean computation.
  decide +kernel

private theorem checked_1_31 : checkR 1 31 = true := by
  -- Kernel reduction checks a closed finite Boolean computation.
  decide +kernel

private theorem checked_1_32 : checkR 1 32 = true := by
  -- Kernel reduction checks a closed finite Boolean computation.
  decide +kernel

private theorem checked_1_33 : checkR 1 33 = true := by
  -- Kernel reduction checks a closed finite Boolean computation.
  decide +kernel

private theorem checked_1_34 : checkR 1 34 = true := by
  -- Kernel reduction checks a closed finite Boolean computation.
  decide +kernel

theorem checkRange2 (r : ℤ) (hr : 25 ≤ r) (hR : r ≤ 34) :
    checkR 1 r = true := by
  interval_cases r
  · exact checked_1_25
  · exact checked_1_26
  · exact checked_1_27
  · exact checked_1_28
  · exact checked_1_29
  · exact checked_1_30
  · exact checked_1_31
  · exact checked_1_32
  · exact checked_1_33
  · exact checked_1_34

end FonDerFlaassV2.ShiftedFinite
