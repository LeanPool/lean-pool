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

private theorem checked_2_2 : checkR 2 2 = true := by
  -- Kernel reduction checks a closed finite Boolean computation.
  decide +kernel

private theorem checked_2_3 : checkR 2 3 = true := by
  -- Kernel reduction checks a closed finite Boolean computation.
  decide +kernel

private theorem checked_2_4 : checkR 2 4 = true := by
  -- Kernel reduction checks a closed finite Boolean computation.
  decide +kernel

private theorem checked_2_5 : checkR 2 5 = true := by
  -- Kernel reduction checks a closed finite Boolean computation.
  decide +kernel

private theorem checked_2_6 : checkR 2 6 = true := by
  -- Kernel reduction checks a closed finite Boolean computation.
  decide +kernel

private theorem checked_2_7 : checkR 2 7 = true := by
  -- Kernel reduction checks a closed finite Boolean computation.
  decide +kernel

private theorem checked_2_8 : checkR 2 8 = true := by
  -- Kernel reduction checks a closed finite Boolean computation.
  decide +kernel

private theorem checked_2_9 : checkR 2 9 = true := by
  -- Kernel reduction checks a closed finite Boolean computation.
  decide +kernel

private theorem checked_2_10 : checkR 2 10 = true := by
  -- Kernel reduction checks a closed finite Boolean computation.
  decide +kernel

private theorem checked_2_11 : checkR 2 11 = true := by
  -- Kernel reduction checks a closed finite Boolean computation.
  decide +kernel

private theorem checked_2_12 : checkR 2 12 = true := by
  -- Kernel reduction checks a closed finite Boolean computation.
  decide +kernel

private theorem checked_2_13 : checkR 2 13 = true := by
  -- Kernel reduction checks a closed finite Boolean computation.
  decide +kernel

private theorem checked_2_14 : checkR 2 14 = true := by
  -- Kernel reduction checks a closed finite Boolean computation.
  decide +kernel

theorem checkRange4 (r : ℤ) (hr : 2 ≤ r) (hR : r ≤ 14) :
    checkR 2 r = true := by
  interval_cases r
  · exact checked_2_2
  · exact checked_2_3
  · exact checked_2_4
  · exact checked_2_5
  · exact checked_2_6
  · exact checked_2_7
  · exact checked_2_8
  · exact checked_2_9
  · exact checked_2_10
  · exact checked_2_11
  · exact checked_2_12
  · exact checked_2_13
  · exact checked_2_14

end FonDerFlaassV2.ShiftedFinite
