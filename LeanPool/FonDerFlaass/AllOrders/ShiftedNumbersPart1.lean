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

private theorem checked_1_2 : checkR 1 2 = true := by
  -- Kernel reduction checks a closed finite Boolean computation.
  decide +kernel

private theorem checked_1_3 : checkR 1 3 = true := by
  -- Kernel reduction checks a closed finite Boolean computation.
  decide +kernel

private theorem checked_1_4 : checkR 1 4 = true := by
  -- Kernel reduction checks a closed finite Boolean computation.
  decide +kernel

private theorem checked_1_5 : checkR 1 5 = true := by
  -- Kernel reduction checks a closed finite Boolean computation.
  decide +kernel

private theorem checked_1_6 : checkR 1 6 = true := by
  -- Kernel reduction checks a closed finite Boolean computation.
  decide +kernel

private theorem checked_1_7 : checkR 1 7 = true := by
  -- Kernel reduction checks a closed finite Boolean computation.
  decide +kernel

private theorem checked_1_8 : checkR 1 8 = true := by
  -- Kernel reduction checks a closed finite Boolean computation.
  decide +kernel

private theorem checked_1_9 : checkR 1 9 = true := by
  -- Kernel reduction checks a closed finite Boolean computation.
  decide +kernel

private theorem checked_1_10 : checkR 1 10 = true := by
  -- Kernel reduction checks a closed finite Boolean computation.
  decide +kernel

private theorem checked_1_11 : checkR 1 11 = true := by
  -- Kernel reduction checks a closed finite Boolean computation.
  decide +kernel

private theorem checked_1_12 : checkR 1 12 = true := by
  -- Kernel reduction checks a closed finite Boolean computation.
  decide +kernel

private theorem checked_1_13 : checkR 1 13 = true := by
  -- Kernel reduction checks a closed finite Boolean computation.
  decide +kernel

private theorem checked_1_14 : checkR 1 14 = true := by
  -- Kernel reduction checks a closed finite Boolean computation.
  decide +kernel

private theorem checked_1_15 : checkR 1 15 = true := by
  -- Kernel reduction checks a closed finite Boolean computation.
  decide +kernel

private theorem checked_1_16 : checkR 1 16 = true := by
  -- Kernel reduction checks a closed finite Boolean computation.
  decide +kernel

private theorem checked_1_17 : checkR 1 17 = true := by
  -- Kernel reduction checks a closed finite Boolean computation.
  decide +kernel

private theorem checked_1_18 : checkR 1 18 = true := by
  -- Kernel reduction checks a closed finite Boolean computation.
  decide +kernel

private theorem checked_1_19 : checkR 1 19 = true := by
  -- Kernel reduction checks a closed finite Boolean computation.
  decide +kernel

private theorem checked_1_20 : checkR 1 20 = true := by
  -- Kernel reduction checks a closed finite Boolean computation.
  decide +kernel

private theorem checked_1_21 : checkR 1 21 = true := by
  -- Kernel reduction checks a closed finite Boolean computation.
  decide +kernel

private theorem checked_1_22 : checkR 1 22 = true := by
  -- Kernel reduction checks a closed finite Boolean computation.
  decide +kernel

private theorem checked_1_23 : checkR 1 23 = true := by
  -- Kernel reduction checks a closed finite Boolean computation.
  decide +kernel

private theorem checked_1_24 : checkR 1 24 = true := by
  -- Kernel reduction checks a closed finite Boolean computation.
  decide +kernel

theorem checkRange1 (r : ℤ) (hr : 2 ≤ r) (hR : r ≤ 24) :
    checkR 1 r = true := by
  interval_cases r
  · exact checked_1_2
  · exact checked_1_3
  · exact checked_1_4
  · exact checked_1_5
  · exact checked_1_6
  · exact checked_1_7
  · exact checked_1_8
  · exact checked_1_9
  · exact checked_1_10
  · exact checked_1_11
  · exact checked_1_12
  · exact checked_1_13
  · exact checked_1_14
  · exact checked_1_15
  · exact checked_1_16
  · exact checked_1_17
  · exact checked_1_18
  · exact checked_1_19
  · exact checked_1_20
  · exact checked_1_21
  · exact checked_1_22
  · exact checked_1_23
  · exact checked_1_24

end FonDerFlaassV2.ShiftedFinite
