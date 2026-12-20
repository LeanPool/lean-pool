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

private theorem checked_2_15 : checkR 2 15 = true := by
  -- Kernel reduction checks a closed finite Boolean computation.
  decide +kernel

private theorem checked_2_16 : checkR 2 16 = true := by
  -- Kernel reduction checks a closed finite Boolean computation.
  decide +kernel

private theorem checked_2_17 : checkR 2 17 = true := by
  -- Kernel reduction checks a closed finite Boolean computation.
  decide +kernel

private theorem checked_2_18 : checkR 2 18 = true := by
  -- Kernel reduction checks a closed finite Boolean computation.
  decide +kernel

private theorem checked_2_19 : checkR 2 19 = true := by
  -- Kernel reduction checks a closed finite Boolean computation.
  decide +kernel

private theorem checked_2_20 : checkR 2 20 = true := by
  -- Kernel reduction checks a closed finite Boolean computation.
  decide +kernel

private theorem checked_2_21 : checkR 2 21 = true := by
  -- Kernel reduction checks a closed finite Boolean computation.
  decide +kernel

private theorem checked_2_22 : checkR 2 22 = true := by
  -- Kernel reduction checks a closed finite Boolean computation.
  decide +kernel

theorem checkRange5 (r : ℤ) (hr : 15 ≤ r) (hR : r ≤ 22) :
    checkR 2 r = true := by
  interval_cases r
  · exact checked_2_15
  · exact checked_2_16
  · exact checked_2_17
  · exact checked_2_18
  · exact checked_2_19
  · exact checked_2_20
  · exact checked_2_21
  · exact checked_2_22

end FonDerFlaassV2.ShiftedFinite
