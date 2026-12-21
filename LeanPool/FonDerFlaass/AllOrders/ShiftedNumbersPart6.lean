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

private theorem checked_2_23 : checkR 2 23 = true := by
  -- Kernel reduction checks a closed finite Boolean computation.
  decide +kernel

private theorem checked_2_24 : checkR 2 24 = true := by
  -- Kernel reduction checks a closed finite Boolean computation.
  decide +kernel

private theorem checked_2_25 : checkR 2 25 = true := by
  -- Kernel reduction checks a closed finite Boolean computation.
  decide +kernel

private theorem checked_2_26 : checkR 2 26 = true := by
  -- Kernel reduction checks a closed finite Boolean computation.
  decide +kernel

private theorem checked_2_27 : checkR 2 27 = true := by
  -- Kernel reduction checks a closed finite Boolean computation.
  decide +kernel

private theorem checked_2_28 : checkR 2 28 = true := by
  -- Kernel reduction checks a closed finite Boolean computation.
  decide +kernel

private theorem checked_2_29 : checkR 2 29 = true := by
  -- Kernel reduction checks a closed finite Boolean computation.
  decide +kernel

theorem checkRange6 (r : ℤ) (hr : 23 ≤ r) (hR : r ≤ 29) :
    checkR 2 r = true := by
  interval_cases r
  · exact checked_2_23
  · exact checked_2_24
  · exact checked_2_25
  · exact checked_2_26
  · exact checked_2_27
  · exact checked_2_28
  · exact checked_2_29

end FonDerFlaassV2.ShiftedFinite
