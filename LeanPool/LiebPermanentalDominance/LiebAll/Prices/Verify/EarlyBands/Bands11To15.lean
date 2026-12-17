/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Prices.Schedule
import Mathlib.Tactic.IntervalCases

/-! # Early width-band coverage for indices 11 through 15 -/

public section

namespace LiebAll.PricesData

private theorem early11 : early regions 11 = true := by decide +kernel
private theorem early12 : early regions 12 = true := by decide +kernel
private theorem early13 : early regions 13 = true := by decide +kernel
private theorem early14 : early regions 14 = true := by decide +kernel
private theorem early15 : early regions 15 = true := by decide +kernel

theorem early_11_to_15 (r : ℕ) (hr : 11 ≤ r) (hs : r ≤ 15) : early regions r = true := by
  interval_cases r
  · exact early11
  · exact early12
  · exact early13
  · exact early14
  · exact early15

end LiebAll.PricesData
