/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Prices.Schedule
import Mathlib.Tactic.IntervalCases

/-! # Early width-band coverage for indices 26 through 29 -/

public section

namespace LiebAll.PricesData

private theorem early26 : early regions 26 = true := by decide +kernel
private theorem early27 : early regions 27 = true := by decide +kernel
private theorem early28 : early regions 28 = true := by decide +kernel
private theorem early29 : early regions 29 = true := by decide +kernel

theorem early_26_to_29 (r : ℕ) (hr : 26 ≤ r) (hs : r ≤ 29) : early regions r = true := by
  interval_cases r
  · exact early26
  · exact early27
  · exact early28
  · exact early29

end LiebAll.PricesData
