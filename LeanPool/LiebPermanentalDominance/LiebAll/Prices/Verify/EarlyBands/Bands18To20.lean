/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Prices.Schedule
import Mathlib.Tactic.IntervalCases

/-! # Early width-band coverage for indices 18 through 20 -/

public section

namespace LiebAll.PricesData

private theorem early18 : early regions 18 = true := by decide +kernel
private theorem early19 : early regions 19 = true := by decide +kernel
private theorem early20 : early regions 20 = true := by decide +kernel

theorem early_18_to_20 (r : ℕ) (hr : 18 ≤ r) (hs : r ≤ 20) : early regions r = true := by
  interval_cases r
  · exact early18
  · exact early19
  · exact early20

end LiebAll.PricesData
