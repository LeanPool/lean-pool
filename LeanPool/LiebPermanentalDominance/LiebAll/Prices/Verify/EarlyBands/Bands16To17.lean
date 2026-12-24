/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Prices.Schedule
import Mathlib.Tactic.IntervalCases

/-! # Early width-band coverage for indices 16 through 17 -/

public section

namespace LiebAll.PricesData

private theorem early16 : early regions 16 = true := by decide +kernel
private theorem early17 : early regions 17 = true := by decide +kernel

theorem early_16_to_17 (r : ℕ) (hr : 16 ≤ r) (hs : r ≤ 17) : early regions r = true := by
  interval_cases r
  · exact early16
  · exact early17

end LiebAll.PricesData
