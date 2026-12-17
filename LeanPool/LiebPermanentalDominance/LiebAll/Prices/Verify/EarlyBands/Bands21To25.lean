/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Prices.Schedule
import Mathlib.Tactic.IntervalCases

/-! # Early width-band coverage for indices 21 through 25 -/

public section

namespace LiebAll.PricesData

private theorem early21 : early regions 21 = true := by decide +kernel
private theorem early22 : early regions 22 = true := by decide +kernel
private theorem early23 : early regions 23 = true := by decide +kernel
private theorem early24 : early regions 24 = true := by decide +kernel
private theorem early25 : early regions 25 = true := by decide +kernel

theorem early_21_to_25 (r : ℕ) (hr : 21 ≤ r) (hs : r ≤ 25) : early regions r = true := by
  interval_cases r
  · exact early21
  · exact early22
  · exact early23
  · exact early24
  · exact early25

end LiebAll.PricesData
