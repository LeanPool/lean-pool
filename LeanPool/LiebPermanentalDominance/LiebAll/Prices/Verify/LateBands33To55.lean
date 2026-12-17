/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Prices.Schedule
import Mathlib.Tactic.IntervalCases

/-! # Late width-band coverage for indices 33 through 55 -/

public section

namespace LiebAll.PricesData

private theorem late33 : late regions 33 = true := by decide +kernel
private theorem late34 : late regions 34 = true := by decide +kernel
private theorem late35 : late regions 35 = true := by decide +kernel
private theorem late36 : late regions 36 = true := by decide +kernel
private theorem late37 : late regions 37 = true := by decide +kernel
private theorem late38 : late regions 38 = true := by decide +kernel
private theorem late39 : late regions 39 = true := by decide +kernel
private theorem late40 : late regions 40 = true := by decide +kernel
private theorem late41 : late regions 41 = true := by decide +kernel
private theorem late42 : late regions 42 = true := by decide +kernel
private theorem late43 : late regions 43 = true := by decide +kernel
private theorem late44 : late regions 44 = true := by decide +kernel
private theorem late45 : late regions 45 = true := by decide +kernel
private theorem late46 : late regions 46 = true := by decide +kernel
private theorem late47 : late regions 47 = true := by decide +kernel
private theorem late48 : late regions 48 = true := by decide +kernel
private theorem late49 : late regions 49 = true := by decide +kernel
private theorem late50 : late regions 50 = true := by decide +kernel
private theorem late51 : late regions 51 = true := by decide +kernel
private theorem late52 : late regions 52 = true := by decide +kernel
private theorem late53 : late regions 53 = true := by decide +kernel
private theorem late54 : late regions 54 = true := by decide +kernel
private theorem late55 : late regions 55 = true := by decide +kernel

theorem late_33_to_55 (r : ℕ) (hr : 33 ≤ r) (hs : r ≤ 55) : late regions r = true := by
  interval_cases r
  · exact late33
  · exact late34
  · exact late35
  · exact late36
  · exact late37
  · exact late38
  · exact late39
  · exact late40
  · exact late41
  · exact late42
  · exact late43
  · exact late44
  · exact late45
  · exact late46
  · exact late47
  · exact late48
  · exact late49
  · exact late50
  · exact late51
  · exact late52
  · exact late53
  · exact late54
  · exact late55

end LiebAll.PricesData
