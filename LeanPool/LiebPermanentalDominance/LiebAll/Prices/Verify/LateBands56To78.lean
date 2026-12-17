/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Prices.Schedule
import Mathlib.Tactic.IntervalCases

/-! # Late width-band coverage for indices 56 through 78 -/

public section

namespace LiebAll.PricesData

private theorem late56 : late regions 56 = true := by decide +kernel
private theorem late57 : late regions 57 = true := by decide +kernel
private theorem late58 : late regions 58 = true := by decide +kernel
private theorem late59 : late regions 59 = true := by decide +kernel
private theorem late60 : late regions 60 = true := by decide +kernel
private theorem late61 : late regions 61 = true := by decide +kernel
private theorem late62 : late regions 62 = true := by decide +kernel
private theorem late63 : late regions 63 = true := by decide +kernel
private theorem late64 : late regions 64 = true := by decide +kernel
private theorem late65 : late regions 65 = true := by decide +kernel
private theorem late66 : late regions 66 = true := by decide +kernel
private theorem late67 : late regions 67 = true := by decide +kernel
private theorem late68 : late regions 68 = true := by decide +kernel
private theorem late69 : late regions 69 = true := by decide +kernel
private theorem late70 : late regions 70 = true := by decide +kernel
private theorem late71 : late regions 71 = true := by decide +kernel
private theorem late72 : late regions 72 = true := by decide +kernel
private theorem late73 : late regions 73 = true := by decide +kernel
private theorem late74 : late regions 74 = true := by decide +kernel
private theorem late75 : late regions 75 = true := by decide +kernel
private theorem late76 : late regions 76 = true := by decide +kernel
private theorem late77 : late regions 77 = true := by decide +kernel
private theorem late78 : late regions 78 = true := by decide +kernel

theorem late_56_to_78 (r : ℕ) (hr : 56 ≤ r) (hs : r ≤ 78) : late regions r = true := by
  interval_cases r
  · exact late56
  · exact late57
  · exact late58
  · exact late59
  · exact late60
  · exact late61
  · exact late62
  · exact late63
  · exact late64
  · exact late65
  · exact late66
  · exact late67
  · exact late68
  · exact late69
  · exact late70
  · exact late71
  · exact late72
  · exact late73
  · exact late74
  · exact late75
  · exact late76
  · exact late77
  · exact late78

end LiebAll.PricesData
