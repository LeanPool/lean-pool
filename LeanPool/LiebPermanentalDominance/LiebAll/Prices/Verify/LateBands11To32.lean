/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Prices.Schedule
import Mathlib.Tactic.IntervalCases

/-! # Late width-band coverage for indices 11 through 32 -/

public section

namespace LiebAll.PricesData

private theorem late11 : late regions 11 = true := by decide +kernel
private theorem late12 : late regions 12 = true := by decide +kernel
private theorem late13 : late regions 13 = true := by decide +kernel
private theorem late14 : late regions 14 = true := by decide +kernel
private theorem late15 : late regions 15 = true := by decide +kernel
private theorem late16 : late regions 16 = true := by decide +kernel
private theorem late17 : late regions 17 = true := by decide +kernel
private theorem late18 : late regions 18 = true := by decide +kernel
private theorem late19 : late regions 19 = true := by decide +kernel
private theorem late20 : late regions 20 = true := by decide +kernel
private theorem late21 : late regions 21 = true := by decide +kernel
private theorem late22 : late regions 22 = true := by decide +kernel
private theorem late23 : late regions 23 = true := by decide +kernel
private theorem late24 : late regions 24 = true := by decide +kernel
private theorem late25 : late regions 25 = true := by decide +kernel
private theorem late26 : late regions 26 = true := by decide +kernel
private theorem late27 : late regions 27 = true := by decide +kernel
private theorem late28 : late regions 28 = true := by decide +kernel
private theorem late29 : late regions 29 = true := by decide +kernel
private theorem late30 : late regions 30 = true := by decide +kernel
private theorem late31 : late regions 31 = true := by decide +kernel
private theorem late32 : late regions 32 = true := by decide +kernel

theorem late_11_to_32 (r : ℕ) (hr : 11 ≤ r) (hs : r ≤ 32) : late regions r = true := by
  interval_cases r
  · exact late11
  · exact late12
  · exact late13
  · exact late14
  · exact late15
  · exact late16
  · exact late17
  · exact late18
  · exact late19
  · exact late20
  · exact late21
  · exact late22
  · exact late23
  · exact late24
  · exact late25
  · exact late26
  · exact late27
  · exact late28
  · exact late29
  · exact late30
  · exact late31
  · exact late32

end LiebAll.PricesData
