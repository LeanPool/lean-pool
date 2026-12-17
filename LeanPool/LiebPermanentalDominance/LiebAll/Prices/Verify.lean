/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Prices.Schedule
import Mathlib.Tactic.IntervalCases

/-! # Every violation of a width target lands in a certified region -/

public section
namespace LiebAll.PricesData
set_option Elab.async false

private theorem early11 : early regions 11 = true := by decide +kernel
private theorem early12 : early regions 12 = true := by decide +kernel
private theorem early13 : early regions 13 = true := by decide +kernel
private theorem early14 : early regions 14 = true := by decide +kernel
private theorem early15 : early regions 15 = true := by decide +kernel
private theorem early16 : early regions 16 = true := by decide +kernel
private theorem early17 : early regions 17 = true := by decide +kernel
private theorem early18 : early regions 18 = true := by decide +kernel
private theorem early19 : early regions 19 = true := by decide +kernel
private theorem early20 : early regions 20 = true := by decide +kernel
private theorem early21 : early regions 21 = true := by decide +kernel
private theorem early22 : early regions 22 = true := by decide +kernel
private theorem early23 : early regions 23 = true := by decide +kernel
private theorem early24 : early regions 24 = true := by decide +kernel
private theorem early25 : early regions 25 = true := by decide +kernel
private theorem early26 : early regions 26 = true := by decide +kernel
private theorem early27 : early regions 27 = true := by decide +kernel
private theorem early28 : early regions 28 = true := by decide +kernel
private theorem early29 : early regions 29 = true := by decide +kernel

theorem early_all (r : ℕ) (hr : 11 ≤ r) (hs : r ≤ 29) : early regions r = true := by
  interval_cases r
  · exact early11
  · exact early12
  · exact early13
  · exact early14
  · exact early15
  · exact early16
  · exact early17
  · exact early18
  · exact early19
  · exact early20
  · exact early21
  · exact early22
  · exact early23
  · exact early24
  · exact early25
  · exact early26
  · exact early27
  · exact early28
  · exact early29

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

theorem late_all (r : ℕ) (hr : 11 ≤ r) (hs : r ≤ 78) : late regions r = true := by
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
