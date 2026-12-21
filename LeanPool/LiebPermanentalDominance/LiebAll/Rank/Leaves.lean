/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.Full

/-! # Full-strip arithmetic for heights eight and nine -/
public section
namespace LiebAll.Rank

theorem full_7_8 : fullCheck 8 7 6 = true := by decide +kernel
theorem full_7_10 : fullCheck 10 7 6 = true := by decide +kernel
theorem full_7_12 : fullCheck 12 7 6 = true := by decide +kernel
theorem full_7_14 : fullCheck 14 7 6 = true := by decide +kernel
theorem full_8_10 : fullCheck 10 8 5 = true := by decide +kernel
theorem full_8_12 : fullCheck 12 8 5 = true := by decide +kernel
theorem full_8_14 : fullCheck 14 8 6 = true := by decide +kernel
theorem full_8_16 : fullCheck 16 8 6 = true := by decide +kernel
theorem full_8_18 : fullCheck 18 8 6 = true := by decide +kernel
end LiebAll.Rank
