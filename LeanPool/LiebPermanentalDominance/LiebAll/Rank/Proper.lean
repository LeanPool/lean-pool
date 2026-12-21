/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.Corners

/-! # Proper-strip arithmetic for heights eight and nine -/
public section
namespace LiebAll.Rank

theorem proper_7_8 : properCheck 8 7 6 = true := by decide +kernel
theorem proper_7_10 : properCheck 10 7 6 = true := by decide +kernel
theorem proper_7_12 : properCheck 12 7 6 = true := by decide +kernel
theorem proper_7_14 : properCheck 14 7 6 = true := by decide +kernel
theorem proper_8_10 : properCheck 10 8 5 = true := by decide +kernel
theorem proper_8_12 : properCheck 12 8 5 = true := by decide +kernel
theorem proper_8_14 : properCheck 14 8 6 = true := by decide +kernel
theorem proper_8_16 : properCheck 16 8 6 = true := by decide +kernel
theorem proper_8_18 : properCheck 18 8 6 = true := by decide +kernel
end LiebAll.Rank
