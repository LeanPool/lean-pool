/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.CubicCorners

/-! # Numerical endpoint checks for height ten -/

public section
namespace LiebAll.Rank

theorem proper_9_10 : properCheck 10 9 10 = true := by decide +kernel
theorem cubic_9_10 : cubicCheck 10 9 560 112 1 = true := by decide +kernel
theorem proper_9_12 : properCheck 12 9 10 = true := by decide +kernel
theorem cubic_9_12 : cubicCheck 12 9 4200 600 7 = true := by decide +kernel
theorem proper_9_14 : properCheck 14 9 10 = true := by decide +kernel
theorem cubic_9_14 : cubicCheck 14 9 4200 600 7 = true := by decide +kernel
theorem proper_9_16 : properCheck 16 9 10 = true := by decide +kernel
theorem cubic_9_16 : cubicCheck 16 9 4200 600 7 = true := by decide +kernel
theorem proper_9_18 : properCheck 18 9 10 = true := by decide +kernel
theorem cubic_9_18 : cubicCheck 18 9 4200 600 7 = true := by decide +kernel
theorem proper_9_20 : properCheck 20 9 10 = true := by decide +kernel
theorem full_9_20 : fullCheck 20 9 10 = true := by decide +kernel
theorem proper_9_22 : properCheck 22 9 10 = true := by decide +kernel
theorem full_9_22 : fullCheck 22 9 10 = true := by decide +kernel
end LiebAll.Rank
