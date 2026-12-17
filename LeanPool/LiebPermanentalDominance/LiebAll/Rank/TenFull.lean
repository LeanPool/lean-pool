/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.CubicVisit

/-! # Full-strip checks at height ten -/
public section
namespace LiebAll.Rank
theorem leaves_9_10 : cubicFull 10 9 560 112 1 = true := by decide +kernel
theorem leaves_9_12 : cubicFull 12 9 4200 600 7 = true := by decide +kernel
theorem leaves_9_14 : cubicFull 14 9 4200 600 7 = true := by decide +kernel
theorem leaves_9_16 : cubicFull 16 9 4200 600 7 = true := by decide +kernel
theorem leaves_9_18 : cubicFull 18 9 4200 600 7 = true := by decide +kernel
end LiebAll.Rank
