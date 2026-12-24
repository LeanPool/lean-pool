/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.LargeTests

/-! # Checking relaxed hook estimates from order 637 to 744 -/

public section

namespace LiebAll.Cycles.Shape

theorem checked637 : largeChunk 637 18 = true := by decide +kernel

theorem checked655 : largeChunk 655 18 = true := by decide +kernel

theorem checked673 : largeChunk 673 18 = true := by decide +kernel

theorem checked691 : largeChunk 691 18 = true := by decide +kernel

theorem checked709 : largeChunk 709 18 = true := by decide +kernel

theorem checked727 : largeChunk 727 18 = true := by decide +kernel

end LiebAll.Cycles.Shape
