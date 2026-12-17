/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.LargeTests

/-! # Checking relaxed hook estimates from order 745 to 852 -/

public section

namespace LiebAll.Cycles.Shape

theorem checked745 : largeChunk 745 18 = true := by decide +kernel

theorem checked763 : largeChunk 763 18 = true := by decide +kernel

theorem checked781 : largeChunk 781 18 = true := by decide +kernel

theorem checked799 : largeChunk 799 18 = true := by decide +kernel

theorem checked817 : largeChunk 817 18 = true := by decide +kernel

theorem checked835 : largeChunk 835 18 = true := by decide +kernel

end LiebAll.Cycles.Shape
