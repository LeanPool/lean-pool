/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.LargeTests

/-! # Checking relaxed hook estimates from order 529 to 636 -/

public section

namespace LiebAll.Cycles.Shape

theorem checked529 : largeChunk 529 18 = true := by decide +kernel

theorem checked547 : largeChunk 547 18 = true := by decide +kernel

theorem checked565 : largeChunk 565 18 = true := by decide +kernel

theorem checked583 : largeChunk 583 18 = true := by decide +kernel

theorem checked601 : largeChunk 601 18 = true := by decide +kernel

theorem checked619 : largeChunk 619 18 = true := by decide +kernel

end LiebAll.Cycles.Shape
