/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.LargeTests

/-! # Checking relaxed hook estimates from order 853 to 960 -/

public section

namespace LiebAll.Cycles.Shape

theorem checked853 : largeChunk 853 18 = true := by decide +kernel

theorem checked871 : largeChunk 871 18 = true := by decide +kernel

theorem checked889 : largeChunk 889 18 = true := by decide +kernel

theorem checked907 : largeChunk 907 18 = true := by decide +kernel

theorem checked925 : largeChunk 925 18 = true := by decide +kernel

theorem checked943 : largeChunk 943 18 = true := by decide +kernel

end LiebAll.Cycles.Shape
