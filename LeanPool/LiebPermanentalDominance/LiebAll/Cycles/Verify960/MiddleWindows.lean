/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Orders960
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Window

/-! # Middle windows for order 960 -/

public section

namespace LiebAll.Cycles.Bands

theorem scan960_381 : cell960.window targets960 381 180 = true := by
  decide +kernel

theorem scan960_561 : cell960.window targets960 561 180 = true := by
  decide +kernel

end LiebAll.Cycles.Bands
