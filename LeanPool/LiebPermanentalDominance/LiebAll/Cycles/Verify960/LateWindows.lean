/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Orders960
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Window

/-! # Late windows for order 960 -/

public section

namespace LiebAll.Cycles.Bands

theorem scan960_741 : cell960.window targets960 741 180 = true := by
  decide +kernel

theorem scan960_921 : cell960.window targets960 921 40 = true := by
  decide +kernel

end LiebAll.Cycles.Bands
