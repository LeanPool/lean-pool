/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Orders850
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Window

/-! # Middle windows for order 850 -/

public section

namespace LiebAll.Cycles.Bands

theorem scan850_381 : cell850.window targets850 381 180 = true := by
  decide +kernel

theorem scan850_561 : cell850.window targets850 561 180 = true := by
  decide +kernel

end LiebAll.Cycles.Bands
