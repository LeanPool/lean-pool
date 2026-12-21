/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Orders850
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Window

/-! # Late windows for order 850 -/

public section

namespace LiebAll.Cycles.Bands

theorem scan850_741 : cell850.window targets850 741 110 = true := by
  decide +kernel

end LiebAll.Cycles.Bands
