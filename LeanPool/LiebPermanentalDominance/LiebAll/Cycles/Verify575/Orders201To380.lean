/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Orders575
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Window

/-! # Checking the cell window from order 201 to 380 -/

public section

namespace LiebAll.Cycles.Bands

theorem scan575_201 : cell575.window targets575 201 180 = true := by
  decide +kernel

end LiebAll.Cycles.Bands
