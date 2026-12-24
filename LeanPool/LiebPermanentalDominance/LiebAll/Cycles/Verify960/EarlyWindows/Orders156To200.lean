/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Orders960
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Window

/-! # Order-960 support check for 156 through 200 -/

public section

namespace LiebAll.Cycles.Bands

theorem scan960_156_45 : cell960.window targets960 156 45 = true := by
  decide +kernel

end LiebAll.Cycles.Bands
