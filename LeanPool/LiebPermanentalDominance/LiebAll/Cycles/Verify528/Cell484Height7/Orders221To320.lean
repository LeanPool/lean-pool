/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Orders528
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Window

/-! # Support check for Cell484Height7 from 221 through 320 -/

public section

namespace LiebAll.Cycles.Bands

theorem cell484b7Through320 :
    cell484b7.window targets528 221 100 = true := by
  decide +kernel

end LiebAll.Cycles.Bands
