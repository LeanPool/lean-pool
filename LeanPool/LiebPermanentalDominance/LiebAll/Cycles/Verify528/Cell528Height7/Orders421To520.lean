/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Orders528
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Window

/-! # Support check for Cell528Height7 from 421 through 520 -/

public section

namespace LiebAll.Cycles.Bands

theorem cell528b7Through520 :
    cell528b7.window targets528 421 100 = true := by
  decide +kernel

end LiebAll.Cycles.Bands
