/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Orders528
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Window

/-! # Support check for Cell528Height5 from 321 through 420 -/

public section

namespace LiebAll.Cycles.Bands

theorem cell528b5Through420 :
    cell528b5.window targets528 321 100 = true := by
  decide +kernel

end LiebAll.Cycles.Bands
