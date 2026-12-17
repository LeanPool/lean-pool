/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Orders528

/-! # Support check at order 484 and height 5 -/

public section

namespace LiebAll.Cycles.Bands

theorem cell484b5_check : cell484b5.check targets528 = true := by
  decide +kernel

end LiebAll.Cycles.Bands
