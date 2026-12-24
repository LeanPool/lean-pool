/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Orders440

/-! # Checking the width-four cell through order 440 -/

public section

namespace LiebAll.Cycles.Bands

theorem cell440b4_check : cell440b4.check targets440 = true := by
  decide +kernel

end LiebAll.Cycles.Bands
