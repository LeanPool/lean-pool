/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Orders850

/-! # Envelope check through order 850 -/

public section

namespace LiebAll.Cycles.Bands

theorem check850Envelope :
    verify units to850.coeffs to850.top to850.start to850.blocks = true := by
  decide +kernel

end LiebAll.Cycles.Bands
