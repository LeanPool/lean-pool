/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Orders960

/-! # Envelope check through order 960 -/

public section

namespace LiebAll.Cycles.Bands

theorem check960Envelope :
    verify units to960.coeffs to960.top to960.start to960.blocks = true := by
  decide +kernel

end LiebAll.Cycles.Bands
