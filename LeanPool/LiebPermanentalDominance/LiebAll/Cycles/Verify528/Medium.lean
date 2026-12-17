/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Orders528

/-! # Medium-band check through order 528 -/

public section

namespace LiebAll.Cycles.Bands

theorem check528 : mediumCheck to528 targets528 = true := by decide +kernel

end LiebAll.Cycles.Bands
