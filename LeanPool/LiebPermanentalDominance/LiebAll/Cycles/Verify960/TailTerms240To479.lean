/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Orders960
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.TailSegments

/-! # Tail terms 240 through 479 for order 960 -/

public section

namespace LiebAll.Cycles.Bands

theorem tail960_segment_240 : tailSegment targets960 960 240 120 =
    240 := by
  decide +kernel

theorem tail960_segment_360 : tailSegment targets960 960 360 120 =
    240 := by
  decide +kernel

end LiebAll.Cycles.Bands
