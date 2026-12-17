/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Orders960
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.TailSegments

/-! # Tail terms 720 through 819 for order 960 -/

public section

namespace LiebAll.Cycles.Bands

theorem tail960_segment_720 : tailSegment targets960 960 720 100 =
    200 := by
  decide +kernel

end LiebAll.Cycles.Bands
