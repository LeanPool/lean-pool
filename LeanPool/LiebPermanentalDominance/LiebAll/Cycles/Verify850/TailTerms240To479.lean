/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Orders850
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.TailSegments

/-! # Tail terms 240 through 479 for order 850 -/

public section

namespace LiebAll.Cycles.Bands

theorem tail850_segment_240 : tailSegment targets850 850 240 120 =
    240 := by
  decide +kernel

theorem tail850_segment_360 : tailSegment targets850 850 360 120 =
    240 := by
  decide +kernel

end LiebAll.Cycles.Bands
