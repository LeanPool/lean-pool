/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Orders850
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.TailSegments

/-! # Tail terms 480 through 709 for order 850 -/

public section

namespace LiebAll.Cycles.Bands

theorem tail850_segment_480 : tailSegment targets850 850 480 120 =
    240 := by
  decide +kernel

theorem tail850_segment_600 : tailSegment targets850 850 600 110 =
    220 := by
  decide +kernel

end LiebAll.Cycles.Bands
