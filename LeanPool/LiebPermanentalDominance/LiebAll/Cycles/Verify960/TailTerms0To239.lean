/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Orders960
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.TailSegments

/-! # Tail terms 0 through 239 for order 960 -/

public section

namespace LiebAll.Cycles.Bands

theorem tail960_segment_0 : tailSegment targets960 960 0 120 =
    3109765205786243 := by
  decide +kernel

theorem tail960_segment_120 : tailSegment targets960 960 120 120 =
    240 := by
  decide +kernel

end LiebAll.Cycles.Bands
