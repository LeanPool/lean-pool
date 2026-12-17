/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Verify960.LateWindows.Orders741To785
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Verify960.LateWindows.Orders786To830
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Verify960.LateWindows.Orders831To875
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Verify960.LateWindows.Orders876To920

/-! # Late windows for order 960 -/

public section

namespace LiebAll.Cycles.Bands

theorem scan960_741 : cell960.window targets960 741 180 = true := by
  exact @Cell.window_append cell960 targets960 741 90 90
    (@Cell.window_append cell960 targets960 741 45 45 scan960_741_45 scan960_786_45)
    (@Cell.window_append cell960 targets960 831 45 45 scan960_831_45 scan960_876_45)

theorem scan960_921 : cell960.window targets960 921 40 = true := by
  decide +kernel

end LiebAll.Cycles.Bands
