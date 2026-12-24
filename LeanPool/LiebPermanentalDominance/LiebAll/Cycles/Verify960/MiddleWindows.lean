/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Verify960.MiddleWindows.Orders381To425
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Verify960.MiddleWindows.Orders426To470
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Verify960.MiddleWindows.Orders471To515
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Verify960.MiddleWindows.Orders516To560
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Verify960.MiddleWindows.Orders561To605
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Verify960.MiddleWindows.Orders606To650
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Verify960.MiddleWindows.Orders651To695
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Verify960.MiddleWindows.Orders696To740

/-! # Middle windows for order 960 -/

public section

namespace LiebAll.Cycles.Bands

theorem scan960_381 : cell960.window targets960 381 180 = true := by
  exact @Cell.window_append cell960 targets960 381 90 90
    (@Cell.window_append cell960 targets960 381 45 45 scan960_381_45 scan960_426_45)
    (@Cell.window_append cell960 targets960 471 45 45 scan960_471_45 scan960_516_45)

theorem scan960_561 : cell960.window targets960 561 180 = true := by
  exact @Cell.window_append cell960 targets960 561 90 90
    (@Cell.window_append cell960 targets960 561 45 45 scan960_561_45 scan960_606_45)
    (@Cell.window_append cell960 targets960 651 45 45 scan960_651_45 scan960_696_45)

end LiebAll.Cycles.Bands
