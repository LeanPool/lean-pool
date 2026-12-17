/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Verify960.EarlyWindows.Orders21To65
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Verify960.EarlyWindows.Orders66To110
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Verify960.EarlyWindows.Orders111To155
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Verify960.EarlyWindows.Orders156To200
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Verify960.EarlyWindows.Orders201To245
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Verify960.EarlyWindows.Orders246To290
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Verify960.EarlyWindows.Orders291To335
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Verify960.EarlyWindows.Orders336To380

/-! # Early windows for order 960 -/

public section

namespace LiebAll.Cycles.Bands

theorem scan960_21 : cell960.window targets960 21 180 = true := by
  exact @Cell.window_append cell960 targets960 21 90 90
    (@Cell.window_append cell960 targets960 21 45 45 scan960_21_45 scan960_66_45)
    (@Cell.window_append cell960 targets960 111 45 45 scan960_111_45 scan960_156_45)

theorem scan960_201 : cell960.window targets960 201 180 = true := by
  exact @Cell.window_append cell960 targets960 201 90 90
    (@Cell.window_append cell960 targets960 201 45 45 scan960_201_45 scan960_246_45)
    (@Cell.window_append cell960 targets960 291 45 45 scan960_291_45 scan960_336_45)

end LiebAll.Cycles.Bands
