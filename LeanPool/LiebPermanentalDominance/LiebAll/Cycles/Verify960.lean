/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Verify960.EarlyWindows
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Verify960.Front
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Verify960.LateWindows
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Verify960.Medium
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Verify960.MiddleWindows

/-! # Verification for the order band ending at 960 -/

public section

namespace LiebAll.Cycles.Bands

theorem cell960_check : cell960.check targets960 = true := by
  apply Cell.check_of_covers (by decide +kernel) (by decide +kernel)
  intro l hlo hhi
  change l ≤ 960 at hhi
  by_cases h21 : l < 201
  · exact Cell.window_sound scan960_21 (by omega) (by omega)
  by_cases h201 : l < 381
  · exact Cell.window_sound scan960_201 (by omega) (by omega)
  by_cases h381 : l < 561
  · exact Cell.window_sound scan960_381 (by omega) (by omega)
  by_cases h561 : l < 741
  · exact Cell.window_sound scan960_561 (by omega) (by omega)
  by_cases h741 : l < 921
  · exact Cell.window_sound scan960_741 (by omega) (by omega)
  exact Cell.window_sound scan960_921 (by omega) (by omega)

end LiebAll.Cycles.Bands
