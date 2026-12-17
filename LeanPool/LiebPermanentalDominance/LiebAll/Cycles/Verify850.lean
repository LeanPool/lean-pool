/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Verify850.EarlyWindows
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Verify850.Front
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Verify850.LateWindows
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Verify850.Medium
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Verify850.MiddleWindows

/-! # Verification for the order band ending at 850 -/

public section

namespace LiebAll.Cycles.Bands

theorem cell850_check : cell850.check targets850 = true := by
  apply Cell.check_of_covers (by decide +kernel) (by decide +kernel)
  intro l hlo hhi
  change l ≤ 850 at hhi
  by_cases h21 : l < 201
  · exact Cell.window_sound scan850_21 (by omega) (by omega)
  by_cases h201 : l < 381
  · exact Cell.window_sound scan850_201 (by omega) (by omega)
  by_cases h381 : l < 561
  · exact Cell.window_sound scan850_381 (by omega) (by omega)
  by_cases h561 : l < 741
  · exact Cell.window_sound scan850_561 (by omega) (by omega)
  exact Cell.window_sound scan850_741 (by omega) (by omega)

end LiebAll.Cycles.Bands
