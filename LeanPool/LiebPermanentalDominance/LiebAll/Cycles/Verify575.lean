/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Orders575
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Window

/-! # Verification for the order band ending at 575 -/

public section

namespace LiebAll.Cycles.Bands

theorem check575 : mediumCheck to575 targets575 = true := by decide +kernel

private theorem front575_first :
    (List.range 35).all (frontCheck to575 targets575) = true := by
  decide +kernel

private theorem front575_last :
    (List.range 35).all (fun j => frontCheck to575 targets575 (j+35)) = true := by
  decide +kernel

theorem front575 (j : ℕ) (hj : j < 70) : frontCheck to575 targets575 j = true := by
  by_cases h : j < 35
  · exact List.all_eq_true.mp front575_first j (List.mem_range.mpr h)
  have h' := List.all_eq_true.mp front575_last (j-35) (List.mem_range.mpr (by omega))
  simpa only [Nat.sub_add_cancel (by omega : 35 ≤ j)] using h'

private theorem scan575_21 : cell575.window targets575 21 180 = true := by
  decide +kernel

private theorem scan575_201 : cell575.window targets575 201 180 = true := by
  decide +kernel

private theorem scan575_381 : cell575.window targets575 381 180 = true := by
  decide +kernel

private theorem scan575_561 : cell575.window targets575 561 15 = true := by
  decide +kernel

theorem cell575_check : cell575.check targets575 = true := by
  apply Cell.check_of_covers (by decide +kernel) (by decide +kernel)
  intro l hlo hhi
  change l ≤ 575 at hhi
  by_cases h21 : l < 201
  · exact Cell.window_sound scan575_21 (by omega) (by omega)
  by_cases h201 : l < 381
  · exact Cell.window_sound scan575_201 (by omega) (by omega)
  by_cases h381 : l < 561
  · exact Cell.window_sound scan575_381 (by omega) (by omega)
  exact Cell.window_sound scan575_561 (by omega) (by omega)

end LiebAll.Cycles.Bands
