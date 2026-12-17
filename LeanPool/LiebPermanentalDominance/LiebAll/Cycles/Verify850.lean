/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Orders850
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Window

/-! # Verification for the order band ending at 850 -/

public section

namespace LiebAll.Cycles.Bands

theorem check850 : mediumCheck to850 targets850 = true := by decide +kernel

private theorem front850_first :
    (List.range 35).all (frontCheck to850 targets850) = true := by
  decide +kernel

private theorem front850_last :
    (List.range 35).all (fun j => frontCheck to850 targets850 (j+35)) = true := by
  decide +kernel

theorem front850 (j : ℕ) (hj : j < 70) : frontCheck to850 targets850 j = true := by
  by_cases h : j < 35
  · exact List.all_eq_true.mp front850_first j (List.mem_range.mpr h)
  have h' := List.all_eq_true.mp front850_last (j-35) (List.mem_range.mpr (by omega))
  simpa only [Nat.sub_add_cancel (by omega : 35 ≤ j)] using h'

private theorem scan850_21 : cell850.window targets850 21 180 = true := by
  decide +kernel

private theorem scan850_201 : cell850.window targets850 201 180 = true := by
  decide +kernel

private theorem scan850_381 : cell850.window targets850 381 180 = true := by
  decide +kernel

private theorem scan850_561 : cell850.window targets850 561 180 = true := by
  decide +kernel

private theorem scan850_741 : cell850.window targets850 741 110 = true := by
  decide +kernel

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
