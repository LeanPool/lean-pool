/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Orders960
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Window

/-! # Verification for the order band ending at 960 -/

public section

namespace LiebAll.Cycles.Bands

theorem check960 : mediumCheck to960 targets960 = true := by decide +kernel

private theorem front960_first :
    (List.range 35).all (frontCheck to960 targets960) = true := by
  decide +kernel

private theorem front960_last :
    (List.range 35).all (fun j => frontCheck to960 targets960 (j+35)) = true := by
  decide +kernel

theorem front960 (j : ℕ) (hj : j < 70) : frontCheck to960 targets960 j = true := by
  by_cases h : j < 35
  · exact List.all_eq_true.mp front960_first j (List.mem_range.mpr h)
  have h' := List.all_eq_true.mp front960_last (j-35) (List.mem_range.mpr (by omega))
  simpa only [Nat.sub_add_cancel (by omega : 35 ≤ j)] using h'

private theorem scan960_21 : cell960.window targets960 21 180 = true := by
  decide +kernel

private theorem scan960_201 : cell960.window targets960 201 180 = true := by
  decide +kernel

private theorem scan960_381 : cell960.window targets960 381 180 = true := by
  decide +kernel

private theorem scan960_561 : cell960.window targets960 561 180 = true := by
  decide +kernel

private theorem scan960_741 : cell960.window targets960 741 180 = true := by
  decide +kernel

private theorem scan960_921 : cell960.window targets960 921 40 = true := by
  decide +kernel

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
