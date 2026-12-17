/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Orders728
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Window

/-! # Verification for the order band ending at 728 -/

public section

namespace LiebAll.Cycles.Bands

theorem check728 : mediumCheck to728 targets728 = true := by decide +kernel

private theorem front728_first :
    (List.range 35).all (frontCheck to728 targets728) = true := by
  decide +kernel

private theorem front728_last :
    (List.range 35).all (fun j => frontCheck to728 targets728 (j+35)) = true := by
  decide +kernel

theorem front728 (j : ℕ) (hj : j < 70) : frontCheck to728 targets728 j = true := by
  by_cases h : j < 35
  · exact List.all_eq_true.mp front728_first j (List.mem_range.mpr h)
  have h' := List.all_eq_true.mp front728_last (j-35) (List.mem_range.mpr (by omega))
  simpa only [Nat.sub_add_cancel (by omega : 35 ≤ j)] using h'

private theorem scan728_21 : cell728.window targets728 21 180 = true := by
  decide +kernel

private theorem scan728_201 : cell728.window targets728 201 180 = true := by
  decide +kernel

private theorem scan728_381 : cell728.window targets728 381 180 = true := by
  decide +kernel

private theorem scan728_561 : cell728.window targets728 561 168 = true := by
  decide +kernel

theorem cell728_check : cell728.check targets728 = true := by
  apply Cell.check_of_covers (by decide +kernel) (by decide +kernel)
  intro l hlo hhi
  change l ≤ 728 at hhi
  by_cases h21 : l < 201
  · exact Cell.window_sound scan728_21 (by omega) (by omega)
  by_cases h201 : l < 381
  · exact Cell.window_sound scan728_201 (by omega) (by omega)
  by_cases h381 : l < 561
  · exact Cell.window_sound scan728_381 (by omega) (by omega)
  exact Cell.window_sound scan728_561 (by omega) (by omega)

end LiebAll.Cycles.Bands
