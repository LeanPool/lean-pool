/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Orders675
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Window

/-! # Verification for the order band ending at 675 -/

public section

namespace LiebAll.Cycles.Bands

theorem check675 : mediumCheck to675 targets675 = true := by decide +kernel

private theorem front675_first :
    (List.range 35).all (frontCheck to675 targets675) = true := by
  decide +kernel

private theorem front675_last :
    (List.range 35).all (fun j => frontCheck to675 targets675 (j+35)) = true := by
  decide +kernel

theorem front675 (j : ℕ) (hj : j < 70) : frontCheck to675 targets675 j = true := by
  by_cases h : j < 35
  · exact List.all_eq_true.mp front675_first j (List.mem_range.mpr h)
  have h' := List.all_eq_true.mp front675_last (j-35) (List.mem_range.mpr (by omega))
  simpa only [Nat.sub_add_cancel (by omega : 35 ≤ j)] using h'

private theorem scan675_21 : cell675.window targets675 21 180 = true := by
  decide +kernel

private theorem scan675_201 : cell675.window targets675 201 180 = true := by
  decide +kernel

private theorem scan675_381 : cell675.window targets675 381 180 = true := by
  decide +kernel

private theorem scan675_561 : cell675.window targets675 561 115 = true := by
  decide +kernel

theorem cell675_check : cell675.check targets675 = true := by
  apply Cell.check_of_covers (by decide +kernel) (by decide +kernel)
  intro l hlo hhi
  change l ≤ 675 at hhi
  by_cases h21 : l < 201
  · exact Cell.window_sound scan675_21 (by omega) (by omega)
  by_cases h201 : l < 381
  · exact Cell.window_sound scan675_201 (by omega) (by omega)
  by_cases h381 : l < 561
  · exact Cell.window_sound scan675_381 (by omega) (by omega)
  exact Cell.window_sound scan675_561 (by omega) (by omega)

end LiebAll.Cycles.Bands
