/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Orders528

/-! # Verification for the order band ending at 528 -/

public section

namespace LiebAll.Cycles.Bands

theorem check528 : mediumCheck to528 targets528 = true := by decide +kernel

private theorem front528_first :
    (List.range 35).all (frontCheck to528 targets528) = true := by
  decide +kernel

private theorem front528_last :
    (List.range 35).all (fun j => frontCheck to528 targets528 (j+35)) = true := by
  decide +kernel

theorem front528 (j : ℕ) (hj : j < 70) : frontCheck to528 targets528 j = true := by
  by_cases h : j < 35
  · exact List.all_eq_true.mp front528_first j (List.mem_range.mpr h)
  have h' := List.all_eq_true.mp front528_last (j-35) (List.mem_range.mpr (by omega))
  simpa only [Nat.sub_add_cancel (by omega : 35 ≤ j)] using h'

theorem cell484b5_check : cell484b5.check targets528 = true := by
  decide +kernel

theorem cell484b7_check : cell484b7.check targets528 = true := by
  decide +kernel

theorem cell528b5_check : cell528b5.check targets528 = true := by
  decide +kernel

theorem cell528b7_check : cell528b7.check targets528 = true := by
  decide +kernel

end LiebAll.Cycles.Bands
