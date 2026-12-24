/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Orders400

/-! # Verification for the order band ending at 400 -/

public section

namespace LiebAll.Cycles.Bands

theorem check400 : mediumCheck to400 targets400 = true := by decide +kernel

private theorem front400_first :
    (List.range 35).all (frontCheck to400 targets400) = true := by
  decide +kernel

private theorem front400_last :
    (List.range 35).all (fun j => frontCheck to400 targets400 (j+35)) = true := by
  decide +kernel

theorem front400 (j : ℕ) (hj : j < 70) : frontCheck to400 targets400 j = true := by
  by_cases h : j < 35
  · exact List.all_eq_true.mp front400_first j (List.mem_range.mpr h)
  have h' := List.all_eq_true.mp front400_last (j-35) (List.mem_range.mpr (by omega))
  simpa only [Nat.sub_add_cancel (by omega : 35 ≤ j)] using h'

theorem cell360b7_check : cell360b7.check targets400 = true := by
  decide +kernel

theorem cell400b7_check : cell400b7.check targets400 = true := by
  decide +kernel

end LiebAll.Cycles.Bands
