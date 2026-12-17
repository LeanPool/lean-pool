/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Orders323

/-! # Verification for the order band ending at 323 -/

public section

namespace LiebAll.Cycles.Bands

theorem check323 : mediumCheck to323 targets323 = true := by decide +kernel

private theorem front323_first :
    (List.range 35).all (frontCheck to323 targets323) = true := by
  decide +kernel

private theorem front323_last :
    (List.range 35).all (fun j => frontCheck to323 targets323 (j+35)) = true := by
  decide +kernel

theorem front323 (j : ℕ) (hj : j < 70) : frontCheck to323 targets323 j = true := by
  by_cases h : j < 35
  · exact List.all_eq_true.mp front323_first j (List.mem_range.mpr h)
  have h' := List.all_eq_true.mp front323_last (j-35) (List.mem_range.mpr (by omega))
  simpa only [Nat.sub_add_cancel (by omega : 35 ≤ j)] using h'

theorem cell288b4_check : cell288b4.check targets323 = true := by
  decide +kernel

theorem cell288b6_check : cell288b6.check targets323 = true := by
  decide +kernel

theorem cell323b4_check : cell323b4.check targets323 = true := by
  decide +kernel

theorem cell323b7_check : cell323b7.check targets323 = true := by
  decide +kernel

end LiebAll.Cycles.Bands
