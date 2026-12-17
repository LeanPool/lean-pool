/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Orders440

/-! # Verification for the order band ending at 440 -/

public section

namespace LiebAll.Cycles.Bands

theorem check440 : mediumCheck to440 targets440 = true := by decide +kernel

private theorem front440_first :
    (List.range 35).all (frontCheck to440 targets440) = true := by
  decide +kernel

private theorem front440_last :
    (List.range 35).all (fun j => frontCheck to440 targets440 (j+35)) = true := by
  decide +kernel

theorem front440 (j : ℕ) (hj : j < 70) : frontCheck to440 targets440 j = true := by
  by_cases h : j < 35
  · exact List.all_eq_true.mp front440_first j (List.mem_range.mpr h)
  have h' := List.all_eq_true.mp front440_last (j-35) (List.mem_range.mpr (by omega))
  simpa only [Nat.sub_add_cancel (by omega : 35 ≤ j)] using h'

theorem cell440b4_check : cell440b4.check targets440 = true := by
  decide +kernel

theorem cell440b7_check : cell440b7.check targets440 = true := by
  decide +kernel

end LiebAll.Cycles.Bands
