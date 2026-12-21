/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Orders271

/-! # Verification for the order band ending at 271 -/

public section

namespace LiebAll.Cycles.Bands

theorem check271 : mediumCheck to271 targets271 = true := by decide +kernel

private theorem front271_first :
    (List.range 35).all (frontCheck to271 targets271) = true := by
  decide +kernel

private theorem front271_last :
    (List.range 35).all (fun j => frontCheck to271 targets271 (j+35)) = true := by
  decide +kernel

theorem front271 (j : ℕ) (hj : j < 70) : frontCheck to271 targets271 j = true := by
  by_cases h : j < 35
  · exact List.all_eq_true.mp front271_first j (List.mem_range.mpr h)
  have h' := List.all_eq_true.mp front271_last (j-35) (List.mem_range.mpr (by omega))
  simpa only [Nat.sub_add_cancel (by omega : 35 ≤ j)] using h'

theorem cell229b7_check : cell229b7.check targets271 = true := by
  decide +kernel

theorem cell242b7_check : cell242b7.check targets271 = true := by
  decide +kernel

theorem cell255b6_check : cell255b6.check targets271 = true := by
  decide +kernel

theorem cell271b7_check : cell271b7.check targets271 = true := by
  decide +kernel

end LiebAll.Cycles.Bands
