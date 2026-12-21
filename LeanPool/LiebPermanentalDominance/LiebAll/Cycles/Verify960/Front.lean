/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Orders960
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Window

/-! # Front coefficient bounds through order 960 -/

public section

namespace LiebAll.Cycles.Bands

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

end LiebAll.Cycles.Bands
