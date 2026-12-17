/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.ShapeTests

/-! # Exhaustion of the finite shape tests -/

public section

namespace LiebAll.Cycles.Shape

private theorem checked144 : chunk 144 76 = true := by decide +kernel

private theorem checked220 : chunk 220 48 = true := by decide +kernel

private theorem checked268 : chunk 268 40 = true := by decide +kernel

private theorem checked308 : chunk 308 40 = true := by decide +kernel

private theorem checked348 : chunk 348 40 = true := by decide +kernel

private theorem checked388 : chunk 388 40 = true := by decide +kernel

private theorem checked428 : chunk 428 30 = true := by decide +kernel

private theorem checked458 : chunk 458 30 = true := by decide +kernel

private theorem checked488 : chunk 488 22 = true := by decide +kernel

private theorem checked510 : chunk 510 19 = true := by decide +kernel

private theorem chunk_sound {lo count n h : ℕ} (ht : chunk lo count = true)
    (hl : lo ≤ n) (hu : n < lo + count) (hh : 12 ≤ h) (hu' : h < 23) :
    shapeCheck n h = true := by
  have hn := List.all_eq_true.mp ht (n-lo) (List.mem_range.mpr (by omega))
  have hr := List.all_eq_true.mp hn (h-12) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hl, Nat.add_sub_of_le hh] using hr

theorem shapeCheck_eq_true {n h : ℕ} (hl : 144 ≤ n) (hu : n ≤ 528)
    (hh : 12 ≤ h) (hs : h * h ≤ n) : shapeCheck n h = true := by
  have h23 : h < 23 := by
    by_contra! h'
    have := (Nat.mul_le_mul h' h').trans hs
    omega
  by_cases h144 : n < 220
  · exact chunk_sound checked144 (by omega) (by omega) hh h23
  by_cases h220 : n < 268
  · exact chunk_sound checked220 (by omega) (by omega) hh h23
  by_cases h268 : n < 308
  · exact chunk_sound checked268 (by omega) (by omega) hh h23
  by_cases h308 : n < 348
  · exact chunk_sound checked308 (by omega) (by omega) hh h23
  by_cases h348 : n < 388
  · exact chunk_sound checked348 (by omega) (by omega) hh h23
  by_cases h388 : n < 428
  · exact chunk_sound checked388 (by omega) (by omega) hh h23
  by_cases h428 : n < 458
  · exact chunk_sound checked428 (by omega) (by omega) hh h23
  by_cases h458 : n < 488
  · exact chunk_sound checked458 (by omega) (by omega) hh h23
  by_cases h488 : n < 510
  · exact chunk_sound checked488 (by omega) (by omega) hh h23
  exact chunk_sound checked510 (by omega) (by omega) hh h23

end LiebAll.Cycles.Shape
