/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.LargeSelection
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.UpperWidths
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.LooseHook
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.ShapeTests
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.LargeInputs

/-! # Upper-band shape checks -/

public section

namespace LiebAll.Cycles.Shape

open Lieb Tableau Machine Bands

@[expose] def largeDatum (n : ℕ) : Data := dataLarge (selectLarge n)

@[expose] def largeTest (n h : ℕ) : Bool :=
  let w := Rank.upperWidth n h
  let z := (largeFor n).cell
  let d := largeDatum n
  if h*h ≤ n ∧ n ≤ h*w then
    datumCheck n h w d && cellCheck d z && looseCheck n h w
  else true

@[expose] def largeChunk (lo count : ℕ) : Bool :=
  (List.range count).all fun i => (List.range 19).all fun j => largeTest (lo+i) (12+j)

theorem largeChunk_sound {lo count n h : ℕ} (ht : largeChunk lo count = true)
    (hl : lo ≤ n) (hu : n < lo + count) (hh : 12 ≤ h) (hu' : h < 31) :
    largeTest n h = true := by
  have hn := List.all_eq_true.mp ht (n-lo) (List.mem_range.mpr (by omega))
  have hr := List.all_eq_true.mp hn (h-12) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hl, Nat.add_sub_of_le hh] using hr

end LiebAll.Cycles.Shape
