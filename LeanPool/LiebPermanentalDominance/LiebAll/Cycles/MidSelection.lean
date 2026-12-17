/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Orders271
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Orders323
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Orders400
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Orders440
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Orders528

/-! # Order and height coverage from 220 through 528 -/

public section

namespace LiebAll.Cycles.Bands

/-- The data needed at a given order and height. -/
structure Mid where
  /-- The support and moment cell chosen for this medium band. -/
  cell : Cell
  /-- The bounding-line and coefficient data for the chosen medium band. -/
  band : Band
  /-- The short and tail coefficient targets paired with this medium cell. -/
  target : Targets

/-- The two height cuts in the merged support bounds occur at
`h/√n = 9/10` and `h/√n = 47/50`. -/
@[expose] def midFor (n h : ℕ) : Mid :=
  if n ≤ 229 then ⟨cell229b7, to271, targets271⟩ else
  if n ≤ 242 then ⟨cell242b7, to271, targets271⟩ else
  if n ≤ 255 then ⟨cell255b6, to271, targets271⟩ else
  if n ≤ 271 then ⟨cell271b7, to271, targets271⟩ else
  if n ≤ 288 then
    if 100*h*h ≤ 81*n then ⟨cell288b4, to323, targets323⟩
    else ⟨cell288b6, to323, targets323⟩
  else if n ≤ 323 then
    if 100*h*h ≤ 81*n then ⟨cell323b4, to323, targets323⟩
    else ⟨cell323b7, to323, targets323⟩
  else if n ≤ 360 then ⟨cell360b7, to400, targets400⟩
  else if n ≤ 400 then ⟨cell400b7, to400, targets400⟩
  else if n ≤ 440 then
    if 100*h*h ≤ 81*n then ⟨cell440b4, to440, targets440⟩
    else ⟨cell440b7, to440, targets440⟩
  else if n ≤ 484 then
    if 2500*h*h ≤ 2209*n then ⟨cell484b5, to528, targets528⟩
    else ⟨cell484b7, to528, targets528⟩
  else if 2500*h*h ≤ 2209*n then ⟨cell528b5, to528, targets528⟩
  else ⟨cell528b7, to528, targets528⟩

private theorem covered :
    (List.range 309).all (fun i => (List.range 23).all (fun h =>
      let n := i+220
      let z := midFor n h
      decide (z.cell.lo ≤ n ∧ n ≤ z.cell.hi ∧ n ≤ z.band.top))) = true := by
  decide +kernel

theorem midFor_mem {n h : ℕ} (hn : 220 ≤ n) (hu : n ≤ 528) (hs : h * h ≤ n) :
    (midFor n h).cell.lo ≤ n ∧ n ≤ (midFor n h).cell.hi ∧ n ≤ (midFor n h).band.top := by
  have h23 : h < 23 := by
    by_contra! h'
    have := (Nat.mul_le_mul h' h').trans hs
    omega
  have h₁ := List.all_eq_true.mp covered (n-220) (List.mem_range.mpr (by omega))
  have h₂ := List.all_eq_true.mp h₁ h (List.mem_range.mpr h23)
  simpa only [Nat.sub_add_cancel hn] using of_decide_eq_true h₂

end LiebAll.Cycles.Bands
