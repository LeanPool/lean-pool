/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.MidSelection
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Orders575
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Orders675
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Orders728
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Orders850
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Orders960

/-! # Five order bands from 529 through 960 -/

public section

namespace LiebAll.Cycles.Bands

/-- The same cost and support data work at every admissible height in
these order bands. -/
@[expose] def largeFor (n : ℕ) : Mid :=
  if n ≤ 575 then ⟨cell575, to575, targets575⟩ else
  if n ≤ 675 then ⟨cell675, to675, targets675⟩ else
  if n ≤ 728 then ⟨cell728, to728, targets728⟩ else
  if n ≤ 850 then ⟨cell850, to850, targets850⟩ else
  ⟨cell960, to960, targets960⟩

private theorem covered :
    (List.range 432).all (fun i =>
      let n := i+529
      let z := largeFor n
      decide (z.cell.lo ≤ n ∧ n ≤ z.cell.hi ∧ n ≤ z.band.top ∧ z.cell.Z = Cell.scale)) =
      true := by
  decide +kernel

theorem largeFor_mem {n : ℕ} (hn : 529 ≤ n) (hu : n ≤ 960) :
    (largeFor n).cell.lo ≤ n ∧ n ≤ (largeFor n).cell.hi ∧ n ≤ (largeFor n).band.top ∧
      (largeFor n).cell.Z = Cell.scale := by
  have h₁ := List.all_eq_true.mp covered (n-529) (List.mem_range.mpr (by omega))
  simpa only [Nat.sub_add_cancel hn] using of_decide_eq_true h₁

end LiebAll.Cycles.Bands
