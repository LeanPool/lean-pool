/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Proof1701.Cost0To54
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Proof1701.Cost55To109
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Proof1701.Support0To54
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Proof1701.Support110To164
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Proof1701.Support165To220
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Proof1701.Support55To109

/-! # Checking the front of the series starting at order 1701 -/

public section

namespace LiebAll.Cycles.Mesh

private theorem support1701 :
    window (massTest tier1296 cell1701 targets1701) 0 221 = true := by
  let test := massTest tier1296 cell1701 targets1701
  exact @window_append test 0 110 111
    (@window_append test 0 55 55 check1701Support0To54 check1701Support55To109)
    (@window_append test 110 55 56 check1701Support110To164 check1701Support165To220)

private theorem cost1701 :
    window (costCheck cell1701 targets1701 linear) 0 110 = true := by
  let test := costCheck cell1701 targets1701 linear
  exact @window_append test 0 55 55 check1701Cost0To54 check1701Cost55To109

theorem front1701 : Checked tier1296 cell1701 targets1701 linear where
  mass := fun _ hl => window_sound support1701 (Nat.zero_le _) (by omega)
  cost := fun _ hj => window_sound cost1701 (Nat.zero_le _) hj
  poly := by rfl

end LiebAll.Cycles.Mesh
