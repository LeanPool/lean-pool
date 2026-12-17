/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Proof1296.Cost0To54
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Proof1296.Cost55To109
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Proof1296.Polynomial
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Proof1296.Support0To54
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Proof1296.Support110To164
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Proof1296.Support165To220
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Proof1296.Support55To109

/-! # Checking the front of the series starting at order 1296 -/

public section

namespace LiebAll.Cycles.Mesh

private theorem support1296 :
    window (massTest tier1296 cell1296 targets1296) 0 221 = true := by
  let test := massTest tier1296 cell1296 targets1296
  exact @window_append test 0 110 111
    (@window_append test 0 55 55 check1296Support0To54 check1296Support55To109)
    (@window_append test 110 55 56 check1296Support110To164 check1296Support165To220)

private theorem cost1296 :
    window (costCheck cell1296 targets1296 band1296) 0 110 = true := by
  let test := costCheck cell1296 targets1296 band1296
  exact @window_append test 0 55 55 check1296Cost0To54 check1296Cost55To109

theorem front1296 : Checked tier1296 cell1296 targets1296 band1296 where
  mass := fun _ hl => window_sound support1296 (Nat.zero_le _) (by omega)
  cost := fun _ hj => window_sound cost1296 (Nat.zero_le _) hj
  poly := check1296Polynomial

end LiebAll.Cycles.Mesh
