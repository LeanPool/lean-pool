/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Proof1101.Cost0To54
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Proof1101.Cost55To109
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Proof1101.Polynomial
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Proof1101.Support0To54
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Proof1101.Support110To164
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Proof1101.Support165To220
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Proof1101.Support55To109

/-! # Checking the front of the series starting at order 1101 -/

public section

namespace LiebAll.Cycles.Mesh

private theorem support1101 :
    window (massTest tier961 cell1101 targets1101) 0 221 = true := by
  let test := massTest tier961 cell1101 targets1101
  exact @window_append test 0 110 111
    (@window_append test 0 55 55 check1101Support0To54 check1101Support55To109)
    (@window_append test 110 55 56 check1101Support110To164 check1101Support165To220)

private theorem cost1101 :
    window (costCheck cell1101 targets1101 band1101) 0 110 = true := by
  let test := costCheck cell1101 targets1101 band1101
  exact @window_append test 0 55 55 check1101Cost0To54 check1101Cost55To109

theorem front1101 : Checked tier961 cell1101 targets1101 band1101 where
  mass := fun _ hl => window_sound support1101 (Nat.zero_le _) (by omega)
  cost := fun _ hj => window_sound cost1101 (Nat.zero_le _) hj
  poly := check1101Polynomial

end LiebAll.Cycles.Mesh
