/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Proof961.Cost0To54
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Proof961.Cost55To109
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Proof961.Polynomial
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Proof961.Support0To54
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Proof961.Support110To164
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Proof961.Support165To220
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Proof961.Support55To109

/-! # Checking the front of the series starting at order 961 -/

public section

namespace LiebAll.Cycles.Mesh

private theorem support961 :
    window (massTest tier961 cell961 targets961) 0 221 = true := by
  let test := massTest tier961 cell961 targets961
  exact @window_append test 0 110 111
    (@window_append test 0 55 55 check961Support0To54 check961Support55To109)
    (@window_append test 110 55 56 check961Support110To164 check961Support165To220)

private theorem cost961 :
    window (costCheck cell961 targets961 band961) 0 110 = true := by
  let test := costCheck cell961 targets961 band961
  exact @window_append test 0 55 55 check961Cost0To54 check961Cost55To109

theorem front961 : Checked tier961 cell961 targets961 band961 where
  mass := fun _ hl => window_sound support961 (Nat.zero_le _) (by omega)
  cost := fun _ hj => window_sound cost961 (Nat.zero_le _) hj
  poly := check961Polynomial

end LiebAll.Cycles.Mesh
