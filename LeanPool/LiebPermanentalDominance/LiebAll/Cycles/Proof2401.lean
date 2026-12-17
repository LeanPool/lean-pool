/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Proof2401.Cost0To54
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Proof2401.Cost55To109
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Proof2401.Support0To54
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Proof2401.Support110To164
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Proof2401.Support165To220
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Proof2401.Support55To109

/-! # Checking the front of the series starting at order 2401 -/

public section

namespace LiebAll.Cycles.Mesh

private theorem support2401 :
    window (massTest tier2401 cell2401 targets2401) 0 221 = true := by
  let test := massTest tier2401 cell2401 targets2401
  exact @window_append test 0 110 111
    (@window_append test 0 55 55 check2401Support0To54 check2401Support55To109)
    (@window_append test 110 55 56 check2401Support110To164 check2401Support165To220)

private theorem cost2401 :
    window (costCheck cell2401 targets2401 linear) 0 110 = true := by
  let test := costCheck cell2401 targets2401 linear
  exact @window_append test 0 55 55 check2401Cost0To54 check2401Cost55To109

theorem front2401 : Checked tier2401 cell2401 targets2401 linear where
  mass := fun _ hl => window_sound support2401 (Nat.zero_le _) (by omega)
  cost := fun _ hj => window_sound cost2401 (Nat.zero_le _) hj
  poly := by rfl

end LiebAll.Cycles.Mesh
