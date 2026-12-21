/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Proof6400.Cost0To54
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Proof6400.Cost55To109
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Proof6400.Support0To54
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Proof6400.Support110To164
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Proof6400.Support165To220
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Proof6400.Support55To109

/-! # Checking the front of the series starting at order 6400 -/

public section

namespace LiebAll.Cycles.Mesh

private theorem support6400 :
    window (massTest tier6400 cell6400 targets6400) 0 221 = true := by
  let test := massTest tier6400 cell6400 targets6400
  exact @window_append test 0 110 111
    (@window_append test 0 55 55 check6400Support0To54 check6400Support55To109)
    (@window_append test 110 55 56 check6400Support110To164 check6400Support165To220)

private theorem cost6400 :
    window (costCheck cell6400 targets6400 linear) 0 110 = true := by
  let test := costCheck cell6400 targets6400 linear
  exact @window_append test 0 55 55 check6400Cost0To54 check6400Cost55To109

theorem front6400 : Checked tier6400 cell6400 targets6400 linear where
  mass := fun _ hl => window_sound support6400 (Nat.zero_le _) (by omega)
  cost := fun _ hj => window_sound cost6400 (Nat.zero_le _) hj
  poly := by rfl

end LiebAll.Cycles.Mesh
