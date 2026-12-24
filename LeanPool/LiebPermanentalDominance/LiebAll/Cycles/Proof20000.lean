/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Proof20000.Cost0To54
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Proof20000.Cost55To109
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Proof20000.Support0To54
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Proof20000.Support110To164
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Proof20000.Support165To220
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Proof20000.Support55To109

/-! # Checking the front of the series starting at order 20000 -/

public section

namespace LiebAll.Cycles.Mesh

private theorem support20000 :
    window (massTest tier6400 cell20000 targets20000) 0 221 = true := by
  let test := massTest tier6400 cell20000 targets20000
  exact @window_append test 0 110 111
    (@window_append test 0 55 55 check20000Support0To54 check20000Support55To109)
    (@window_append test 110 55 56 check20000Support110To164 check20000Support165To220)

private theorem cost20000 :
    window (costCheck cell20000 targets20000 linear) 0 110 = true := by
  let test := costCheck cell20000 targets20000 linear
  exact @window_append test 0 55 55 check20000Cost0To54 check20000Cost55To109

theorem front20000 : Checked tier6400 cell20000 targets20000 linear where
  mass := fun _ hl => window_sound support20000 (Nat.zero_le _) (by omega)
  cost := fun _ hj => window_sound cost20000 (Nat.zero_le _) hj
  poly := by rfl

end LiebAll.Cycles.Mesh
