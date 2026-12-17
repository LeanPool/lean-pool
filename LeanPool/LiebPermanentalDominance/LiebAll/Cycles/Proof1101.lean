/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Front1101
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.FrontTest

/-! # Checking the front of the series starting at order 1101 -/

public section

namespace LiebAll.Cycles.Mesh

set_option Elab.async false

private theorem support1101 :
    window (massTest tier961 cell1101 targets1101) 0 221 = true := by decide +kernel

private theorem cost1101 :
    window (costCheck cell1101 targets1101 band1101) 0 110 = true := by decide +kernel

theorem front1101 : Checked tier961 cell1101 targets1101 band1101 where
  mass := fun _ hl => window_sound support1101 (Nat.zero_le _) (by omega)
  cost := fun _ hj => window_sound cost1101 (Nat.zero_le _) hj
  poly := by decide +kernel

end LiebAll.Cycles.Mesh
