/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Front1296
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.FrontTest

/-! # Checking the front of the series starting at order 1296 -/

public section

namespace LiebAll.Cycles.Mesh

set_option Elab.async false

private theorem support1296 :
    window (massTest tier1296 cell1296 targets1296) 0 221 = true := by decide +kernel

private theorem cost1296 :
    window (costCheck cell1296 targets1296 band1296) 0 110 = true := by decide +kernel

theorem front1296 : Checked tier1296 cell1296 targets1296 band1296 where
  mass := fun _ hl => window_sound support1296 (Nat.zero_le _) (by omega)
  cost := fun _ hj => window_sound cost1296 (Nat.zero_le _) hj
  poly := by decide +kernel

end LiebAll.Cycles.Mesh
