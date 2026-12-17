/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Front1701
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.FrontTest

/-! # Checking the front of the series starting at order 1701 -/

public section

namespace LiebAll.Cycles.Mesh

set_option Elab.async false

private theorem support1701 :
    window (massTest tier1296 cell1701 targets1701) 0 221 = true := by decide +kernel

private theorem cost1701 :
    window (costCheck cell1701 targets1701 linear) 0 110 = true := by decide +kernel

theorem front1701 : Checked tier1296 cell1701 targets1701 linear where
  mass := fun _ hl => window_sound support1701 (Nat.zero_le _) (by omega)
  cost := fun _ hj => window_sound cost1701 (Nat.zero_le _) hj
  poly := by decide +kernel

end LiebAll.Cycles.Mesh
