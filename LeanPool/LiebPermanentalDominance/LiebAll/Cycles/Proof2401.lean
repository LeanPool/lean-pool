/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Front2401
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.FrontTest

/-! # Checking the front of the series starting at order 2401 -/

public section

namespace LiebAll.Cycles.Mesh

set_option Elab.async false

private theorem support2401 :
    window (massTest tier2401 cell2401 targets2401) 0 221 = true := by decide +kernel

private theorem cost2401 :
    window (costCheck cell2401 targets2401 linear) 0 110 = true := by decide +kernel

theorem front2401 : Checked tier2401 cell2401 targets2401 linear where
  mass := fun _ hl => window_sound support2401 (Nat.zero_le _) (by omega)
  cost := fun _ hj => window_sound cost2401 (Nat.zero_le _) hj
  poly := by decide +kernel

end LiebAll.Cycles.Mesh
