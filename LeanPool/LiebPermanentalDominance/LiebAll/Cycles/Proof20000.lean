/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Front20000
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.FrontTest

/-! # Checking the front of the series starting at order 20000 -/

public section

namespace LiebAll.Cycles.Mesh

set_option Elab.async false

private theorem support20000 :
    window (massTest tier6400 cell20000 targets20000) 0 221 = true := by decide +kernel

private theorem cost20000 :
    window (costCheck cell20000 targets20000 linear) 0 110 = true := by decide +kernel

theorem front20000 : Checked tier6400 cell20000 targets20000 linear where
  mass := fun _ hl => window_sound support20000 (Nat.zero_le _) (by omega)
  cost := fun _ hj => window_sound cost20000 (Nat.zero_le _) hj
  poly := by decide +kernel

end LiebAll.Cycles.Mesh
