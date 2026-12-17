/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Front6400
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.FrontTest

/-! # Checking the front of the series starting at order 6400 -/

public section

namespace LiebAll.Cycles.Mesh

set_option Elab.async false

private theorem support6400 :
    window (massTest tier6400 cell6400 targets6400) 0 221 = true := by decide +kernel

private theorem cost6400 :
    window (costCheck cell6400 targets6400 linear) 0 110 = true := by decide +kernel

theorem front6400 : Checked tier6400 cell6400 targets6400 linear where
  mass := fun _ hl => window_sound support6400 (Nat.zero_le _) (by omega)
  cost := fun _ hj => window_sound cost6400 (Nat.zero_le _) hj
  poly := by decide +kernel

end LiebAll.Cycles.Mesh
