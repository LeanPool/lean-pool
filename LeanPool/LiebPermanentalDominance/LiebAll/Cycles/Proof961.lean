/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Front961
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.FrontTest

/-! # Checking the front of the series starting at order 961 -/

public section

namespace LiebAll.Cycles.Mesh

set_option Elab.async false

private theorem support961 :
    window (massTest tier961 cell961 targets961) 0 221 = true := by decide +kernel

private theorem cost961 :
    window (costCheck cell961 targets961 band961) 0 110 = true := by decide +kernel

theorem front961 : Checked tier961 cell961 targets961 band961 where
  mass := fun _ hl => window_sound support961 (Nat.zero_le _) (by omega)
  cost := fun _ hj => window_sound cost961 (Nat.zero_le _) hj
  poly := by decide +kernel

end LiebAll.Cycles.Mesh
