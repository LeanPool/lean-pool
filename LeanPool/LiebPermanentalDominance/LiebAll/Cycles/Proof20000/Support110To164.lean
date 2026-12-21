/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Front20000
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.FrontTest

/-! # Support indices 110 through 164 for order 20000 -/

public section

namespace LiebAll.Cycles.Mesh

theorem check20000Support110To164 :
    window (massTest tier6400 cell20000 targets20000) 110 55 = true := by
  decide +kernel

end LiebAll.Cycles.Mesh
