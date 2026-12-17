/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Front20000
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.FrontTest

/-! # Support indices 165 through 220 for order 20000 -/

public section

namespace LiebAll.Cycles.Mesh

theorem check20000Support165To220 :
    window (massTest tier6400 cell20000 targets20000) 165 56 = true := by
  decide +kernel

end LiebAll.Cycles.Mesh
