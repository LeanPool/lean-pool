/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Front1701
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.FrontTest

/-! # Support indices 165 through 220 for order 1701 -/

public section

namespace LiebAll.Cycles.Mesh

theorem check1701Support165To220 :
    window (massTest tier1296 cell1701 targets1701) 165 56 = true := by
  decide +kernel

end LiebAll.Cycles.Mesh
