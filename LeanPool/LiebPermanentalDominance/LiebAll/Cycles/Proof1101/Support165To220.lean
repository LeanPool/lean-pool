/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Front1101
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.FrontTest

/-! # Support indices 165 through 220 for order 1101 -/

public section

namespace LiebAll.Cycles.Mesh

theorem check1101Support165To220 :
    window (massTest tier961 cell1101 targets1101) 165 56 = true := by
  decide +kernel

end LiebAll.Cycles.Mesh
