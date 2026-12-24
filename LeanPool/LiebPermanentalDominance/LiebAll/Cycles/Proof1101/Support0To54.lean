/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Front1101
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.FrontTest

/-! # Support indices 0 through 54 for order 1101 -/

public section

namespace LiebAll.Cycles.Mesh

theorem check1101Support0To54 :
    window (massTest tier961 cell1101 targets1101) 0 55 = true := by
  decide +kernel

end LiebAll.Cycles.Mesh
