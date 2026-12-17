/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Front961
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.FrontTest

/-! # Support indices 165 through 220 for order 961 -/

public section

namespace LiebAll.Cycles.Mesh

theorem check961Support165To220 :
    window (massTest tier961 cell961 targets961) 165 56 = true := by
  decide +kernel

end LiebAll.Cycles.Mesh
