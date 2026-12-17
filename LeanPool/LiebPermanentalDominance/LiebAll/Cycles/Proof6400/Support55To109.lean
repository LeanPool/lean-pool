/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Front6400
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.FrontTest

/-! # Support indices 55 through 109 for order 6400 -/

public section

namespace LiebAll.Cycles.Mesh

theorem check6400Support55To109 :
    window (massTest tier6400 cell6400 targets6400) 55 55 = true := by
  decide +kernel

end LiebAll.Cycles.Mesh
