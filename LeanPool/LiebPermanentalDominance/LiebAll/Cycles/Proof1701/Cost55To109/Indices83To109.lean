/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Front1701
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.FrontTest

/-! # Cost indices 83 through 109 for order 1701 -/

public section

namespace LiebAll.Cycles.Mesh

theorem check1701Cost83To109 :
    window (costCheck cell1701 targets1701 linear) 83 27 = true := by
  decide +kernel

end LiebAll.Cycles.Mesh
