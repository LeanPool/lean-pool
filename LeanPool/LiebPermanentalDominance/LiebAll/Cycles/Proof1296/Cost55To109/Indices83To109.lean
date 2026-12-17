/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Front1296
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.FrontTest

/-! # Cost indices 83 through 109 for order 1296 -/

public section

namespace LiebAll.Cycles.Mesh

theorem check1296Cost83To109 :
    window (costCheck cell1296 targets1296 band1296) 83 27 = true := by
  decide +kernel

end LiebAll.Cycles.Mesh
