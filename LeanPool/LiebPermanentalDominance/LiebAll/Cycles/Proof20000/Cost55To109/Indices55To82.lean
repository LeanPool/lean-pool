/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Front20000
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.FrontTest

/-! # Cost indices 55 through 82 for order 20000 -/

public section

namespace LiebAll.Cycles.Mesh

theorem check20000Cost55To82 :
    window (costCheck cell20000 targets20000 linear) 55 28 = true := by
  decide +kernel

end LiebAll.Cycles.Mesh
