/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Front2401
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.FrontTest

/-! # Cost indices 55 through 109 for order 2401 -/

public section

namespace LiebAll.Cycles.Mesh

theorem check2401Cost55To109 :
    window (costCheck cell2401 targets2401 linear) 55 55 = true := by
  decide +kernel

end LiebAll.Cycles.Mesh
