/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Front961
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.FrontTest

/-! # Cost indices 55 through 82 for order 961 -/

public section

namespace LiebAll.Cycles.Mesh

theorem check961Cost55To82 :
    window (costCheck cell961 targets961 band961) 55 28 = true := by
  decide +kernel

end LiebAll.Cycles.Mesh
