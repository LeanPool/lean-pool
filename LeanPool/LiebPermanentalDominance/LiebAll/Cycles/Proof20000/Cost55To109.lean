/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Proof20000.Cost55To109.Indices55To82
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Proof20000.Cost55To109.Indices83To109

/-! # Cost indices 55 through 109 for order 20000 -/

public section

namespace LiebAll.Cycles.Mesh

theorem check20000Cost55To109 :
    window (costCheck cell20000 targets20000 linear) 55 55 = true := by
  let test := costCheck cell20000 targets20000 linear
  exact @window_append test 55 28 27 check20000Cost55To82 check20000Cost83To109

end LiebAll.Cycles.Mesh
