/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Proof1296.Cost55To109.Indices55To82
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Proof1296.Cost55To109.Indices83To109

/-! # Cost indices 55 through 109 for order 1296 -/

public section

namespace LiebAll.Cycles.Mesh

theorem check1296Cost55To109 :
    window (costCheck cell1296 targets1296 band1296) 55 55 = true := by
  let test := costCheck cell1296 targets1296 band1296
  exact @window_append test 55 28 27 check1296Cost55To82 check1296Cost83To109

end LiebAll.Cycles.Mesh
