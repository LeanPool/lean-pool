/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Proof1101.Cost55To109.Indices55To82
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Proof1101.Cost55To109.Indices83To109

/-! # Cost indices 55 through 109 for order 1101 -/

public section

namespace LiebAll.Cycles.Mesh

theorem check1101Cost55To109 :
    window (costCheck cell1101 targets1101 band1101) 55 55 = true := by
  let test := costCheck cell1101 targets1101 band1101
  exact @window_append test 55 28 27 check1101Cost55To82 check1101Cost83To109

end LiebAll.Cycles.Mesh
