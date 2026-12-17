/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Proof1101.Cost0To54.Indices0To27
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Proof1101.Cost0To54.Indices28To54

/-! # Cost indices 0 through 54 for order 1101 -/

public section

namespace LiebAll.Cycles.Mesh

theorem check1101Cost0To54 :
    window (costCheck cell1101 targets1101 band1101) 0 55 = true := by
  let test := costCheck cell1101 targets1101 band1101
  exact @window_append test 0 28 27 check1101Cost0To27 check1101Cost28To54

end LiebAll.Cycles.Mesh
