/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Proof1701.Cost0To54.Indices0To27
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Proof1701.Cost0To54.Indices28To54

/-! # Cost indices 0 through 54 for order 1701 -/

public section

namespace LiebAll.Cycles.Mesh

theorem check1701Cost0To54 :
    window (costCheck cell1701 targets1701 linear) 0 55 = true := by
  let test := costCheck cell1701 targets1701 linear
  exact @window_append test 0 28 27 check1701Cost0To27 check1701Cost28To54

end LiebAll.Cycles.Mesh
