/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Proof2401.Cost0To54.Indices0To27
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Proof2401.Cost0To54.Indices28To54

/-! # Cost indices 0 through 54 for order 2401 -/

public section

namespace LiebAll.Cycles.Mesh

theorem check2401Cost0To54 :
    window (costCheck cell2401 targets2401 linear) 0 55 = true := by
  let test := costCheck cell2401 targets2401 linear
  exact @window_append test 0 28 27 check2401Cost0To27 check2401Cost28To54

end LiebAll.Cycles.Mesh
