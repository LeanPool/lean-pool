/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Proof6400.Cost55To109.Indices55To82
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Proof6400.Cost55To109.Indices83To109

/-! # Cost indices 55 through 109 for order 6400 -/

public section

namespace LiebAll.Cycles.Mesh

theorem check6400Cost55To109 :
    window (costCheck cell6400 targets6400 linear) 55 55 = true := by
  let test := costCheck cell6400 targets6400 linear
  exact @window_append test 55 28 27 check6400Cost55To82 check6400Cost83To109

end LiebAll.Cycles.Mesh
