/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.Checker

/-!
Curvature and tangent-direction checks on a-priori boxes for the figure-eight lobe
    (kernel-evaluable).
-/

@[expose] public section

namespace Fig8C

/-- curvature / tangent-direction checks on an a-priori box -/
def chkCurvBase (B : St) : Bool :=
  decide ((imcI B.v1 (acc1 B)).hi < 0) && decide (0 < (imcI B.v2 (acc2 B)).lo) &&
    decide (0 < B.v0.x.lo) && decide (B.v1.x.hi < 0) && decide (B.v2.y.hi < 0)
/-- The curvature checks away from the crossing point, including the sign of the curvature of body
    -- 0. -/
def chkCurvFar (B : St) : Bool := chkCurvBase B && decide ((imcI B.v0 (acc0 B)).hi < 0)

end Fig8C
