/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.OuterCore
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.ForwardDenominators

/-! # The exact outer tail sum on `[3375, 3625)` -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.G2TailNum

theorem tailOuter3375 :
    outerCFrom state11814.tv tailForwardDenominators 3375 250 =
      203809451875503570885716357950374762603271862337657558002821 := by
  decide +kernel

end TernaryGoldbach.MinorArcs.G2TailNum
