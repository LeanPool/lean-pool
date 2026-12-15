/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.OuterCore
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.ForwardDenominators

/-! # The exact outer tail sum on `[3125, 3375)` -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.G2TailNum

theorem tailOuter3125 :
    outerCFrom state11814.tv tailForwardDenominators 3125 250 =
      237848539679704039490274379820165731160968622308218628327240 := by
  decide +kernel

end TernaryGoldbach.MinorArcs.G2TailNum
