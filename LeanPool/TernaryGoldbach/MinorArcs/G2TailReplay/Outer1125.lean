/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.OuterCore
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.ForwardDenominators

/-! # The exact outer tail sum on `[1125, 1375)` -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.G2TailNum

theorem tailOuter1125 :
    outerCFrom state11814.tv tailForwardDenominators 1125 250 =
      669572379834499564128802904853076326105970242096833615937870 := by
  decide +kernel

end TernaryGoldbach.MinorArcs.G2TailNum
