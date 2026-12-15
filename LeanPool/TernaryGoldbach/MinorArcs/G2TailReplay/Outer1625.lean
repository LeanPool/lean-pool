/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.OuterCore
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.ForwardDenominators

/-! # The exact outer tail sum on `[1625, 1875)` -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.G2TailNum

theorem tailOuter1625 :
    outerCFrom state11814.tv tailForwardDenominators 1625 250 =
      500040264267490005454329155706417801342874935546267720279462 := by
  decide +kernel

end TernaryGoldbach.MinorArcs.G2TailNum
