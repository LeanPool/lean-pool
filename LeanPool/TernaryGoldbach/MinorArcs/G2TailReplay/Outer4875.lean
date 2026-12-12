/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.OuterCore
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.ForwardDenominators

/-! # The exact outer tail sum on `[4875, 5000)` -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.G2TailNum

theorem tailOuter4875 :
    outerCFrom state11814.tv tailForwardDenominators 4875 125 =
      51956342243841579745733241020300982194283317469473299995171 := by
  decide +kernel

end TernaryGoldbach.MinorArcs.G2TailNum
