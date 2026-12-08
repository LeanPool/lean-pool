/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.DenominatorAppend
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.States003

/-! # Kernel replay of the Möbius tail interval `[6501, 7001)` -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.G2TailNum

theorem tailReplay06500 :
    walkV 500 6501 state06500 = state07000 := by
  apply replay_with_denominator_suffix (new :=
    tailDenominators06900 ++ tailDenominators06800 ++ tailDenominators06700 ++
      tailDenominators06600 ++ tailDenominators06500)
  · decide +kernel
  · simp only [state06500, state07000, List.append_assoc]

end TernaryGoldbach.MinorArcs.G2TailNum
