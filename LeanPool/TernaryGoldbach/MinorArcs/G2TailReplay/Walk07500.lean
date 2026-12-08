/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.DenominatorAppend
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.States003
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.States004

/-! # Kernel replay of the Möbius tail interval `[7501, 8001)` -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.G2TailNum

theorem tailReplay07500 :
    walkV 500 7501 state07500 = state08000 := by
  apply replay_with_denominator_suffix (new :=
    tailDenominators07900 ++ tailDenominators07800 ++ tailDenominators07700 ++
      tailDenominators07600 ++ tailDenominators07500)
  · decide +kernel
  · simp only [state07500, state08000, List.append_assoc]

end TernaryGoldbach.MinorArcs.G2TailNum
