/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.DenominatorAppend
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.States003

/-! # Kernel replay of the Möbius tail interval `[7001, 7501)` -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.G2TailNum

theorem tailReplay07000 :
    walkV 500 7001 state07000 = state07500 := by
  apply replay_with_denominator_suffix (new :=
    tailDenominators07400 ++ tailDenominators07300 ++ tailDenominators07200 ++
      tailDenominators07100 ++ tailDenominators07000)
  · decide +kernel
  · simp only [state07000, state07500, List.append_assoc]

end TernaryGoldbach.MinorArcs.G2TailNum
