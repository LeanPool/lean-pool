/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.DenominatorAppend
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.States001

/-! # Kernel replay of the Möbius tail interval `[2001, 2501)` -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.G2TailNum

theorem tailReplay02000 :
    walkV 500 2001 state02000 = state02500 := by
  apply replay_with_denominator_suffix (new :=
    tailDenominators02400 ++ tailDenominators02300 ++ tailDenominators02200 ++
      tailDenominators02100 ++ tailDenominators02000)
  · decide +kernel
  · simp only [state02000, state02500, List.append_assoc]

end TernaryGoldbach.MinorArcs.G2TailNum
