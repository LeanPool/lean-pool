/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.DenominatorAppend
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.States001

/-! # Kernel replay of the Möbius tail interval `[2501, 3001)` -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.G2TailNum

theorem tailReplay02500 :
    walkV 500 2501 state02500 = state03000 := by
  apply replay_with_denominator_suffix (new :=
    tailDenominators02900 ++ tailDenominators02800 ++ tailDenominators02700 ++
      tailDenominators02600 ++ tailDenominators02500)
  · decide +kernel
  · simp only [state02500, state03000, List.append_assoc]

end TernaryGoldbach.MinorArcs.G2TailNum
