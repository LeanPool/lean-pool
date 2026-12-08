/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.DenominatorAppend
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.States004
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.States005

/-! # Kernel replay of the Möbius tail interval `[9501, 10001)` -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.G2TailNum

theorem tailReplay09500 :
    walkV 500 9501 state09500 = state10000 := by
  apply replay_with_denominator_suffix (new :=
    tailDenominators09900 ++ tailDenominators09800 ++ tailDenominators09700 ++
      tailDenominators09600 ++ tailDenominators09500)
  · decide +kernel
  · simp only [state09500, state10000, List.append_assoc]

end TernaryGoldbach.MinorArcs.G2TailNum
