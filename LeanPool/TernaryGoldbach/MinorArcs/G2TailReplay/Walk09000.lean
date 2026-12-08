/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.DenominatorAppend
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.States004

/-! # Kernel replay of the Möbius tail interval `[9001, 9501)` -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.G2TailNum

theorem tailReplay09000 :
    walkV 500 9001 state09000 = state09500 := by
  apply replay_with_denominator_suffix (new :=
    tailDenominators09400 ++ tailDenominators09300 ++ tailDenominators09200 ++
      tailDenominators09100 ++ tailDenominators09000)
  · decide +kernel
  · simp only [state09000, state09500, List.append_assoc]

end TernaryGoldbach.MinorArcs.G2TailNum
