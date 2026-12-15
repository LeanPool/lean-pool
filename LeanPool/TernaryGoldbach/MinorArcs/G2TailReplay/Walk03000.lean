/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.DenominatorAppend
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.States001

/-! # Kernel replay of the Möbius tail interval `[3001, 3501)` -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.G2TailNum

theorem tailReplay03000 :
    walkV 500 3001 state03000 = state03500 := by
  apply replay_with_denominator_suffix (new :=
    tailDenominators03400 ++ tailDenominators03300 ++ tailDenominators03200 ++
      tailDenominators03100 ++ tailDenominators03000)
  · decide +kernel
  · simp only [state03000, state03500, List.append_assoc]

end TernaryGoldbach.MinorArcs.G2TailNum
