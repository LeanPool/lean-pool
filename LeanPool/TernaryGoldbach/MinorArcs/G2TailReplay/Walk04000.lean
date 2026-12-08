/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.DenominatorAppend
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.States002

/-! # Kernel replay of the Möbius tail interval `[4001, 4501)` -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.G2TailNum

theorem tailReplay04000 :
    walkV 500 4001 state04000 = state04500 := by
  apply replay_with_denominator_suffix (new :=
    tailDenominators04400 ++ tailDenominators04300 ++ tailDenominators04200 ++
      tailDenominators04100 ++ tailDenominators04000)
  · decide +kernel
  · simp only [state04000, state04500, List.append_assoc]

end TernaryGoldbach.MinorArcs.G2TailNum
