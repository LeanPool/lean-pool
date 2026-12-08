/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.DenominatorAppend
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.States001
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.States002

/-! # Kernel replay of the Möbius tail interval `[3501, 4001)` -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.G2TailNum

theorem tailReplay03500 :
    walkV 500 3501 state03500 = state04000 := by
  apply replay_with_denominator_suffix (new :=
    tailDenominators03900 ++ tailDenominators03800 ++ tailDenominators03700 ++
      tailDenominators03600 ++ tailDenominators03500)
  · decide +kernel
  · simp only [state03500, state04000, List.append_assoc]

end TernaryGoldbach.MinorArcs.G2TailNum
