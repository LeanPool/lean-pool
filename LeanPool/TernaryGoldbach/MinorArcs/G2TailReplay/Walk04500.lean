/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.DenominatorAppend
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.States002

/-! # Kernel replay of the Möbius tail interval `[4501, 5001)` -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.G2TailNum

theorem tailReplay04500 :
    walkV 500 4501 state04500 = state05000 := by
  apply replay_with_denominator_suffix (new :=
    tailDenominators04900 ++ tailDenominators04800 ++ tailDenominators04700 ++
      tailDenominators04600 ++ tailDenominators04500)
  · decide +kernel
  · simp only [state04500, state05000, List.append_assoc]

end TernaryGoldbach.MinorArcs.G2TailNum
