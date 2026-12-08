/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.DenominatorAppend
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.States002

/-! # Kernel replay of the Möbius tail interval `[5001, 5501)` -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.G2TailNum

theorem tailReplay05000 :
    walkV 500 5001 state05000 = state05500 := by
  apply replay_with_denominator_suffix (new :=
    tailDenominators05400 ++ tailDenominators05300 ++ tailDenominators05200 ++
      tailDenominators05100 ++ tailDenominators05000)
  · decide +kernel
  · simp only [state05000, state05500, List.append_assoc]

end TernaryGoldbach.MinorArcs.G2TailNum
