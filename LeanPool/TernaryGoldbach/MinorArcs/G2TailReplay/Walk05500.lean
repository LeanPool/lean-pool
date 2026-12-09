/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.DenominatorAppend
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.States002
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.States003

/-! # Kernel replay of the Möbius tail interval `[5501, 6001)` -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.G2TailNum

theorem tailReplay05500 :
    walkV 500 5501 state05500 = state06000 := by
  apply replay_with_denominator_suffix (new :=
    tailDenominators05900 ++ tailDenominators05800 ++ tailDenominators05700 ++
      tailDenominators05600 ++ tailDenominators05500)
  · decide +kernel
  · simp only [state05500, state06000, List.append_assoc]

end TernaryGoldbach.MinorArcs.G2TailNum
