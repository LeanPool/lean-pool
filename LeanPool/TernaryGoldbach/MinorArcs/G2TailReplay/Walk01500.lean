/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.DenominatorAppend
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.States000
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.States001

/-! # Kernel replay of the Möbius tail interval `[1501, 2001)` -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.G2TailNum

theorem tailReplay01500 :
    walkV 500 1501 state01500 = state02000 := by
  apply replay_with_denominator_suffix (new :=
    tailDenominators01900 ++ tailDenominators01800 ++ tailDenominators01700 ++
      tailDenominators01600 ++ tailDenominators01500)
  · decide +kernel
  · simp only [state01500, state02000, List.append_assoc]

end TernaryGoldbach.MinorArcs.G2TailNum
