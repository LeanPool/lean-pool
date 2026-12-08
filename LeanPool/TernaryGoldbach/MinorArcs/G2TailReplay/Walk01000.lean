/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.DenominatorAppend
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.States000

/-! # Kernel replay of the Möbius tail interval `[1001, 1501)` -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.G2TailNum

theorem tailReplay01000 :
    walkV 500 1001 state01000 = state01500 := by
  apply replay_with_denominator_suffix (new :=
    tailDenominators01400 ++ tailDenominators01300 ++ tailDenominators01200 ++
      tailDenominators01100 ++ tailDenominators01000)
  · decide +kernel
  · simp only [state01000, state01500, List.append_assoc]

end TernaryGoldbach.MinorArcs.G2TailNum
