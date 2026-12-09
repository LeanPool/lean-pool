/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.DenominatorAppend
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.States000

/-! # Kernel replay of the Möbius tail interval `[501, 1001)` -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.G2TailNum

theorem tailReplay00500 :
    walkV 500 501 state00500 = state01000 := by
  apply replay_with_denominator_suffix (new :=
    tailDenominators00900 ++ tailDenominators00800 ++ tailDenominators00700 ++
      tailDenominators00600 ++ tailDenominators00500)
  · decide +kernel
  · simp only [state00500, state01000, List.append_assoc]

end TernaryGoldbach.MinorArcs.G2TailNum
