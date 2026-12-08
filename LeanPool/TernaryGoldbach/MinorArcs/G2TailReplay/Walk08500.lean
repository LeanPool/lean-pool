/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.DenominatorAppend
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.States004

/-! # Kernel replay of the Möbius tail interval `[8501, 9001)` -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.G2TailNum

theorem tailReplay08500 :
    walkV 500 8501 state08500 = state09000 := by
  apply replay_with_denominator_suffix (new :=
    tailDenominators08900 ++ tailDenominators08800 ++ tailDenominators08700 ++
      tailDenominators08600 ++ tailDenominators08500)
  · decide +kernel
  · simp only [state08500, state09000, List.append_assoc]

end TernaryGoldbach.MinorArcs.G2TailNum
