/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.DenominatorAppend
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.States004

/-! # Kernel replay of the Möbius tail interval `[8001, 8501)` -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.G2TailNum

theorem tailReplay08000 :
    walkV 500 8001 state08000 = state08500 := by
  apply replay_with_denominator_suffix (new :=
    tailDenominators08400 ++ tailDenominators08300 ++ tailDenominators08200 ++
      tailDenominators08100 ++ tailDenominators08000)
  · decide +kernel
  · simp only [state08000, state08500, List.append_assoc]

end TernaryGoldbach.MinorArcs.G2TailNum
