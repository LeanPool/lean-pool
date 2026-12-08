/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.DenominatorAppend
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.States003

/-! # Kernel replay of the Möbius tail interval `[6001, 6501)` -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.G2TailNum

theorem tailReplay06000 :
    walkV 500 6001 state06000 = state06500 := by
  apply replay_with_denominator_suffix (new :=
    tailDenominators06400 ++ tailDenominators06300 ++ tailDenominators06200 ++
      tailDenominators06100 ++ tailDenominators06000)
  · decide +kernel
  · simp only [state06000, state06500, List.append_assoc]

end TernaryGoldbach.MinorArcs.G2TailNum
