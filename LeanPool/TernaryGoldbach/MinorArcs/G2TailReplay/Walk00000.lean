/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.DenominatorAppend
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.States000

/-! # Kernel replay of the Möbius tail interval `[1, 501)` -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.G2TailNum

theorem tailReplay00000 :
    walkV 500 1 state00000 = state00500 := by
  apply replay_with_denominator_suffix (new :=
    tailDenominators00400 ++ tailDenominators00300 ++ tailDenominators00200 ++
      tailDenominators00100 ++ tailDenominators00000)
  · decide +kernel
  · simp only [state00000, state00500, List.append_nil]

end TernaryGoldbach.MinorArcs.G2TailNum
