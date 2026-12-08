/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.DenominatorAppend
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.States005

/-! # Kernel replay of the Möbius tail interval `[11001, 11501)` -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.G2TailNum

theorem tailReplay11000 :
    walkV 500 11001 state11000 = state11500 := by
  apply replay_with_denominator_suffix (new :=
    [])
  · decide +kernel
  · simp only [state11000, state11500, List.nil_append]

end TernaryGoldbach.MinorArcs.G2TailNum
