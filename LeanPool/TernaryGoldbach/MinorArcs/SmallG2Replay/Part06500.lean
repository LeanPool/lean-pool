/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.SmallG2Replay.States007

/-! # Kernel check for the quadratic-form interval `[6500, 6700)` -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.SmallG2

theorem replay6500 :
    walkAState 200 6500 checkpoint6500 = some checkpoint6700 := by
  decide +kernel

end TernaryGoldbach.MinorArcs.SmallG2
