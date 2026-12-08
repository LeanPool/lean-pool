/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.SmallG2Replay.States005

/-! # Kernel check for the quadratic-form interval `[3900, 4100)` -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.SmallG2

theorem replay3900 :
    walkAState 200 3900 checkpoint3900 = some checkpoint4100 := by
  decide +kernel

end TernaryGoldbach.MinorArcs.SmallG2
