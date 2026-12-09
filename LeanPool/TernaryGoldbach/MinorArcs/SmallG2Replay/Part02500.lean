/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.SmallG2Replay.States004

/-! # Kernel check for the quadratic-form interval `[2500, 2700)` -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.SmallG2

theorem replay2500 :
    walkAState 200 2500 checkpoint2500 = some checkpoint2700 := by
  decide +kernel

end TernaryGoldbach.MinorArcs.SmallG2
