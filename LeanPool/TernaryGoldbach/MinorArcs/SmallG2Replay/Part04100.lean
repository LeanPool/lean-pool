/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.SmallG2Replay.States005

/-! # Kernel check for the quadratic-form interval `[4100, 4300)` -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.SmallG2

theorem replay4100 :
    walkAState 200 4100 checkpoint4100 = some checkpoint4300 := by
  decide +kernel

end TernaryGoldbach.MinorArcs.SmallG2
