/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.SmallG2Replay.States007

/-! # Kernel check for the quadratic-form interval `[7300, 7500)` -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.SmallG2

theorem replay7300 :
    walkAState 200 7300 checkpoint7300 = some checkpoint7500 := by
  decide +kernel

end TernaryGoldbach.MinorArcs.SmallG2
