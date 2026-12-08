/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.SmallG2Replay.States007

/-! # Kernel check for the quadratic-form interval `[7100, 7300)` -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.SmallG2

theorem replay7100 :
    walkAState 200 7100 checkpoint7100 = some checkpoint7300 := by
  decide +kernel

end TernaryGoldbach.MinorArcs.SmallG2
