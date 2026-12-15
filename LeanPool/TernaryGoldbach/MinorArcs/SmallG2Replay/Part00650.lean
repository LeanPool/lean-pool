/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.SmallG2Replay.States003

/-! # Kernel check for the quadratic-form interval `[650, 675)` -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.SmallG2

theorem replay650 :
    walkAState 25 650 checkpoint650 = some checkpoint675 := by
  decide +kernel

end TernaryGoldbach.MinorArcs.SmallG2
