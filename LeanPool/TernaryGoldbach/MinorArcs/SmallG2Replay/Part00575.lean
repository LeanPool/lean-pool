/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.SmallG2Replay.States002
public import LeanPool.TernaryGoldbach.MinorArcs.SmallG2Replay.States003

/-! # Kernel check for the quadratic-form interval `[575, 600)` -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.SmallG2

theorem replay575 :
    walkAState 25 575 checkpoint575 = some checkpoint600 := by
  decide +kernel

end TernaryGoldbach.MinorArcs.SmallG2
