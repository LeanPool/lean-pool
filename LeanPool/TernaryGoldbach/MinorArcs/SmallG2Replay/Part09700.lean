/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.SmallG2Replay.States009

/-! # Kernel check for the quadratic-form interval `[9700, 9900)` -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.SmallG2

theorem replay9700 :
    walkAState 200 9700 checkpoint9700 = some checkpoint9900 := by
  decide +kernel

end TernaryGoldbach.MinorArcs.SmallG2
