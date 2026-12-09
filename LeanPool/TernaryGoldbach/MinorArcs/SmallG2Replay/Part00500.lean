/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.SmallG2Replay.States002

/-! # Kernel check for the quadratic-form interval `[500, 525)` -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.SmallG2

theorem replay500 :
    walkAState 25 500 checkpoint500 = some checkpoint525 := by
  decide +kernel

end TernaryGoldbach.MinorArcs.SmallG2
