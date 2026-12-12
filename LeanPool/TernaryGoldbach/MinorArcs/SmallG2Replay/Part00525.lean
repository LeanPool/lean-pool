/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.SmallG2Replay.States002

/-! # Kernel check for the quadratic-form interval `[525, 550)` -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.SmallG2

theorem replay525 :
    walkAState 25 525 checkpoint525 = some checkpoint550 := by
  decide +kernel

end TernaryGoldbach.MinorArcs.SmallG2
