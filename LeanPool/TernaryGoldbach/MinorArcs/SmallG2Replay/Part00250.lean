/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.SmallG2Replay.States001

/-! # Kernel check for the quadratic-form interval `[250, 275)` -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.SmallG2

theorem replay250 :
    walkAState 25 250 checkpoint250 = some checkpoint275 := by
  decide +kernel

end TernaryGoldbach.MinorArcs.SmallG2
