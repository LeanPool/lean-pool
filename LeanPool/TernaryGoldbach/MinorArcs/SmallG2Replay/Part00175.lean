/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.SmallG2Replay.States000
public import LeanPool.TernaryGoldbach.MinorArcs.SmallG2Replay.States001

/-! # Kernel check for the quadratic-form interval `[175, 200)` -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.SmallG2

theorem replay175 :
    walkAState 25 175 checkpoint175 = some checkpoint200 := by
  decide +kernel

end TernaryGoldbach.MinorArcs.SmallG2
