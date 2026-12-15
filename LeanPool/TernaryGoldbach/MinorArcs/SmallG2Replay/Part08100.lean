/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.SmallG2Replay.States008

/-! # Kernel check for the quadratic-form interval `[8100, 8300)` -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.SmallG2

theorem replay8100 :
    walkAState 200 8100 checkpoint8100 = some checkpoint8300 := by
  decide +kernel

end TernaryGoldbach.MinorArcs.SmallG2
