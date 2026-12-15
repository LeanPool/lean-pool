/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.SmallG2Replay.States008

/-! # Kernel check for the quadratic-form interval `[8900, 9100)` -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.SmallG2

theorem replay8900 :
    walkAState 200 8900 checkpoint8900 = some checkpoint9100 := by
  decide +kernel

end TernaryGoldbach.MinorArcs.SmallG2
