/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.SmallG2Replay.States008

/-! # Kernel check for the quadratic-form interval `[9100, 9300)` -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.SmallG2

theorem replay9100 :
    walkAState 200 9100 checkpoint9100 = some checkpoint9300 := by
  decide +kernel

end TernaryGoldbach.MinorArcs.SmallG2
