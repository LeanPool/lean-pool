/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.SmallG2Replay.States003
public import LeanPool.TernaryGoldbach.MinorArcs.SmallG2Replay.States004

/-! # Kernel check for the quadratic-form interval `[1300, 1500)` -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.SmallG2

theorem replay1300 :
    walkAState 200 1300 checkpoint1300 = some checkpoint1500 := by
  decide +kernel

end TernaryGoldbach.MinorArcs.SmallG2
