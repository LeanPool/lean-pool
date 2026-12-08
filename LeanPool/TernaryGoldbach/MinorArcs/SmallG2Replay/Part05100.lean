/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
module

public import LeanPool.TernaryGoldbach.MinorArcs.SmallG2Replay.States006

/-! # Kernel check for the quadratic-form interval `[5100, 5300)` -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.SmallG2

theorem replay5100 :
    walkAState 200 5100 checkpoint5100 = some checkpoint5300 := by
  decide +kernel

end TernaryGoldbach.MinorArcs.SmallG2
