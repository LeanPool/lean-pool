/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23Layers

/-! # Prune23r2x2 -/

@[expose] public section

namespace Sun273568.Prune23


/-- Ordered certificate data `r2x2` for the prune23r2x2 case. -/
def r2x2 : List Cut := []
theorem okr2x2 : validRow layer2 layer3 (1,0,3) r2x2 = true := by decide +kernel
end Sun273568.Prune23
