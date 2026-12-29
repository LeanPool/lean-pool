/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23Layers

/-! # Prune23r3x3 -/

@[expose] public section

namespace Sun273568.Prune23


/-- Ordered certificate data `r3x3` for the prune23r3x3 case. -/
def r3x3 : List Cut := []
theorem okr3x3 : validRow layer3 layer4 (1,2,4) r3x3 = true := by decide +kernel
end Sun273568.Prune23
