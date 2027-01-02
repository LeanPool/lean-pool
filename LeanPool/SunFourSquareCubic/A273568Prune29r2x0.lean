/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29Layers

/-! # Prune29r2x0 -/

@[expose] public section

namespace Sun273568.Prune29


/-- Ordered certificate data `r2x0` for the prune29r2x0 case. -/
def r2x0 : List Cut := []
theorem okr2x0 : validRow layer2 layer3 (0,1,3) r2x0 = true := by decide +kernel
end Sun273568.Prune29
