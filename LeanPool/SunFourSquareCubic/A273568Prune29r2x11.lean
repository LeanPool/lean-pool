/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29Layers

/-! # Prune29r2x11 -/

@[expose] public section

namespace Sun273568.Prune29


/-- Ordered certificate data `r2x11` for the prune29r2x11 case. -/
def r2x11 : List Cut := []
theorem okr2x11 : validRow layer2 layer3 (5,3,3) r2x11 = true := by decide +kernel
end Sun273568.Prune29
