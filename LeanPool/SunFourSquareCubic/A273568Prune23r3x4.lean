/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23Layers

/-! # Prune23r3x4 -/

@[expose] public section

namespace Sun273568.Prune23


/-- Ordered certificate data `r3x4` for the prune23r3x4 case. -/
def r3x4 : List Cut :=
  [⟨10073, 3, (1, 2, 4), [(5, (1, 2, 0)), (5, (1, 0, 2)), (23, (1, 8, 2)), (23, (1, 20, 17))], (1,
    1, 2), (1, 1, 2), (2, 0, 0), ((-1, 2, -2), (2, -1, -2), (-2, -2, -1)), [22217, 0, 9797,
    5657]⟩]
theorem okr3x4 : validRow layer3 layer4 (2,1,4) r3x4 = true := by decide +kernel
end Sun273568.Prune23
