/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23Layers

/-! # Prune23r2x3 -/

@[expose] public section

namespace Sun273568.Prune23


/-- Ordered certificate data `r2x3` for the prune23r2x3 case. -/
def r2x3 : List Cut :=
  [⟨22217, 5, (4, 1, 2), [(3, (1, 2, 1)), (3, (1, 1, 2)), (23, (1, 8, 2)), (23, (1, 21, 15))], (1,
    0, 2), (1, 3, 0), (2, 0, 0), ((3, 0, -4), (4, 0, 3), (0, 5, 0)), [0, 12335, 12059, 11783,
    11507, 11231]⟩]
theorem okr2x3 : validRow layer2 layer3 (1,2,4) r2x3 = true := by decide +kernel
end Sun273568.Prune23
