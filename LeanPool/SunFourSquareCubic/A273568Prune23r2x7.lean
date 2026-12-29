/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23Layers

/-! # Prune23r2x7 -/

@[expose] public section

namespace Sun273568.Prune23


/-- Ordered certificate data `r2x7` for the prune23r2x7 case. -/
def r2x7 : List Cut :=
  [⟨17605, 3, (4, 1, 2), [(5, (1, 3, 0)), (5, (1, 0, 3)), (23, (1, 8, 2)), (23, (1, 21, 15))], (1,
    2, 1), (1, 2, 1), (2, 0, 0), ((-1, -2, 2), (-2, -1, -2), (2, -2, -1)), [20615, 12335, 0,
    4055]⟩]
theorem okr2x7 : validRow layer2 layer3 (3,3,5) r2x7 = true := by decide +kernel
end Sun273568.Prune23
