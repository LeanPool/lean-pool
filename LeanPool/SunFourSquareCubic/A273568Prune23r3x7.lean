/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23Layers

/-! # Prune23r3x7 -/

@[expose] public section

namespace Sun273568.Prune23


/-- Ordered certificate data `r3x7` for the prune23r3x7 case. -/
def r3x7 : List Cut :=
  [⟨24285, 3, (3, 3, 5), [(5, (0, 1, 2)), (5, (1, 0, 2)), (23, (1, 20, 6)), (23, (1, 17, 3))], (1,
    1, 1), (1, 1, 1), (1, 0, 0), ((1, -2, -2), (-2, 1, -2), (-2, -2, 1)), [0, 21745, 17605,
    13465]⟩]
theorem okr3x7 : validRow layer3 layer4 (3,3,5) r3x7 = true := by decide +kernel
end Sun273568.Prune23
