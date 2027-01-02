/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23Layers

/-! # Prune23r3x10 -/

@[expose] public section

namespace Sun273568.Prune23


/-- Ordered certificate data `r3x10` for the prune23r3x10 case. -/
def r3x10 : List Cut :=
  [⟨21350, 5, (5, 3, 3), [(3, (1, 2, 2)), (3, (1, 2, 1)), (23, (1, 8, 21)), (23, (1, 17, 3))], (0,
    1, 3), (0, 1, 2), (0, 4, 0), ((5, 0, 0), (0, 4, -3), (0, 3, 4)), [3034, 1930, 1102, 550, 274,
    0]⟩]
theorem okr3x10 : validRow layer3 layer4 (5,2,5) r3x10 = true := by decide +kernel
end Sun273568.Prune23
