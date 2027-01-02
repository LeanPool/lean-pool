/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23Layers

/-! # Prune23r2x5 -/

@[expose] public section

namespace Sun273568.Prune23


/-- Ordered certificate data `r2x5` for the prune23r2x5 case. -/
def r2x5 : List Cut :=
  [⟨19319, 3, (3, 0, 1), [(5, (0, 1, 3)), (5, (1, 0, 3)), (23, (1, 17, 20)), (23, (1, 21, 15))],
    (1, 2, 1), (1, 1, 2), (2, 0, 0), ((-1, -2, 2), (2, -2, -1), (-2, -1, -2)), [22825, 0, 10405,
    6265]⟩, ⟨24020, 3, (3, 0, 1), [(5, (0, 1, 3)), (5, (1, 0, 3)), (23, (1, 21, 15)), (23, (1, 17,
    20))], (1, 1, 2), (1, 1, 2), (2, 0, 0), ((-1, 2, -2), (2, -1, -2), (-2, -2, -1)), [22825, 0,
    10405, 6265]⟩]
theorem okr2x5 : validRow layer2 layer3 (2,5,5) r2x5 = true := by decide +kernel
end Sun273568.Prune23
