/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PruneLayers

/-! # Pruner1x5 -/

@[expose] public section

namespace Sun273568.Prune17


/-- Ordered certificate data `r1x5` for the pruner1x5 case. -/
def r1x5 : List Cut :=
  [⟨525, 3, (3, 0, 1), [(5, (1, 0, 3)), (5, (1, 3, 0)), (17, (1, 12, 5)), (17, (1, 16, 7))], (1,
    2, 1), (1, 1, 2), (2, 0, 0), ((-1, -2, 2), (2, -2, -1), (-2, -1, -2)), [13687, 0, 6802,
    4507]⟩, ⟨2657, 3, (3, 0, 1), [(5, (1, 0, 3)), (5, (1, 3, 0)), (17, (1, 12, 5)), (17, (1, 16,
    7))], (1, 1, 2), (1, 1, 2), (2, 0, 0), ((-1, 2, -2), (2, -1, -2), (-2, -2, -1)), [13687, 0,
    6802, 4507]⟩]
theorem okr1x5 : validRow layer1 layer2 (2,5,5) r1x5 = true := by decide +kernel
end Sun273568.Prune17
