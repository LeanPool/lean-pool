/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29Layers

/-! # Prune29r2x6 -/

@[expose] public section

namespace Sun273568.Prune29


/-- Ordered certificate data `r2x6` for the prune29r2x6 case. -/
def r2x6 : List Cut :=
  [⟨31682, 3, (4, 1, 2), [(5, (0, 1, 2)), (5, (1, 0, 2)), (29, (1, 9, 18)), (29, (1, 27, 13))],
    (1, 1, 1), (1, 1, 1), (1, 0, 0), ((1, -2, -2), (-2, 1, -2), (-2, -2, 1)), [0, 33998, 27473,
    20948]⟩, ⟨31684, 3, (4, 1, 2), [(5, (0, 1, 2)), (5, (1, 0, 2)), (29, (1, 9, 18)), (29, (1, 16,
    27))], (1, 1, 1), (1, 1, 1), (1, 0, 0), ((1, -2, -2), (-2, 1, -2), (-2, -2, 1)), [0, 34002,
    27477, 20952]⟩, ⟨31686, 3, (4, 1, 2), [(5, (0, 1, 2)), (5, (1, 0, 2)), (29, (1, 9, 18)), (29,
    (1, 11, 20))], (1, 1, 1), (1, 1, 1), (1, 0, 0), ((1, -2, -2), (-2, 1, -2), (-2, -2, 1)), [0,
    34078, 27553, 21028]⟩, ⟨31688, 3, (4, 1, 2), [(5, (1, 0, 2)), (5, (0, 1, 2)), (29, (1, 9,
    18)), (29, (1, 27, 13))], (1, 2, 1), (1, 1, 1), (1, 0, 0), ((1, 2, -2), (-2, -1, -2), (-2, 2,
    1)), [0, 33998, 27473, 20948]⟩]
theorem okr2x6 : validRow layer2 layer3 (3,0,1) r2x6 = true := by decide +kernel
end Sun273568.Prune29
