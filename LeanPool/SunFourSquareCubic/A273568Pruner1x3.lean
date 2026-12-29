/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PruneLayers

/-! # Pruner1x3 -/

@[expose] public section

namespace Sun273568.Prune17


/-- Ordered certificate data `r1x3` for the pruner1x3 case. -/
def r1x3 : List Cut :=
  [⟨1091, 3, (1, 2, 4), [(5, (0, 1, 3)), (5, (1, 0, 3)), (17, (1, 13, 0)), (17, (1, 10, 1))], (1,
    2, 1), (1, 2, 1), (2, 0, 0), ((-1, -2, 2), (-2, 2, 1), (2, 1, 2)), [10396, 5806, 0, 1216]⟩,
    ⟨2953, 3, (2, 1, 4), [(5, (0, 1, 2)), (5, (1, 3, 0)), (17, (1, 13, 0)), (17, (1, 16, 7))], (1,
    1, 2), (1, 1, 2), (2, 0, 0), ((-1, 2, -2), (2, -1, -2), (-2, -2, -1)), [13145, 0, 6260,
    3965]⟩, ⟨8498, 3, (0, 1, 3), [(5, (0, 1, 2)), (5, (1, 2, 0)), (17, (1, 12, 12)), (17, (0, 1,
    4))], (1, 1, 1), (1, 2, 2), (2, 0, 0), ((-1, 2, 2), (-2, 1, -2), (-2, -2, 1)), [7116, 2526,
    231, 0]⟩, ⟨12024, 3, (2, 1, 4), [(5, (0, 1, 2)), (5, (1, 0, 2)), (17, (1, 0, 4)), (17, (1, 5,
    12))], (1, 1, 2), (1, 1, 2), (2, 0, 0), ((-1, 2, -2), (2, -1, -2), (-2, -2, -1)), [12050, 0,
    5165, 2870]⟩]
theorem okr1x3 : validRow layer1 layer2 (1,2,4) r1x3 = true := by decide +kernel
end Sun273568.Prune17
