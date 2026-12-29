/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune19Layers

/-! # Prune19r2x9 -/

@[expose] public section

namespace Sun273568.Prune19


/-- Ordered certificate data `r2x9` for the prune19r2x9 case. -/
def r2x9 : List Cut :=
  [⟨4818, 3, (2, 1, 4), [(5, (0, 1, 2)), (5, (1, 0, 2)), (19, (1, 7, 8)), (19, (1, 1, 13))], (1,
    1, 2), (1, 2, 2), (1, 0, 0), ((1, -2, 2), (2, -1, -2), (2, 2, 1)), [9298, 3598, 748, 0]⟩,
    ⟨9244, 3, (4, 1, 2), [(5, (0, 1, 2)), (5, (1, 0, 2)), (19, (1, 18, 6)), (19, (1, 3, 16))], (1,
    2, 2), (1, 2, 2), (2, 0, 0), ((-1, -2, -2), (-2, 2, -1), (-2, -1, 2)), [9196, 3496, 646, 0]⟩,
    ⟨9285, 3, (4, 1, 2), [(5, (0, 1, 2)), (5, (1, 0, 2)), (19, (1, 8, 7)), (19, (1, 13, 18))], (1,
    2, 2), (1, 2, 2), (2, 0, 0), ((-1, -2, -2), (-2, 2, -1), (-2, -1, 2)), [9242, 3542, 692, 0]⟩]
theorem okr2x9 : validRow layer2 layer3 (4,1,2) r2x9 = true := by decide +kernel
end Sun273568.Prune19
