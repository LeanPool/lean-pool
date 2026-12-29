/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29Layers

/-! # Prune29r2x2 -/

@[expose] public section

namespace Sun273568.Prune29


/-- Ordered certificate data `r2x2` for the prune29r2x2 case. -/
def r2x2 : List Cut :=
  [⟨5253, 3, (2, 1, 4), [(5, (1, 0, 2)), (5, (0, 1, 2)), (29, (1, 18, 20)), (29, (1, 8, 15))], (1,
    2, 1), (1, 1, 1), (1, 0, 0), ((1, 2, -2), (-2, -1, -2), (-2, 2, 1)), [0, 34241, 27716,
    21191]⟩, ⟨37868, 3, (2, 1, 4), [(5, (0, 1, 2)), (5, (1, 0, 2)), (29, (1, 8, 15)), (29, (1, 18,
    20))], (1, 1, 1), (1, 1, 1), (1, 0, 0), ((1, -2, -2), (-2, 1, -2), (-2, -2, 1)), [0, 34241,
    27716, 21191]⟩]
theorem okr2x2 : validRow layer2 layer3 (1,0,3) r2x2 = true := by decide +kernel
end Sun273568.Prune29
