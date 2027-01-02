/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune19Layers

/-! # Prune19r2x2 -/

@[expose] public section

namespace Sun273568.Prune19


/-- Ordered certificate data `r2x2` for the prune19r2x2 case. -/
def r2x2 : List Cut :=
  [⟨13798, 3, (2, 1, 4), [(5, (0, 1, 2)), (5, (1, 0, 2)), (19, (1, 13, 1)), (19, (1, 12, 11))],
    (1, 1, 1), (1, 1, 1), (1, 0, 0), ((1, -2, -2), (-2, 1, -2), (-2, -2, 1)), [0, 14960, 12110,
    9260]⟩, ⟨13829, 3, (2, 1, 4), [(5, (0, 1, 2)), (5, (1, 0, 2)), (19, (1, 6, 1)), (19, (1, 12,
    11))], (1, 1, 1), (1, 1, 1), (1, 0, 0), ((1, -2, -2), (-2, 1, -2), (-2, -2, 1)), [0, 14929,
    12079, 9229]⟩, ⟨13866, 3, (2, 1, 4), [(5, (0, 1, 2)), (5, (1, 0, 2)), (19, (1, 1, 6)), (19,
    (1, 13, 1))], (1, 1, 1), (1, 1, 1), (1, 0, 0), ((1, -2, -2), (-2, 1, -2), (-2, -2, 1)), [0,
    14990, 12140, 9290]⟩, ⟨13868, 3, (2, 1, 4), [(5, (0, 1, 2)), (5, (1, 0, 2)), (19, (1, 1, 6)),
    (19, (1, 6, 1))], (1, 1, 1), (1, 1, 1), (1, 0, 0), ((1, -2, -2), (-2, 1, -2), (-2, -2, 1)),
    [0, 14988, 12138, 9288]⟩]
theorem okr2x2 : validRow layer2 layer3 (1,0,3) r2x2 = true := by decide +kernel
end Sun273568.Prune19
