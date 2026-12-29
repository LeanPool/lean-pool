/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29Layers

/-! # Prune29r2x9 -/

@[expose] public section

namespace Sun273568.Prune29


/-- Ordered certificate data `r2x9` for the prune29r2x9 case. -/
def r2x9 : List Cut :=
  [⟨9761, 3, (4, 1, 2), [(5, (1, 0, 3)), (5, (1, 2, 0)), (29, (1, 13, 27)), (29, (1, 16, 27))],
    (1, 2, 2), (1, 2, 2), (2, 0, 0), ((-1, -2, -2), (-2, 2, -1), (-2, -1, 2)), [23074, 10024,
    3499, 0]⟩, ⟨20950, 3, (3, 0, 1), [(5, (1, 3, 0)), (5, (1, 2, 0)), (29, (1, 0, 17)), (29, (1,
    9, 18))], (1, 1, 1), (1, 2, 1), (1, 0, 0), ((1, -2, -2), (2, -1, 2), (-2, -2, 1)), [31683,
    18633, 0, 5583]⟩, ⟨20997, 3, (4, 1, 2), [(5, (0, 1, 2)), (5, (1, 0, 2)), (29, (1, 12, 0)),
    (29, (1, 9, 18))], (1, 2, 2), (1, 2, 2), (2, 0, 0), ((-1, -2, -2), (-2, 2, -1), (-2, -1, 2)),
    [21298, 8248, 1723, 0]⟩]
theorem okr2x9 : validRow layer2 layer3 (4,1,2) r2x9 = true := by decide +kernel
end Sun273568.Prune29
