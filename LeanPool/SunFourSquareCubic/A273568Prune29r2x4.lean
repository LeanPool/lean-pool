/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune29Layers

/-! # Prune29r2x4 -/

@[expose] public section

namespace Sun273568.Prune29


/-- Ordered certificate data `r2x4` for the prune29r2x4 case. -/
def r2x4 : List Cut :=
  [⟨25101, 3, (1, 0, 3), [(5, (0, 1, 3)), (5, (1, 0, 2)), (29, (1, 13, 2)), (29, (1, 20, 11))],
    (1, 1, 1), (1, 2, 1), (1, 0, 0), ((1, -2, -2), (2, -1, 2), (-2, -2, 1)), [27950, 14900, 0,
    1850]⟩]
theorem okr2x4 : validRow layer2 layer3 (2,1,4) r2x4 = true := by decide +kernel
end Sun273568.Prune29
