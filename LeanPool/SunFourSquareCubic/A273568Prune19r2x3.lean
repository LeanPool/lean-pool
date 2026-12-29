/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune19Layers

/-! # Prune19r2x3 -/

@[expose] public section

namespace Sun273568.Prune19


/-- Ordered certificate data `r2x3` for the prune19r2x3 case. -/
def r2x3 : List Cut :=
  [⟨11374, 3, (0, 1, 3), [(5, (0, 1, 2)), (5, (0, 1, 3)), (19, (1, 18, 6)), (19, (1, 3, 3))], (1,
    1, 1), (1, 2, 2), (2, 0, 0), ((-1, 2, 2), (-2, 1, -2), (-2, -2, 1)), [8627, 2927, 77, 0]⟩]
theorem okr2x3 : validRow layer2 layer3 (1,2,4) r2x3 = true := by decide +kernel
end Sun273568.Prune19
