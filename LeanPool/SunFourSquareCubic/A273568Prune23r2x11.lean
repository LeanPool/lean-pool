/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23Layers

/-! # Prune23r2x11 -/

@[expose] public section

namespace Sun273568.Prune23


/-- Ordered certificate data `r2x11` for the prune23r2x11 case. -/
def r2x11 : List Cut :=
  [⟨1930, 5, (1, 0, 3), [(3, (1, 1, 1)), (3, (1, 2, 2)), (23, (1, 21, 15)), (23, (1, 15, 21))],
    (1, 0, 3), (1, 3, 0), (2, 0, 0), ((3, 0, 4), (4, 0, -3), (0, 5, 0)), [0, 16480, 16204, 15928,
    15652, 15376]⟩, ⟨7177, 5, (1, 0, 3), [(3, (1, 1, 1)), (3, (1, 2, 2)), (23, (1, 21, 15)), (23,
    (1, 15, 21))], (1, 3, 0), (1, 3, 0), (2, 0, 0), ((3, 4, 0), (4, -3, 0), (0, 0, 5)), [0, 16480,
    16204, 15928, 15652, 15376]⟩]
theorem okr2x11 : validRow layer2 layer3 (5,3,3) r2x11 = true := by decide +kernel
end Sun273568.Prune23
