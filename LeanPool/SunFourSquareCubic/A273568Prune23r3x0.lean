/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23Layers

/-! # Prune23r3x0 -/

@[expose] public section

namespace Sun273568.Prune23


/-- Ordered certificate data `r3x0` for the prune23r3x0 case. -/
def r3x0 : List Cut :=
  [⟨3908, 3, (1, 2, 4), [(5, (1, 0, 2)), (5, (1, 2, 0)), (23, (1, 8, 2)), (23, (1, 20, 17))], (1,
    2, 2), (1, 1, 1), (2, 0, 0), ((-1, -2, -2), (2, 1, -2), (2, -2, 1)), [0, 22217, 18077,
    13937]⟩, ⟨22145, 3, (1, 2, 4), [(5, (1, 2, 0)), (5, (1, 0, 2)), (23, (1, 20, 17)), (23, (1, 8,
    2))], (1, 1, 1), (1, 1, 1), (1, 0, 0), ((1, -2, -2), (-2, 1, -2), (-2, -2, 1)), [0, 22217,
    18077, 13937]⟩]
theorem okr3x0 : validRow layer3 layer4 (0,1,3) r3x0 = true := by decide +kernel
end Sun273568.Prune23
