/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568FieldDefs

/-! # Field23 -/

@[expose] public section

namespace Sun273568.Field
/-- The dirs23 data for the field23 construction. -/
def dirs23 : List Vec :=
  [(1, 8, 21), (1, 3, 6), (1, 17, 3), (1, 21, 15), (1, 2, 8), (1, 6, 20), (1, 20, 17), (1, 15,
    2), (1, 11, 19), (1, 19, 12), (1, 4, 11), (1, 12, 4), (1, 4, 12), (1, 12, 19), (1, 11, 4),
    (1, 19, 11), (1, 20, 6), (1, 15, 21), (1, 2, 15), (1, 6, 3), (1, 17, 20), (1, 21, 8), (1, 8,
    2), (1, 3, 17)]


theorem ok23 : table 23 dirs23 = true := by decide +kernel
end Sun273568.Field
