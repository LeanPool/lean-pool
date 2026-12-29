/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568FieldDefs

/-! # Field19 -/

@[expose] public section

namespace Sun273568.Field
/-- The dirs19 data for the field19 construction. -/
def dirs19 : List Vec :=
  [(1, 1, 13), (1, 1, 6), (1, 13, 1), (1, 13, 18), (1, 6, 1), (1, 6, 18), (1, 18, 13), (1, 18,
    6), (1, 3, 3), (1, 3, 16), (1, 16, 3), (1, 16, 16), (1, 7, 8), (1, 8, 12), (1, 11, 7), (1,
    12, 11), (1, 12, 8), (1, 8, 7), (1, 11, 12), (1, 7, 11)]


theorem ok19 : table 19 dirs19 = true := by decide +kernel
end Sun273568.Field
