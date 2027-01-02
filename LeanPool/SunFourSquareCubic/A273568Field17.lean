/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568FieldDefs

/-! # Field17 -/

@[expose] public section

namespace Sun273568.Field
/-- The dirs17 data for the field17 construction. -/
def dirs17 : List Vec :=
  [(1, 13, 0), (1, 0, 13), (1, 0, 4), (1, 4, 0), (1, 12, 12), (1, 12, 5), (1, 5, 12), (1, 5, 5),
    (1, 10, 1), (1, 10, 16), (1, 1, 10), (1, 1, 7), (1, 16, 10), (1, 16, 7), (1, 7, 1), (1, 7,
    16), (0, 1, 13), (0, 1, 4)]


theorem ok17 : table 17 dirs17 = true := by decide +kernel
end Sun273568.Field
