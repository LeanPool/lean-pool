/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568FieldDefs

/-! # Field3 -/

@[expose] public section

namespace Sun273568.Field
/-- The dirs3 data for the field3 construction. -/
def dirs3 : List Vec := [(1,1,1),(1,1,2),(1,2,1),(1,2,2)]


theorem ok3 : table 3 dirs3 = true := by decide +kernel
end Sun273568.Field
