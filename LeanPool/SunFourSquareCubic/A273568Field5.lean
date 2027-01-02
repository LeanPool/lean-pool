/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568FieldDefs

/-! # Field5 -/

@[expose] public section

namespace Sun273568.Field
/-- The dirs5 data for the field5 construction. -/
def dirs5 : List Vec := [(1,3,0),(1,0,3),(1,0,2),(1,2,0),(0,1,3),(0,1,2)]


theorem ok5 : table 5 dirs5 = true := by decide +kernel
end Sun273568.Field
