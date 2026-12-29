/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Criterion
public import LeanPool.SunFourSquareCubic.A273568Block23
public import LeanPool.SunFourSquareCubic.A273568Block24
public import LeanPool.SunFourSquareCubic.A273568Block25
public import LeanPool.SunFourSquareCubic.A273568Block26
public import LeanPool.SunFourSquareCubic.A273568Block27

/-! # Pass27 -/

@[expose] public section

namespace Sun273568.Batch

/-- The bands27 data for the pass27 construction. -/
noncomputable def bands27 : List Nat := [
  0,
  union 23 group23,
  union 24 group24,
  union 25 group25,
  union 26 group26,
  union 27 group27]


theorem pass27 : passes 21 bands27 = true := by decide +kernel

end Sun273568.Batch
