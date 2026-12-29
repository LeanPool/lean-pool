/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Criterion
public import LeanPool.SunFourSquareCubic.A273568Block28
public import LeanPool.SunFourSquareCubic.A273568Block29
public import LeanPool.SunFourSquareCubic.A273568Block30
public import LeanPool.SunFourSquareCubic.A273568Block31
public import LeanPool.SunFourSquareCubic.A273568Block32
public import LeanPool.SunFourSquareCubic.A273568Block34
public import LeanPool.SunFourSquareCubic.A273568Block36
public import LeanPool.SunFourSquareCubic.A273568Block37
public import LeanPool.SunFourSquareCubic.A273568Block38
public import LeanPool.SunFourSquareCubic.A273568Block39
public import LeanPool.SunFourSquareCubic.A273568Block42
public import LeanPool.SunFourSquareCubic.A273568Block45

/-! # Pass45 -/

@[expose] public section

namespace Sun273568.Batch

/-- The bands45 data for the pass45 construction. -/
noncomputable def bands45 : List Nat := [
  union 28 group28,
  union 29 group29,
  union 30 group30,
  union 31 group31,
  union 32 group32,
  0,
  union 34 group34,
  0,
  union 36 group36,
  union 37 group37,
  union 38 group38,
  union 39 group39,
  0,
  0,
  union 42 group42,
  0,
  0,
  union 45 group45]


theorem pass45 : passes 27 bands45 = true := by decide +kernel

end Sun273568.Batch
