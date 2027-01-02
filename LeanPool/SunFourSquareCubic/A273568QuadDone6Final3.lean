/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadFinalRows
public import LeanPool.SunFourSquareCubic.A273568QuadTarget
public import LeanPool.SunFourSquareCubic.A273568QuadLayers6
public import LeanPool.SunFourSquareCubic.A273568QuadDone6Kept

/-! # Terminal pruning row certificates -/

@[expose] public section

namespace Sun273568.Quad.Prune6
open Sun273568.Quad Sun273568.Quad.Lite Sun273568.Mark Sun273568.Field

theorem final_x9 : checkFinalRow set6 29 dirs19 dirs29 L6 quadDone6KeptAll 9 = true := by
  decide +kernel

theorem final_x10 : checkFinalRow set6 29 dirs19 dirs29 L6 quadDone6KeptAll 10 = true := by
  decide +kernel

theorem final_x11 : checkFinalRow set6 29 dirs19 dirs29 L6 quadDone6KeptAll 11 = true := by
  decide +kernel

end Sun273568.Quad.Prune6
