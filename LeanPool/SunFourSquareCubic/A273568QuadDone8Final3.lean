/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadFinalRows
public import LeanPool.SunFourSquareCubic.A273568QuadTarget
public import LeanPool.SunFourSquareCubic.A273568QuadLayers8
public import LeanPool.SunFourSquareCubic.A273568QuadDone8Kept

/-! # Terminal pruning row certificates -/

@[expose] public section

namespace Sun273568.Quad.Prune8
open Sun273568.Quad Sun273568.Quad.Lite Sun273568.Mark Sun273568.Field

theorem final_x9 : checkFinalRow set8 29 dirs23 dirs29 L5 quadDone8KeptAll 9 = true := by
  decide +kernel

theorem final_x10 : checkFinalRow set8 29 dirs23 dirs29 L5 quadDone8KeptAll 10 = true := by
  decide +kernel

theorem final_x11 : checkFinalRow set8 29 dirs23 dirs29 L5 quadDone8KeptAll 11 = true := by
  decide +kernel

end Sun273568.Quad.Prune8
