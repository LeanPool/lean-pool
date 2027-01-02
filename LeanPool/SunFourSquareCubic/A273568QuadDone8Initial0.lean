/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadFacesFamily8
public import LeanPool.SunFourSquareCubic.A273568QuadLayers8

/-! # Initial pruning row certificates -/

@[expose] public section

namespace Sun273568.Quad.Prune8
open Sun273568.Quad Sun273568.Quad.Lite Sun273568.Mark Sun273568.Field

theorem init_x0 : checkExceptionsRow 24 30 (exception8 (repAt 0)) L0 0 = true := by
  decide +kernel

theorem init_x1 : checkExceptionsRow 24 30 (exception8 (repAt 1)) L0 1 = true := by
  decide +kernel

theorem init_x2 : checkExceptionsRow 24 30 (exception8 (repAt 2)) L0 2 = true := by
  decide +kernel

end Sun273568.Quad.Prune8
