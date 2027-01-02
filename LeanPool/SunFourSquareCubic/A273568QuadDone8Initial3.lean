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

theorem init_x9 : checkExceptionsRow 24 30 (exception8 (repAt 9)) L0 9 = true := by
  decide +kernel

theorem init_x10 : checkExceptionsRow 24 30 (exception8 (repAt 10)) L0 10 = true := by
  decide +kernel

theorem init_x11 : checkExceptionsRow 24 30 (exception8 (repAt 11)) L0 11 = true := by
  decide +kernel

end Sun273568.Quad.Prune8
