/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadFacesFamily6
public import LeanPool.SunFourSquareCubic.A273568QuadLayers6

/-! # Initial pruning row certificates -/

@[expose] public section

namespace Sun273568.Quad.Prune6
open Sun273568.Quad Sun273568.Quad.Lite Sun273568.Mark Sun273568.Field

theorem init_x3 : checkExceptionsRow 20 30 (exception6 (repAt 3)) L0 3 = true := by
  decide +kernel

theorem init_x4 : checkExceptionsRow 20 30 (exception6 (repAt 4)) L0 4 = true := by
  decide +kernel

theorem init_x5 : checkExceptionsRow 20 30 (exception6 (repAt 5)) L0 5 = true := by
  decide +kernel

end Sun273568.Quad.Prune6
