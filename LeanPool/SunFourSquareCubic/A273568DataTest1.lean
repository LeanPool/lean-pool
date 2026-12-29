/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568DataMasks

/-! # Checked finite square-sum coverage -/

@[expose] public section

namespace Sun273568.D

theorem test1 : ((shift1 ||| extra1) &&& need1) = need1 := by
  decide +kernel

end Sun273568.D
