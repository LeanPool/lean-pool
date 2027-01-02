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

theorem check0 : ((shift2 0 ||| (tree base2 7 2048 <<< 8388608) ||| extra2) &&& (need2 &&& span
    0 9306112)) = (need2 &&& span 0 9306112) := by
  decide +kernel

end Sun273568.D
