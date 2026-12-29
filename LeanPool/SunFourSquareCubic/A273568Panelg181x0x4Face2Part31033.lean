/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelSplit
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x4Face2Part310330
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x4Face2Part310331
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x4Face2Part310332
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x4Face2Part310333

/-! # Verified panel subdivision -/

@[expose] public section

namespace Sun273568.Panels

/-- Subdivision tree for one part of the geometric face. -/
noncomputable def g181x0x4f2Part31033 : Tree :=
  .split g181x0x4f2Part310330
    g181x0x4f2Part310331
    g181x0x4f2Part310332
    g181x0x4f2Part310333

theorem okg181x0x4f2Part31033 :
    certify 181 ds181 32 false (3, 3, 5) (-7, 32, 15) (1, 0, 1) g181x0x4f2Part31033 = true := by
  unfold g181x0x4f2Part31033
  exact certify_split_of_true
    okg181x0x4f2Part310330
    okg181x0x4f2Part310331
    okg181x0x4f2Part310332
    okg181x0x4f2Part310333

end Sun273568.Panels
