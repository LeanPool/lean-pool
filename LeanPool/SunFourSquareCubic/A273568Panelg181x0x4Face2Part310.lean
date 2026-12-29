/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelSplit
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x4Face2Part3100
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x4Face2Part3101
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x4Face2Part3102
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x4Face2Part3103

/-! # Verified panel subdivision -/

@[expose] public section

namespace Sun273568.Panels

/-- Subdivision tree for one part of the geometric face. -/
noncomputable def g181x0x4f2Part310 : Tree :=
  .split g181x0x4f2Part3100
    g181x0x4f2Part3101
    g181x0x4f2Part3102
    g181x0x4f2Part3103

theorem okg181x0x4f2Part310 :
    certify 181 ds181 32 false (3, 3, 5) (-1, 8, 3) (1, 0, 1) g181x0x4f2Part310 = true := by
  unfold g181x0x4f2Part310
  exact certify_split_of_true
    okg181x0x4f2Part3100
    okg181x0x4f2Part3101
    okg181x0x4f2Part3102
    okg181x0x4f2Part3103

end Sun273568.Panels
