/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelSplit
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x4Face0Part320330
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x4Face0Part320331
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x4Face0Part320332
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x4Face0Part320333

/-! # Verified panel subdivision -/

@[expose] public section

namespace Sun273568.Panels

/-- Subdivision tree for one part of the geometric face. -/
noncomputable def g181x0x4f0Part32033 : Tree :=
  .split g181x0x4f0Part320330
    g181x0x4f0Part320331
    g181x0x4f0Part320332
    g181x0x4f0Part320333

theorem okg181x0x4f0Part32033 :
    certify 181 ds181 32 false (3, 3, 5) (32, -7, 15) (0, 1, 1) g181x0x4f0Part32033 = true := by
  unfold g181x0x4f0Part32033
  exact certify_split_of_true
    okg181x0x4f0Part320330
    okg181x0x4f0Part320331
    okg181x0x4f0Part320332
    okg181x0x4f0Part320333

end Sun273568.Panels
