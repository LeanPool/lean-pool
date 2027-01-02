/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelSplit
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x4Face0Part32030
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x4Face0Part32031
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x4Face0Part32032
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x4Face0Part32033

/-! # Verified panel subdivision -/

@[expose] public section

namespace Sun273568.Panels

/-- Subdivision tree for one part of the geometric face. -/
noncomputable def g181x0x4f0Part3203 : Tree :=
  .split g181x0x4f0Part32030
    g181x0x4f0Part32031
    g181x0x4f0Part32032
    g181x0x4f0Part32033

theorem okg181x0x4f0Part3203 :
    certify 181 ds181 32 false (3, 3, 5) (16, -3, 7) (0, 1, 1) g181x0x4f0Part3203 = true := by
  unfold g181x0x4f0Part3203
  exact certify_split_of_true
    okg181x0x4f0Part32030
    okg181x0x4f0Part32031
    okg181x0x4f0Part32032
    okg181x0x4f0Part32033

end Sun273568.Panels
