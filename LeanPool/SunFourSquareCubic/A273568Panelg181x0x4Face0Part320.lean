/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelSplit
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x4Face0Part3200
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x4Face0Part3201
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x4Face0Part3202
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x4Face0Part3203

/-! # Verified panel subdivision -/

@[expose] public section

namespace Sun273568.Panels

/-- Subdivision tree for one part of the geometric face. -/
noncomputable def g181x0x4f0Part320 : Tree :=
  .split g181x0x4f0Part3200
    g181x0x4f0Part3201
    g181x0x4f0Part3202
    g181x0x4f0Part3203

theorem okg181x0x4f0Part320 :
    certify 181 ds181 32 false (3, 3, 5) (8, -1, 3) (0, 1, 1) g181x0x4f0Part320 = true := by
  unfold g181x0x4f0Part320
  exact certify_split_of_true
    okg181x0x4f0Part3200
    okg181x0x4f0Part3201
    okg181x0x4f0Part3202
    okg181x0x4f0Part3203

end Sun273568.Panels
