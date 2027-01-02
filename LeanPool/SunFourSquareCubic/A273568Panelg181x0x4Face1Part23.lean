/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelSplit
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x4Face1Part230
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x4Face1Part231
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x4Face1Part232
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x4Face1Part233

/-! # Verified panel subdivision -/

@[expose] public section

namespace Sun273568.Panels

/-- Subdivision tree for one part of the geometric face. -/
noncomputable def g181x0x4f1Part23 : Tree :=
  .split g181x0x4f1Part230
    g181x0x4f1Part231
    g181x0x4f1Part232
    g181x0x4f1Part233

theorem okg181x0x4f1Part23 :
    certify 181 ds181 32 false (3, 3, 5) (-4, 1, -1) (0, 1, 1) g181x0x4f1Part23 = true := by
  unfold g181x0x4f1Part23
  exact certify_split_of_true
    okg181x0x4f1Part230
    okg181x0x4f1Part231
    okg181x0x4f1Part232
    okg181x0x4f1Part233

end Sun273568.Panels
