/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelSplit
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x3Face1Part2330
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x3Face1Part2331
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x3Face1Part2332
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x3Face1Part2333

/-! # Verified panel subdivision -/

@[expose] public section

namespace Sun273568.Panels

/-- Subdivision tree for one part of the geometric face. -/
noncomputable def g181x0x3f1Part233 : Tree :=
  .split g181x0x3f1Part2330
    g181x0x3f1Part2331
    g181x0x3f1Part2332
    g181x0x3f1Part2333

theorem okg181x0x3f1Part233 :
    certify 181 ds181 32 false (2, 5, 5) (-8, 1, -1) (0, 1, 1) g181x0x3f1Part233 = true := by
  unfold g181x0x3f1Part233
  exact certify_split_of_true
    okg181x0x3f1Part2330
    okg181x0x3f1Part2331
    okg181x0x3f1Part2332
    okg181x0x3f1Part2333

end Sun273568.Panels
