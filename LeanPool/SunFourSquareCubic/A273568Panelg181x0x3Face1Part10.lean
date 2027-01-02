/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelSplit
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x3Face1Part100
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x3Face1Part101
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x3Face1Part102
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x3Face1Part103

/-! # Verified panel subdivision -/

@[expose] public section

namespace Sun273568.Panels

/-- Subdivision tree for one part of the geometric face. -/
noncomputable def g181x0x3f1Part10 : Tree :=
  .split g181x0x3f1Part100
    g181x0x3f1Part101
    g181x0x3f1Part102
    g181x0x3f1Part103

theorem okg181x0x3f1Part10 :
    certify 181 ds181 32 false (2, 5, 5) (-4, -1, -1) (0, 1, 1) g181x0x3f1Part10 = true := by
  unfold g181x0x3f1Part10
  exact certify_split_of_true
    okg181x0x3f1Part100
    okg181x0x3f1Part101
    okg181x0x3f1Part102
    okg181x0x3f1Part103

end Sun273568.Panels
