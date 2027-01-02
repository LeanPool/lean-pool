/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelSplit
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x3Face1Part00
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x3Face1Part01
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x3Face1Part02
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x3Face1Part03

/-! # Verified panel subdivision -/

@[expose] public section

namespace Sun273568.Panels

/-- Subdivision tree for one part of the geometric face. -/
noncomputable def g181x0x3f1Part0 : Tree :=
  .split g181x0x3f1Part00
    g181x0x3f1Part01
    g181x0x3f1Part02
    g181x0x3f1Part03

theorem okg181x0x3f1Part0 :
    certify 181 ds181 32 false (2, 5, 5) (-2, 1, 1) (0, 1, 1) g181x0x3f1Part0 = true := by
  unfold g181x0x3f1Part0
  exact certify_split_of_true
    okg181x0x3f1Part00
    okg181x0x3f1Part01
    okg181x0x3f1Part02
    okg181x0x3f1Part03

end Sun273568.Panels
