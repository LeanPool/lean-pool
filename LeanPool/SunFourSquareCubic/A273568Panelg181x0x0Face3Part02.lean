/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelSplit
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x0Face3Part020
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x0Face3Part021
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x0Face3Part022
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x0Face3Part023

/-! # Verified panel subdivision -/

@[expose] public section

namespace Sun273568.Panels

/-- Subdivision tree for one part of the geometric face. -/
noncomputable def g181x0x0f3Part02 : Tree :=
  .split g181x0x0f3Part020
    g181x0x0f3Part021
    g181x0x0f3Part022
    g181x0x0f3Part023

theorem okg181x0x0f3Part02 :
    certify 181 ds181 32 false (0, 1, 3) (1, -4, 1) (1, 0, 1) g181x0x0f3Part02 = true := by
  unfold g181x0x0f3Part02
  exact certify_split_of_true
    okg181x0x0f3Part020
    okg181x0x0f3Part021
    okg181x0x0f3Part022
    okg181x0x0f3Part023

end Sun273568.Panels
