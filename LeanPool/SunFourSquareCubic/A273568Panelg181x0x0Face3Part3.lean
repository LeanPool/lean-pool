/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelSplit
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x0Face3Part30
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x0Face3Part31
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x0Face3Part32
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x0Face3Part33

/-! # Verified panel subdivision -/

@[expose] public section

namespace Sun273568.Panels

/-- Subdivision tree for one part of the geometric face. -/
noncomputable def g181x0x0f3Part3 : Tree :=
  .split g181x0x0f3Part30
    g181x0x0f3Part31
    g181x0x0f3Part32
    g181x0x0f3Part33

theorem okg181x0x0f3Part3 :
    certify 181 ds181 32 false (0, 1, 3) (-1, -2, 1) (1, 0, 1) g181x0x0f3Part3 = true := by
  unfold g181x0x0f3Part3
  exact certify_split_of_true
    okg181x0x0f3Part30
    okg181x0x0f3Part31
    okg181x0x0f3Part32
    okg181x0x0f3Part33

end Sun273568.Panels
