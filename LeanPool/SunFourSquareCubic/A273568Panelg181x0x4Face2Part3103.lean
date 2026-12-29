/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelSplit
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x4Face2Part31030
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x4Face2Part31031
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x4Face2Part31032
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x4Face2Part31033

/-! # Verified panel subdivision -/

@[expose] public section

namespace Sun273568.Panels

/-- Subdivision tree for one part of the geometric face. -/
noncomputable def g181x0x4f2Part3103 : Tree :=
  .split g181x0x4f2Part31030
    g181x0x4f2Part31031
    g181x0x4f2Part31032
    g181x0x4f2Part31033

theorem okg181x0x4f2Part3103 :
    certify 181 ds181 32 false (3, 3, 5) (-3, 16, 7) (1, 0, 1) g181x0x4f2Part3103 = true := by
  unfold g181x0x4f2Part3103
  exact certify_split_of_true
    okg181x0x4f2Part31030
    okg181x0x4f2Part31031
    okg181x0x4f2Part31032
    okg181x0x4f2Part31033

end Sun273568.Panels
