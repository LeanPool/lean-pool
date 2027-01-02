/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelSplit
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x0Face3Part310
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x0Face3Part311
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x0Face3Part312
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x0Face3Part313

/-! # Verified panel subdivision -/

@[expose] public section

namespace Sun273568.Panels

/-- Subdivision tree for one part of the geometric face. -/
noncomputable def g181x0x0f3Part31 : Tree :=
  .split g181x0x0f3Part310
    g181x0x0f3Part311
    g181x0x0f3Part312
    g181x0x0f3Part313

theorem okg181x0x0f3Part31 :
    certify 181 ds181 32 false (0, 1, 3) (-1, -4, 1) (1, 0, 1) g181x0x0f3Part31 = true := by
  unfold g181x0x0f3Part31
  exact certify_split_of_true
    okg181x0x0f3Part310
    okg181x0x0f3Part311
    okg181x0x0f3Part312
    okg181x0x0f3Part313

end Sun273568.Panels
