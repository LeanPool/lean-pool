/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelSplit
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x4Face2Part310
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x4Face2Part311
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x4Face2Part312
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x4Face2Part313

/-! # Verified panel subdivision -/

@[expose] public section

namespace Sun273568.Panels

/-- Subdivision tree for one part of the geometric face. -/
noncomputable def g181x0x4f2Part31 : Tree :=
  .split g181x0x4f2Part310
    g181x0x4f2Part311
    g181x0x4f2Part312
    g181x0x4f2Part313

theorem okg181x0x4f2Part31 :
    certify 181 ds181 32 false (3, 3, 5) (-1, 4, 1) (1, 0, 1) g181x0x4f2Part31 = true := by
  unfold g181x0x4f2Part31
  exact certify_split_of_true
    okg181x0x4f2Part310
    okg181x0x4f2Part311
    okg181x0x4f2Part312
    okg181x0x4f2Part313

end Sun273568.Panels
