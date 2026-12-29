/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelSplit
public import LeanPool.SunFourSquareCubic.A273568Panelg181x1x3Face2Part0310
public import LeanPool.SunFourSquareCubic.A273568Panelg181x1x3Face2Part0311
public import LeanPool.SunFourSquareCubic.A273568Panelg181x1x3Face2Part0312
public import LeanPool.SunFourSquareCubic.A273568Panelg181x1x3Face2Part0313

/-! # Verified panel subdivision -/

@[expose] public section

namespace Sun273568.Panels

/-- Subdivision tree for one part of the geometric face. -/
noncomputable def g181x1x3f2Part031 : Tree :=
  .split g181x1x3f2Part0310
    g181x1x3f2Part0311
    g181x1x3f2Part0312
    g181x1x3f2Part0313

theorem okg181x1x3f2Part031 :
    certify 181 ds181 16 true (2, 5, 5) (3, 8, 5) (1, 0, 1) g181x1x3f2Part031 = true := by
  unfold g181x1x3f2Part031
  exact certify_split_of_true
    okg181x1x3f2Part0310
    okg181x1x3f2Part0311
    okg181x1x3f2Part0312
    okg181x1x3f2Part0313

end Sun273568.Panels
