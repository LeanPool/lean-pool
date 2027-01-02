/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelSplit
public import LeanPool.SunFourSquareCubic.A273568Panelg181x1x3Face2Part03120
public import LeanPool.SunFourSquareCubic.A273568Panelg181x1x3Face2Part03121
public import LeanPool.SunFourSquareCubic.A273568Panelg181x1x3Face2Part03122
public import LeanPool.SunFourSquareCubic.A273568Panelg181x1x3Face2Part03123

/-! # Verified panel subdivision -/

@[expose] public section

namespace Sun273568.Panels

/-- Subdivision tree for one part of the geometric face. -/
noncomputable def g181x1x3f2Part0312 : Tree :=
  .split g181x1x3f2Part03120
    g181x1x3f2Part03121
    g181x1x3f2Part03122
    g181x1x3f2Part03123

theorem okg181x1x3f2Part0312 :
    certify 181 ds181 16 true (2, 5, 5) (5, 16, 9) (1, 0, 1) g181x1x3f2Part0312 = true := by
  unfold g181x1x3f2Part0312
  exact certify_split_of_true
    okg181x1x3f2Part03120
    okg181x1x3f2Part03121
    okg181x1x3f2Part03122
    okg181x1x3f2Part03123

end Sun273568.Panels
