/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelSplit
public import LeanPool.SunFourSquareCubic.A273568Panelg181x1x3Face2Part030
public import LeanPool.SunFourSquareCubic.A273568Panelg181x1x3Face2Part031
public import LeanPool.SunFourSquareCubic.A273568Panelg181x1x3Face2Part032
public import LeanPool.SunFourSquareCubic.A273568Panelg181x1x3Face2Part033

/-! # Verified panel subdivision -/

@[expose] public section

namespace Sun273568.Panels

/-- Subdivision tree for one part of the geometric face. -/
noncomputable def g181x1x3f2Part03 : Tree :=
  .split g181x1x3f2Part030
    g181x1x3f2Part031
    g181x1x3f2Part032
    g181x1x3f2Part033

theorem okg181x1x3f2Part03 :
    certify 181 ds181 16 true (2, 5, 5) (1, 4, 3) (1, 0, 1) g181x1x3f2Part03 = true := by
  unfold g181x1x3f2Part03
  exact certify_split_of_true
    okg181x1x3f2Part030
    okg181x1x3f2Part031
    okg181x1x3f2Part032
    okg181x1x3f2Part033

end Sun273568.Panels
