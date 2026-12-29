/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelSplit
public import LeanPool.SunFourSquareCubic.A273568Panelg181x1x3Face2Part02030
public import LeanPool.SunFourSquareCubic.A273568Panelg181x1x3Face2Part02031
public import LeanPool.SunFourSquareCubic.A273568Panelg181x1x3Face2Part02032
public import LeanPool.SunFourSquareCubic.A273568Panelg181x1x3Face2Part02033

/-! # Verified panel subdivision -/

@[expose] public section

namespace Sun273568.Panels

/-- Subdivision tree for one part of the geometric face. -/
noncomputable def g181x1x3f2Part0203 : Tree :=
  .split g181x1x3f2Part02030
    g181x1x3f2Part02031
    g181x1x3f2Part02032
    g181x1x3f2Part02033

theorem okg181x1x3f2Part0203 :
    certify 181 ds181 16 true (2, 5, 5) (5, 16, 7) (1, 0, 1) g181x1x3f2Part0203 = true := by
  unfold g181x1x3f2Part0203
  exact certify_split_of_true
    okg181x1x3f2Part02030
    okg181x1x3f2Part02031
    okg181x1x3f2Part02032
    okg181x1x3f2Part02033

end Sun273568.Panels
