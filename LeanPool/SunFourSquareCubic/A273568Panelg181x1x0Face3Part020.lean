/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelSplit
public import LeanPool.SunFourSquareCubic.A273568Panelg181x1x0Face3Part0200
public import LeanPool.SunFourSquareCubic.A273568Panelg181x1x0Face3Part0201
public import LeanPool.SunFourSquareCubic.A273568Panelg181x1x0Face3Part0202
public import LeanPool.SunFourSquareCubic.A273568Panelg181x1x0Face3Part0203

/-! # Verified panel subdivision -/

@[expose] public section

namespace Sun273568.Panels

/-- Subdivision tree for one part of the geometric face. -/
noncomputable def g181x1x0f3Part020 : Tree :=
  .split g181x1x0f3Part0200
    g181x1x0f3Part0201
    g181x1x0f3Part0202
    g181x1x0f3Part0203

theorem okg181x1x0f3Part020 :
    certify 181 ds181 16 true (0, 1, 3) (3, -8, 3) (1, 0, 1) g181x1x0f3Part020 = true := by
  unfold g181x1x0f3Part020
  exact certify_split_of_true
    okg181x1x0f3Part0200
    okg181x1x0f3Part0201
    okg181x1x0f3Part0202
    okg181x1x0f3Part0203

end Sun273568.Panels
