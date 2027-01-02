/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelSplit
public import LeanPool.SunFourSquareCubic.A273568Panelg181x1x0Face3Part3130
public import LeanPool.SunFourSquareCubic.A273568Panelg181x1x0Face3Part3131
public import LeanPool.SunFourSquareCubic.A273568Panelg181x1x0Face3Part3132
public import LeanPool.SunFourSquareCubic.A273568Panelg181x1x0Face3Part3133

/-! # Verified panel subdivision -/

@[expose] public section

namespace Sun273568.Panels

/-- Subdivision tree for one part of the geometric face. -/
noncomputable def g181x1x0f3Part313 : Tree :=
  .split g181x1x0f3Part3130
    g181x1x0f3Part3131
    g181x1x0f3Part3132
    g181x1x0f3Part3133

theorem okg181x1x0f3Part313 :
    certify 181 ds181 16 true (0, 1, 3) (-3, -8, 3) (1, 0, 1) g181x1x0f3Part313 = true := by
  unfold g181x1x0f3Part313
  exact certify_split_of_true
    okg181x1x0f3Part3130
    okg181x1x0f3Part3131
    okg181x1x0f3Part3132
    okg181x1x0f3Part3133

end Sun273568.Panels
