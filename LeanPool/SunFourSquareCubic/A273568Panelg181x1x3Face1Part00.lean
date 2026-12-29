/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelSplit
public import LeanPool.SunFourSquareCubic.A273568Panelg181x1x3Face1Part000
public import LeanPool.SunFourSquareCubic.A273568Panelg181x1x3Face1Part001
public import LeanPool.SunFourSquareCubic.A273568Panelg181x1x3Face1Part002
public import LeanPool.SunFourSquareCubic.A273568Panelg181x1x3Face1Part003

/-! # Verified panel subdivision -/

@[expose] public section

namespace Sun273568.Panels

/-- Subdivision tree for one part of the geometric face. -/
noncomputable def g181x1x3f1Part00 : Tree :=
  .split g181x1x3f1Part000
    g181x1x3f1Part001
    g181x1x3f1Part002
    g181x1x3f1Part003

theorem okg181x1x3f1Part00 :
    certify 181 ds181 16 true (2, 5, 5) (-4, 3, 3) (0, 1, 1) g181x1x3f1Part00 = true := by
  unfold g181x1x3f1Part00
  exact certify_split_of_true
    okg181x1x3f1Part000
    okg181x1x3f1Part001
    okg181x1x3f1Part002
    okg181x1x3f1Part003

end Sun273568.Panels
