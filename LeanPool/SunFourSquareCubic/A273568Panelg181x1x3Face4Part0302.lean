/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelSplit
public import LeanPool.SunFourSquareCubic.A273568Panelg181x1x3Face4Part03020
public import LeanPool.SunFourSquareCubic.A273568Panelg181x1x3Face4Part03021
public import LeanPool.SunFourSquareCubic.A273568Panelg181x1x3Face4Part03022
public import LeanPool.SunFourSquareCubic.A273568Panelg181x1x3Face4Part03023

/-! # Verified panel subdivision -/

@[expose] public section

namespace Sun273568.Panels

/-- Subdivision tree for one part of the geometric face. -/
noncomputable def g181x1x3f4Part0302 : Tree :=
  .split g181x1x3f4Part03020
    g181x1x3f4Part03021
    g181x1x3f4Part03022
    g181x1x3f4Part03023

theorem okg181x1x3f4Part0302 :
    certify 181 ds181 16 true (2, 5, 5) (5, 7, 16) (1, 1, 0) g181x1x3f4Part0302 = true := by
  unfold g181x1x3f4Part0302
  exact certify_split_of_true
    okg181x1x3f4Part03020
    okg181x1x3f4Part03021
    okg181x1x3f4Part03022
    okg181x1x3f4Part03023

end Sun273568.Panels
