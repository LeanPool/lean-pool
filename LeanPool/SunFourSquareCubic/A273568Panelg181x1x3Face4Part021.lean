/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelSplit
public import LeanPool.SunFourSquareCubic.A273568Panelg181x1x3Face4Part0210
public import LeanPool.SunFourSquareCubic.A273568Panelg181x1x3Face4Part0211
public import LeanPool.SunFourSquareCubic.A273568Panelg181x1x3Face4Part0212
public import LeanPool.SunFourSquareCubic.A273568Panelg181x1x3Face4Part0213

/-! # Verified panel subdivision -/

@[expose] public section

namespace Sun273568.Panels

/-- Subdivision tree for one part of the geometric face. -/
noncomputable def g181x1x3f4Part021 : Tree :=
  .split g181x1x3f4Part0210
    g181x1x3f4Part0211
    g181x1x3f4Part0212
    g181x1x3f4Part0213

theorem okg181x1x3f4Part021 :
    certify 181 ds181 16 true (2, 5, 5) (3, 5, 8) (1, 1, 0) g181x1x3f4Part021 = true := by
  unfold g181x1x3f4Part021
  exact certify_split_of_true
    okg181x1x3f4Part0210
    okg181x1x3f4Part0211
    okg181x1x3f4Part0212
    okg181x1x3f4Part0213

end Sun273568.Panels
