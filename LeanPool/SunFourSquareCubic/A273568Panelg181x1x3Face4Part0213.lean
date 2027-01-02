/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelSplit
public import LeanPool.SunFourSquareCubic.A273568Panelg181x1x3Face4Part02130
public import LeanPool.SunFourSquareCubic.A273568Panelg181x1x3Face4Part02131
public import LeanPool.SunFourSquareCubic.A273568Panelg181x1x3Face4Part02132
public import LeanPool.SunFourSquareCubic.A273568Panelg181x1x3Face4Part02133

/-! # Verified panel subdivision -/

@[expose] public section

namespace Sun273568.Panels

/-- Subdivision tree for one part of the geometric face. -/
noncomputable def g181x1x3f4Part0213 : Tree :=
  .split g181x1x3f4Part02130
    g181x1x3f4Part02131
    g181x1x3f4Part02132
    g181x1x3f4Part02133

theorem okg181x1x3f4Part0213 :
    certify 181 ds181 16 true (2, 5, 5) (5, 9, 16) (1, 1, 0) g181x1x3f4Part0213 = true := by
  unfold g181x1x3f4Part0213
  exact certify_split_of_true
    okg181x1x3f4Part02130
    okg181x1x3f4Part02131
    okg181x1x3f4Part02132
    okg181x1x3f4Part02133

end Sun273568.Panels
