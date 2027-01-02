/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelSplit
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x3Face1Part320
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x3Face1Part321
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x3Face1Part322
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x3Face1Part323

/-! # Verified panel subdivision -/

@[expose] public section

namespace Sun273568.Panels

/-- Subdivision tree for one part of the geometric face. -/
noncomputable def g181x0x3f1Part32 : Tree :=
  .split g181x0x3f1Part320
    g181x0x3f1Part321
    g181x0x3f1Part322
    g181x0x3f1Part323

theorem okg181x0x3f1Part32 :
    certify 181 ds181 32 false (2, 5, 5) (-4, -1, 1) (0, 1, 1) g181x0x3f1Part32 = true := by
  unfold g181x0x3f1Part32
  exact certify_split_of_true
    okg181x0x3f1Part320
    okg181x0x3f1Part321
    okg181x0x3f1Part322
    okg181x0x3f1Part323

end Sun273568.Panels
