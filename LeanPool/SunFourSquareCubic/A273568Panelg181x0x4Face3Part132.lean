/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelSplit
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x4Face3Part1320
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x4Face3Part1321
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x4Face3Part1322
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x4Face3Part1323

/-! # Verified panel subdivision -/

@[expose] public section

namespace Sun273568.Panels

/-- Subdivision tree for one part of the geometric face. -/
noncomputable def g181x0x4f3Part132 : Tree :=
  .split g181x0x4f3Part1320
    g181x0x4f3Part1321
    g181x0x4f3Part1322
    g181x0x4f3Part1323

theorem okg181x0x4f3Part132 :
    certify 181 ds181 32 false (3, 3, 5) (1, -8, -3) (1, 0, 1) g181x0x4f3Part132 = true := by
  unfold g181x0x4f3Part132
  exact certify_split_of_true
    okg181x0x4f3Part1320
    okg181x0x4f3Part1321
    okg181x0x4f3Part1322
    okg181x0x4f3Part1323

end Sun273568.Panels
