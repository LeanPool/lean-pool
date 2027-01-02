/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelSplit
public import LeanPool.SunFourSquareCubic.A273568Panelg181x1x0Face3Part0
public import LeanPool.SunFourSquareCubic.A273568Panelg181x1x0Face3Part1
public import LeanPool.SunFourSquareCubic.A273568Panelg181x1x0Face3Part2
public import LeanPool.SunFourSquareCubic.A273568Panelg181x1x0Face3Part3

/-! # Verified panel subdivision -/

@[expose] public section

namespace Sun273568.Panels

/-- Subdivision tree for the geometric face. -/
noncomputable def g181x1x0f3 : Tree :=
  .split g181x1x0f3Part0
    g181x1x0f3Part1
    g181x1x0f3Part2
    g181x1x0f3Part3

theorem okg181x1x0f3 :
    certify 181 ds181 16 true (0, 1, 3) (0, -1, 0) (1, 0, 1) g181x1x0f3 = true := by
  unfold g181x1x0f3
  exact certify_split_of_true
    okg181x1x0f3Part0
    okg181x1x0f3Part1
    okg181x1x0f3Part2
    okg181x1x0f3Part3

end Sun273568.Panels
