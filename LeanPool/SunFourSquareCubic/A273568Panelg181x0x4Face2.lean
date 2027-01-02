/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelSplit
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x4Face2Part0
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x4Face2Part1
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x4Face2Part2
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x4Face2Part3

/-! # Verified panel subdivision -/

@[expose] public section

namespace Sun273568.Panels

/-- Subdivision tree for the geometric face. -/
noncomputable def g181x0x4f2 : Tree :=
  .split g181x0x4f2Part0
    g181x0x4f2Part1
    g181x0x4f2Part2
    g181x0x4f2Part3

theorem okg181x0x4f2 :
    certify 181 ds181 32 false (3, 3, 5) (0, 1, 0) (1, 0, 1) g181x0x4f2 = true := by
  unfold g181x0x4f2
  exact certify_split_of_true
    okg181x0x4f2Part0
    okg181x0x4f2Part1
    okg181x0x4f2Part2
    okg181x0x4f2Part3

end Sun273568.Panels
