/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelSplit
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x4Face3Part13200
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x4Face3Part13201
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x4Face3Part13202
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x4Face3Part13203

/-! # Verified panel subdivision -/

@[expose] public section

namespace Sun273568.Panels

/-- Subdivision tree for one part of the geometric face. -/
noncomputable def g181x0x4f3Part1320 : Tree :=
  .split g181x0x4f3Part13200
    g181x0x4f3Part13201
    g181x0x4f3Part13202
    g181x0x4f3Part13203

theorem okg181x0x4f3Part1320 :
    certify 181 ds181 32 false (3, 3, 5) (3, -16, -5) (1, 0, 1) g181x0x4f3Part1320 = true := by
  unfold g181x0x4f3Part1320
  exact certify_split_of_true
    okg181x0x4f3Part13200
    okg181x0x4f3Part13201
    okg181x0x4f3Part13202
    okg181x0x4f3Part13203

end Sun273568.Panels
