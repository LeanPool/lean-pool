/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelSplit
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x4Face3Part20
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x4Face3Part21
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x4Face3Part22
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x4Face3Part23

/-! # Verified panel subdivision -/

@[expose] public section

namespace Sun273568.Panels

/-- Subdivision tree for one part of the geometric face. -/
noncomputable def g181x0x4f3Part2 : Tree :=
  .split g181x0x4f3Part20
    g181x0x4f3Part21
    g181x0x4f3Part22
    g181x0x4f3Part23

theorem okg181x0x4f3Part2 :
    certify 181 ds181 32 false (3, 3, 5) (-1, -2, -1) (1, 0, 1) g181x0x4f3Part2 = true := by
  unfold g181x0x4f3Part2
  exact certify_split_of_true
    okg181x0x4f3Part20
    okg181x0x4f3Part21
    okg181x0x4f3Part22
    okg181x0x4f3Part23

end Sun273568.Panels
