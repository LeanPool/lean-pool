/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelSplit
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x4Face3Part1320210
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x4Face3Part1320211
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x4Face3Part1320212
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x4Face3Part1320213

/-! # Verified panel subdivision -/

@[expose] public section

namespace Sun273568.Panels

/-- Subdivision tree for one part of the geometric face. -/
noncomputable def g181x0x4f3Part132021 : Tree :=
  .split g181x0x4f3Part1320210
    g181x0x4f3Part1320211
    g181x0x4f3Part1320212
    g181x0x4f3Part1320213

theorem okg181x0x4f3Part132021 :
    certify 181 ds181 32 false (3, 3, 5) (11, -64, -23) (1, 0, 1) g181x0x4f3Part132021 = true := by
  unfold g181x0x4f3Part132021
  exact certify_split_of_true
    okg181x0x4f3Part1320210
    okg181x0x4f3Part1320211
    okg181x0x4f3Part1320212
    okg181x0x4f3Part1320213

end Sun273568.Panels
