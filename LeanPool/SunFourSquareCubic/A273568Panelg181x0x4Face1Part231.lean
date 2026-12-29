/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelSplit
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x4Face1Part2310
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x4Face1Part2311
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x4Face1Part2312
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x4Face1Part2313

/-! # Verified panel subdivision -/

@[expose] public section

namespace Sun273568.Panels

/-- Subdivision tree for one part of the geometric face. -/
noncomputable def g181x0x4f1Part231 : Tree :=
  .split g181x0x4f1Part2310
    g181x0x4f1Part2311
    g181x0x4f1Part2312
    g181x0x4f1Part2313

theorem okg181x0x4f1Part231 :
    certify 181 ds181 32 false (3, 3, 5) (-8, 1, -3) (0, 1, 1) g181x0x4f1Part231 = true := by
  unfold g181x0x4f1Part231
  exact certify_split_of_true
    okg181x0x4f1Part2310
    okg181x0x4f1Part2311
    okg181x0x4f1Part2312
    okg181x0x4f1Part2313

end Sun273568.Panels
