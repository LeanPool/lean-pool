/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelSplit
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x4Face1Part2310120
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x4Face1Part2310121
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x4Face1Part2310122
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x4Face1Part2310123

/-! # Verified panel subdivision -/

@[expose] public section

namespace Sun273568.Panels

/-- Subdivision tree for one part of the geometric face. -/
noncomputable def g181x0x4f1Part231012 : Tree :=
  .split g181x0x4f1Part2310120
    g181x0x4f1Part2310121
    g181x0x4f1Part2310122
    g181x0x4f1Part2310123

theorem okg181x0x4f1Part231012 :
    certify 181 ds181 32 false (3, 3, 5) (-64, 11, -23) (0, 1, 1) g181x0x4f1Part231012 = true := by
  unfold g181x0x4f1Part231012
  exact certify_split_of_true
    okg181x0x4f1Part2310120
    okg181x0x4f1Part2310121
    okg181x0x4f1Part2310122
    okg181x0x4f1Part2310123

end Sun273568.Panels
