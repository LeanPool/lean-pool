/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelSplit
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x4Face3Part132020
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x4Face3Part132021
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x4Face3Part132022
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x4Face3Part132023

/-! # Verified panel subdivision -/

@[expose] public section

namespace Sun273568.Panels

/-- Subdivision tree for one part of the geometric face. -/
noncomputable def g181x0x4f3Part13202 : Tree :=
  .split g181x0x4f3Part132020
    g181x0x4f3Part132021
    g181x0x4f3Part132022
    g181x0x4f3Part132023

theorem okg181x0x4f3Part13202 :
    certify 181 ds181 32 false (3, 3, 5) (5, -32, -11) (1, 0, 1) g181x0x4f3Part13202 = true := by
  unfold g181x0x4f3Part13202
  exact certify_split_of_true
    okg181x0x4f3Part132020
    okg181x0x4f3Part132021
    okg181x0x4f3Part132022
    okg181x0x4f3Part132023

end Sun273568.Panels
