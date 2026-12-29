/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelSplit
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x4Face3Part130
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x4Face3Part131
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x4Face3Part132
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x4Face3Part133

/-! # Verified panel subdivision -/

@[expose] public section

namespace Sun273568.Panels

/-- Subdivision tree for one part of the geometric face. -/
noncomputable def g181x0x4f3Part13 : Tree :=
  .split g181x0x4f3Part130
    g181x0x4f3Part131
    g181x0x4f3Part132
    g181x0x4f3Part133

theorem okg181x0x4f3Part13 :
    certify 181 ds181 32 false (3, 3, 5) (1, -4, -1) (1, 0, 1) g181x0x4f3Part13 = true := by
  unfold g181x0x4f3Part13
  exact certify_split_of_true
    okg181x0x4f3Part130
    okg181x0x4f3Part131
    okg181x0x4f3Part132
    okg181x0x4f3Part133

end Sun273568.Panels
