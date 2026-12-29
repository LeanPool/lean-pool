/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelSplit
public import LeanPool.SunFourSquareCubic.A273568Panelg241x0x0Face3Part30
public import LeanPool.SunFourSquareCubic.A273568Panelg241x0x0Face3Part31
public import LeanPool.SunFourSquareCubic.A273568Panelg241x0x0Face3Part32
public import LeanPool.SunFourSquareCubic.A273568Panelg241x0x0Face3Part33

/-! # Verified panel subdivision -/

@[expose] public section

namespace Sun273568.Panels

/-- Subdivision tree for one part of the geometric face. -/
noncomputable def g241x0x0f3Part3 : Tree :=
  .split g241x0x0f3Part30
    g241x0x0f3Part31
    g241x0x0f3Part32
    g241x0x0f3Part33

theorem okg241x0x0f3Part3 :
    certify 241 ds241 48 false (0, 1, 3) (-1, -2, 1) (1, 0, 1) g241x0x0f3Part3 = true := by
  unfold g241x0x0f3Part3
  exact certify_split_of_true
    okg241x0x0f3Part30
    okg241x0x0f3Part31
    okg241x0x0f3Part32
    okg241x0x0f3Part33

end Sun273568.Panels
