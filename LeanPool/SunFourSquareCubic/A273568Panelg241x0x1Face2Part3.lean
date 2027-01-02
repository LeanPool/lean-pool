/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelSplit
public import LeanPool.SunFourSquareCubic.A273568Panelg241x0x1Face2Part30
public import LeanPool.SunFourSquareCubic.A273568Panelg241x0x1Face2Part31
public import LeanPool.SunFourSquareCubic.A273568Panelg241x0x1Face2Part32
public import LeanPool.SunFourSquareCubic.A273568Panelg241x0x1Face2Part33

/-! # Verified panel subdivision -/

@[expose] public section

namespace Sun273568.Panels

/-- Subdivision tree for one part of the geometric face. -/
noncomputable def g241x0x1f2Part3 : Tree :=
  .split g241x0x1f2Part30
    g241x0x1f2Part31
    g241x0x1f2Part32
    g241x0x1f2Part33

theorem okg241x0x1f2Part3 :
    certify 241 ds241 48 false (0, 4, 4) (-1, 2, 1) (1, 0, 1) g241x0x1f2Part3 = true := by
  unfold g241x0x1f2Part3
  exact certify_split_of_true
    okg241x0x1f2Part30
    okg241x0x1f2Part31
    okg241x0x1f2Part32
    okg241x0x1f2Part33

end Sun273568.Panels
