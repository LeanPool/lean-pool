/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelSplit
public import LeanPool.SunFourSquareCubic.A273568Panelg241x1x3Face2Part020
public import LeanPool.SunFourSquareCubic.A273568Panelg241x1x3Face2Part021
public import LeanPool.SunFourSquareCubic.A273568Panelg241x1x3Face2Part022
public import LeanPool.SunFourSquareCubic.A273568Panelg241x1x3Face2Part023

/-! # Verified panel subdivision -/

@[expose] public section

namespace Sun273568.Panels

/-- Subdivision tree for one part of the geometric face. -/
noncomputable def g241x1x3f2Part02 : Tree :=
  .split g241x1x3f2Part020
    g241x1x3f2Part021
    g241x1x3f2Part022
    g241x1x3f2Part023

theorem okg241x1x3f2Part02 :
    certify 241 ds241 12 true (2, 5, 5) (1, 4, 1) (1, 0, 1) g241x1x3f2Part02 = true := by
  unfold g241x1x3f2Part02
  exact certify_split_of_true
    okg241x1x3f2Part020
    okg241x1x3f2Part021
    okg241x1x3f2Part022
    okg241x1x3f2Part023

end Sun273568.Panels
