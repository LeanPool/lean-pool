/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelSplit
public import LeanPool.SunFourSquareCubic.A273568Panelg241x0x3Face1Part10
public import LeanPool.SunFourSquareCubic.A273568Panelg241x0x3Face1Part11
public import LeanPool.SunFourSquareCubic.A273568Panelg241x0x3Face1Part12
public import LeanPool.SunFourSquareCubic.A273568Panelg241x0x3Face1Part13

/-! # Verified panel subdivision -/

@[expose] public section

namespace Sun273568.Panels

/-- Subdivision tree for one part of the geometric face. -/
noncomputable def g241x0x3f1Part1 : Tree :=
  .split g241x0x3f1Part10
    g241x0x3f1Part11
    g241x0x3f1Part12
    g241x0x3f1Part13

theorem okg241x0x3f1Part1 :
    certify 241 ds241 48 false (2, 5, 5) (-2, -1, -1) (0, 1, 1) g241x0x3f1Part1 = true := by
  unfold g241x0x3f1Part1
  exact certify_split_of_true
    okg241x0x3f1Part10
    okg241x0x3f1Part11
    okg241x0x3f1Part12
    okg241x0x3f1Part13

end Sun273568.Panels
