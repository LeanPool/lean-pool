/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelSplit
public import LeanPool.SunFourSquareCubic.A273568Panelg241x0x3Face1Part0
public import LeanPool.SunFourSquareCubic.A273568Panelg241x0x3Face1Part1
public import LeanPool.SunFourSquareCubic.A273568Panelg241x0x3Face1Part2
public import LeanPool.SunFourSquareCubic.A273568Panelg241x0x3Face1Part3

/-! # Verified panel subdivision -/

@[expose] public section

namespace Sun273568.Panels

/-- Subdivision tree for the geometric face. -/
noncomputable def g241x0x3f1 : Tree :=
  .split g241x0x3f1Part0
    g241x0x3f1Part1
    g241x0x3f1Part2
    g241x0x3f1Part3

theorem okg241x0x3f1 :
    certify 241 ds241 48 false (2, 5, 5) (-1, 0, 0) (0, 1, 1) g241x0x3f1 = true := by
  unfold g241x0x3f1
  exact certify_split_of_true
    okg241x0x3f1Part0
    okg241x0x3f1Part1
    okg241x0x3f1Part2
    okg241x0x3f1Part3

end Sun273568.Panels
