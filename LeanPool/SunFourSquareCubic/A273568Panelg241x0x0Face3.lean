/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelSplit
public import LeanPool.SunFourSquareCubic.A273568Panelg241x0x0Face3Part0
public import LeanPool.SunFourSquareCubic.A273568Panelg241x0x0Face3Part1
public import LeanPool.SunFourSquareCubic.A273568Panelg241x0x0Face3Part2
public import LeanPool.SunFourSquareCubic.A273568Panelg241x0x0Face3Part3

/-! # Verified panel subdivision -/

@[expose] public section

namespace Sun273568.Panels

/-- Subdivision tree for the geometric face. -/
noncomputable def g241x0x0f3 : Tree :=
  .split g241x0x0f3Part0
    g241x0x0f3Part1
    g241x0x0f3Part2
    g241x0x0f3Part3

theorem okg241x0x0f3 :
    certify 241 ds241 48 false (0, 1, 3) (0, -1, 0) (1, 0, 1) g241x0x0f3 = true := by
  unfold g241x0x0f3
  exact certify_split_of_true
    okg241x0x0f3Part0
    okg241x0x0f3Part1
    okg241x0x0f3Part2
    okg241x0x0f3Part3

end Sun273568.Panels
