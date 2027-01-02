/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelSplit
public import LeanPool.SunFourSquareCubic.A273568Panelg241x0x2Face0Part21020
public import LeanPool.SunFourSquareCubic.A273568Panelg241x0x2Face0Part21021
public import LeanPool.SunFourSquareCubic.A273568Panelg241x0x2Face0Part21022
public import LeanPool.SunFourSquareCubic.A273568Panelg241x0x2Face0Part21023

/-! # Verified panel subdivision -/

@[expose] public section

namespace Sun273568.Panels

/-- Subdivision tree for one part of the geometric face. -/
noncomputable def g241x0x2f0Part2102 : Tree :=
  .split g241x0x2f0Part21020
    g241x0x2f0Part21021
    g241x0x2f0Part21022
    g241x0x2f0Part21023

theorem okg241x0x2f0Part2102 :
    certify 241 ds241 48 false (1, 2, 4) (16, 7, -11) (0, 1, 1) g241x0x2f0Part2102 = true := by
  unfold g241x0x2f0Part2102
  exact certify_split_of_true
    okg241x0x2f0Part21020
    okg241x0x2f0Part21021
    okg241x0x2f0Part21022
    okg241x0x2f0Part21023

end Sun273568.Panels
