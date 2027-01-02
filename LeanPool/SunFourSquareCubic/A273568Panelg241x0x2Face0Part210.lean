/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelSplit
public import LeanPool.SunFourSquareCubic.A273568Panelg241x0x2Face0Part2100
public import LeanPool.SunFourSquareCubic.A273568Panelg241x0x2Face0Part2101
public import LeanPool.SunFourSquareCubic.A273568Panelg241x0x2Face0Part2102
public import LeanPool.SunFourSquareCubic.A273568Panelg241x0x2Face0Part2103

/-! # Verified panel subdivision -/

@[expose] public section

namespace Sun273568.Panels

/-- Subdivision tree for one part of the geometric face. -/
noncomputable def g241x0x2f0Part210 : Tree :=
  .split g241x0x2f0Part2100
    g241x0x2f0Part2101
    g241x0x2f0Part2102
    g241x0x2f0Part2103

theorem okg241x0x2f0Part210 :
    certify 241 ds241 48 false (1, 2, 4) (8, 3, -5) (0, 1, 1) g241x0x2f0Part210 = true := by
  unfold g241x0x2f0Part210
  exact certify_split_of_true
    okg241x0x2f0Part2100
    okg241x0x2f0Part2101
    okg241x0x2f0Part2102
    okg241x0x2f0Part2103

end Sun273568.Panels
