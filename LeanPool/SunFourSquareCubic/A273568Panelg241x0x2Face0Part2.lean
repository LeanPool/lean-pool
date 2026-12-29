/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelSplit
public import LeanPool.SunFourSquareCubic.A273568Panelg241x0x2Face0Part20
public import LeanPool.SunFourSquareCubic.A273568Panelg241x0x2Face0Part21
public import LeanPool.SunFourSquareCubic.A273568Panelg241x0x2Face0Part22
public import LeanPool.SunFourSquareCubic.A273568Panelg241x0x2Face0Part23

/-! # Verified panel subdivision -/

@[expose] public section

namespace Sun273568.Panels

/-- Subdivision tree for one part of the geometric face. -/
noncomputable def g241x0x2f0Part2 : Tree :=
  .split g241x0x2f0Part20
    g241x0x2f0Part21
    g241x0x2f0Part22
    g241x0x2f0Part23

theorem okg241x0x2f0Part2 :
    certify 241 ds241 48 false (1, 2, 4) (2, 1, -1) (0, 1, 1) g241x0x2f0Part2 = true := by
  unfold g241x0x2f0Part2
  exact certify_split_of_true
    okg241x0x2f0Part20
    okg241x0x2f0Part21
    okg241x0x2f0Part22
    okg241x0x2f0Part23

end Sun273568.Panels
