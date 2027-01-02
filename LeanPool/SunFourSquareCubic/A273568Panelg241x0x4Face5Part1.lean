/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelSplit
public import LeanPool.SunFourSquareCubic.A273568Panelg241x0x4Face5Part10
public import LeanPool.SunFourSquareCubic.A273568Panelg241x0x4Face5Part11
public import LeanPool.SunFourSquareCubic.A273568Panelg241x0x4Face5Part12
public import LeanPool.SunFourSquareCubic.A273568Panelg241x0x4Face5Part13

/-! # Verified panel subdivision -/

@[expose] public section

namespace Sun273568.Panels

/-- Subdivision tree for one part of the geometric face. -/
noncomputable def g241x0x4f5Part1 : Tree :=
  .split g241x0x4f5Part10
    g241x0x4f5Part11
    g241x0x4f5Part12
    g241x0x4f5Part13

theorem okg241x0x4f5Part1 :
    certify 241 ds241 48 false (3, 3, 5) (1, -1, -2) (1, 1, 0) g241x0x4f5Part1 = true := by
  unfold g241x0x4f5Part1
  exact certify_split_of_true
    okg241x0x4f5Part10
    okg241x0x4f5Part11
    okg241x0x4f5Part12
    okg241x0x4f5Part13

end Sun273568.Panels
