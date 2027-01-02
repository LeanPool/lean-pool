/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelSplit
public import LeanPool.SunFourSquareCubic.A273568Panelg149x0x3Face2Part0
public import LeanPool.SunFourSquareCubic.A273568Panelg149x0x3Face2Part1
public import LeanPool.SunFourSquareCubic.A273568Panelg149x0x3Face2Part2
public import LeanPool.SunFourSquareCubic.A273568Panelg149x0x3Face2Part3

/-! # Verified panel subdivision -/

@[expose] public section

namespace Sun273568.Panels

/-- Subdivision tree for the geometric face. -/
noncomputable def g149x0x3f2 : Tree :=
  .split g149x0x3f2Part0
    g149x0x3f2Part1
    g149x0x3f2Part2
    g149x0x3f2Part3

theorem okg149x0x3f2 :
    certify 149 ds149 24 false (2, 5, 5) (0, 1, 0) (1, 0, 1) g149x0x3f2 = true := by
  unfold g149x0x3f2
  exact certify_split_of_true
    okg149x0x3f2Part0
    okg149x0x3f2Part1
    okg149x0x3f2Part2
    okg149x0x3f2Part3

end Sun273568.Panels
