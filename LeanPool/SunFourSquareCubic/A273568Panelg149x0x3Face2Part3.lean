/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelSplit
public import LeanPool.SunFourSquareCubic.A273568Panelg149x0x3Face2Part30
public import LeanPool.SunFourSquareCubic.A273568Panelg149x0x3Face2Part31
public import LeanPool.SunFourSquareCubic.A273568Panelg149x0x3Face2Part32
public import LeanPool.SunFourSquareCubic.A273568Panelg149x0x3Face2Part33

/-! # Verified panel subdivision -/

@[expose] public section

namespace Sun273568.Panels

/-- Subdivision tree for one part of the geometric face. -/
noncomputable def g149x0x3f2Part3 : Tree :=
  .split g149x0x3f2Part30
    g149x0x3f2Part31
    g149x0x3f2Part32
    g149x0x3f2Part33

theorem okg149x0x3f2Part3 :
    certify 149 ds149 24 false (2, 5, 5) (-1, 2, 1) (1, 0, 1) g149x0x3f2Part3 = true := by
  unfold g149x0x3f2Part3
  exact certify_split_of_true
    okg149x0x3f2Part30
    okg149x0x3f2Part31
    okg149x0x3f2Part32
    okg149x0x3f2Part33

end Sun273568.Panels
