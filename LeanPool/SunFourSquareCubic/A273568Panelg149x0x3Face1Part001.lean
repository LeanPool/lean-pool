/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelSplit
public import LeanPool.SunFourSquareCubic.A273568Panelg149x0x3Face1Part0010
public import LeanPool.SunFourSquareCubic.A273568Panelg149x0x3Face1Part0011
public import LeanPool.SunFourSquareCubic.A273568Panelg149x0x3Face1Part0012
public import LeanPool.SunFourSquareCubic.A273568Panelg149x0x3Face1Part0013

/-! # Verified panel subdivision -/

@[expose] public section

namespace Sun273568.Panels

/-- Subdivision tree for one part of the geometric face. -/
noncomputable def g149x0x3f1Part001 : Tree :=
  .split g149x0x3f1Part0010
    g149x0x3f1Part0011
    g149x0x3f1Part0012
    g149x0x3f1Part0013

theorem okg149x0x3f1Part001 :
    certify 149 ds149 24 false (2, 5, 5) (-8, 5, 5) (0, 1, 1) g149x0x3f1Part001 = true := by
  unfold g149x0x3f1Part001
  exact certify_split_of_true
    okg149x0x3f1Part0010
    okg149x0x3f1Part0011
    okg149x0x3f1Part0012
    okg149x0x3f1Part0013

end Sun273568.Panels
