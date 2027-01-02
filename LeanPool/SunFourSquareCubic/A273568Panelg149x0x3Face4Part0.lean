/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelSplit
public import LeanPool.SunFourSquareCubic.A273568Panelg149x0x3Face4Part00
public import LeanPool.SunFourSquareCubic.A273568Panelg149x0x3Face4Part01
public import LeanPool.SunFourSquareCubic.A273568Panelg149x0x3Face4Part02
public import LeanPool.SunFourSquareCubic.A273568Panelg149x0x3Face4Part03

/-! # Verified panel subdivision -/

@[expose] public section

namespace Sun273568.Panels

/-- Subdivision tree for one part of the geometric face. -/
noncomputable def g149x0x3f4Part0 : Tree :=
  .split g149x0x3f4Part00
    g149x0x3f4Part01
    g149x0x3f4Part02
    g149x0x3f4Part03

theorem okg149x0x3f4Part0 :
    certify 149 ds149 24 false (2, 5, 5) (1, 1, 2) (1, 1, 0) g149x0x3f4Part0 = true := by
  unfold g149x0x3f4Part0
  exact certify_split_of_true
    okg149x0x3f4Part00
    okg149x0x3f4Part01
    okg149x0x3f4Part02
    okg149x0x3f4Part03

end Sun273568.Panels
