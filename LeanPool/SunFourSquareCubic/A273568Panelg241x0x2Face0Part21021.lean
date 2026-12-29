/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelSplit
public import LeanPool.SunFourSquareCubic.A273568Panelg241x0x2Face0Part210210
public import LeanPool.SunFourSquareCubic.A273568Panelg241x0x2Face0Part210211
public import LeanPool.SunFourSquareCubic.A273568Panelg241x0x2Face0Part210212
public import LeanPool.SunFourSquareCubic.A273568Panelg241x0x2Face0Part210213

/-! # Verified panel subdivision -/

@[expose] public section

namespace Sun273568.Panels

/-- Subdivision tree for one part of the geometric face. -/
noncomputable def g241x0x2f0Part21021 : Tree :=
  .split g241x0x2f0Part210210
    g241x0x2f0Part210211
    g241x0x2f0Part210212
    g241x0x2f0Part210213

theorem okg241x0x2f0Part21021 :
    certify 241 ds241 48 false (1, 2, 4) (32, 13, -23) (0, 1, 1) g241x0x2f0Part21021 = true := by
  unfold g241x0x2f0Part21021
  exact certify_split_of_true
    okg241x0x2f0Part210210
    okg241x0x2f0Part210211
    okg241x0x2f0Part210212
    okg241x0x2f0Part210213

end Sun273568.Panels
