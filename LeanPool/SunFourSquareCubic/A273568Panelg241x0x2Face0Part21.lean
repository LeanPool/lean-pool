/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelSplit
public import LeanPool.SunFourSquareCubic.A273568Panelg241x0x2Face0Part210
public import LeanPool.SunFourSquareCubic.A273568Panelg241x0x2Face0Part211
public import LeanPool.SunFourSquareCubic.A273568Panelg241x0x2Face0Part212
public import LeanPool.SunFourSquareCubic.A273568Panelg241x0x2Face0Part213

/-! # Verified panel subdivision -/

@[expose] public section

namespace Sun273568.Panels

/-- Subdivision tree for one part of the geometric face. -/
noncomputable def g241x0x2f0Part21 : Tree :=
  .split g241x0x2f0Part210
    g241x0x2f0Part211
    g241x0x2f0Part212
    g241x0x2f0Part213

theorem okg241x0x2f0Part21 :
    certify 241 ds241 48 false (1, 2, 4) (4, 1, -3) (0, 1, 1) g241x0x2f0Part21 = true := by
  unfold g241x0x2f0Part21
  exact certify_split_of_true
    okg241x0x2f0Part210
    okg241x0x2f0Part211
    okg241x0x2f0Part212
    okg241x0x2f0Part213

end Sun273568.Panels
