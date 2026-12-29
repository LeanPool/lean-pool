/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelSplit
public import LeanPool.SunFourSquareCubic.A273568Panelg241x1x0Face3Part030
public import LeanPool.SunFourSquareCubic.A273568Panelg241x1x0Face3Part031
public import LeanPool.SunFourSquareCubic.A273568Panelg241x1x0Face3Part032
public import LeanPool.SunFourSquareCubic.A273568Panelg241x1x0Face3Part033

/-! # Verified panel subdivision -/

@[expose] public section

namespace Sun273568.Panels

/-- Subdivision tree for one part of the geometric face. -/
noncomputable def g241x1x0f3Part03 : Tree :=
  .split g241x1x0f3Part030
    g241x1x0f3Part031
    g241x1x0f3Part032
    g241x1x0f3Part033

theorem okg241x1x0f3Part03 :
    certify 241 ds241 12 true (0, 1, 3) (1, -4, 3) (1, 0, 1) g241x1x0f3Part03 = true := by
  unfold g241x1x0f3Part03
  exact certify_split_of_true
    okg241x1x0f3Part030
    okg241x1x0f3Part031
    okg241x1x0f3Part032
    okg241x1x0f3Part033

end Sun273568.Panels
