/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelSplit
public import LeanPool.SunFourSquareCubic.A273568Panelg241x1x0Face3Part300
public import LeanPool.SunFourSquareCubic.A273568Panelg241x1x0Face3Part301
public import LeanPool.SunFourSquareCubic.A273568Panelg241x1x0Face3Part302
public import LeanPool.SunFourSquareCubic.A273568Panelg241x1x0Face3Part303

/-! # Verified panel subdivision -/

@[expose] public section

namespace Sun273568.Panels

/-- Subdivision tree for one part of the geometric face. -/
noncomputable def g241x1x0f3Part30 : Tree :=
  .split g241x1x0f3Part300
    g241x1x0f3Part301
    g241x1x0f3Part302
    g241x1x0f3Part303

theorem okg241x1x0f3Part30 :
    certify 241 ds241 12 true (0, 1, 3) (-1, -4, 3) (1, 0, 1) g241x1x0f3Part30 = true := by
  unfold g241x1x0f3Part30
  exact certify_split_of_true
    okg241x1x0f3Part300
    okg241x1x0f3Part301
    okg241x1x0f3Part302
    okg241x1x0f3Part303

end Sun273568.Panels
