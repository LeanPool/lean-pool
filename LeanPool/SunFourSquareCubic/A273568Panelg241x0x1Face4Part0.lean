/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelSplit
public import LeanPool.SunFourSquareCubic.A273568Panelg241x0x1Face4Part00
public import LeanPool.SunFourSquareCubic.A273568Panelg241x0x1Face4Part01
public import LeanPool.SunFourSquareCubic.A273568Panelg241x0x1Face4Part02
public import LeanPool.SunFourSquareCubic.A273568Panelg241x0x1Face4Part03

/-! # Verified panel subdivision -/

@[expose] public section

namespace Sun273568.Panels

/-- Subdivision tree for one part of the geometric face. -/
noncomputable def g241x0x1f4Part0 : Tree :=
  .split g241x0x1f4Part00
    g241x0x1f4Part01
    g241x0x1f4Part02
    g241x0x1f4Part03

theorem okg241x0x1f4Part0 :
    certify 241 ds241 48 false (0, 4, 4) (1, 1, 2) (1, 1, 0) g241x0x1f4Part0 = true := by
  unfold g241x0x1f4Part0
  exact certify_split_of_true
    okg241x0x1f4Part00
    okg241x0x1f4Part01
    okg241x0x1f4Part02
    okg241x0x1f4Part03

end Sun273568.Panels
