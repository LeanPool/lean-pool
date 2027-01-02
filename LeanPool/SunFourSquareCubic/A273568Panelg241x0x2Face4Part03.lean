/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelSplit
public import LeanPool.SunFourSquareCubic.A273568Panelg241x0x2Face4Part030
public import LeanPool.SunFourSquareCubic.A273568Panelg241x0x2Face4Part031
public import LeanPool.SunFourSquareCubic.A273568Panelg241x0x2Face4Part032
public import LeanPool.SunFourSquareCubic.A273568Panelg241x0x2Face4Part033

/-! # Verified panel subdivision -/

@[expose] public section

namespace Sun273568.Panels

/-- Subdivision tree for one part of the geometric face. -/
noncomputable def g241x0x2f4Part03 : Tree :=
  .split g241x0x2f4Part030
    g241x0x2f4Part031
    g241x0x2f4Part032
    g241x0x2f4Part033

theorem okg241x0x2f4Part03 :
    certify 241 ds241 48 false (1, 2, 4) (1, 1, 4) (1, 1, 0) g241x0x2f4Part03 = true := by
  unfold g241x0x2f4Part03
  exact certify_split_of_true
    okg241x0x2f4Part030
    okg241x0x2f4Part031
    okg241x0x2f4Part032
    okg241x0x2f4Part033

end Sun273568.Panels
