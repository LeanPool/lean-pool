/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelSplit
public import LeanPool.SunFourSquareCubic.A273568Panelg241x0x2Face4Part0300
public import LeanPool.SunFourSquareCubic.A273568Panelg241x0x2Face4Part0301
public import LeanPool.SunFourSquareCubic.A273568Panelg241x0x2Face4Part0302
public import LeanPool.SunFourSquareCubic.A273568Panelg241x0x2Face4Part0303

/-! # Verified panel subdivision -/

@[expose] public section

namespace Sun273568.Panels

/-- Subdivision tree for one part of the geometric face. -/
noncomputable def g241x0x2f4Part030 : Tree :=
  .split g241x0x2f4Part0300
    g241x0x2f4Part0301
    g241x0x2f4Part0302
    g241x0x2f4Part0303

theorem okg241x0x2f4Part030 :
    certify 241 ds241 48 false (1, 2, 4) (3, 3, 8) (1, 1, 0) g241x0x2f4Part030 = true := by
  unfold g241x0x2f4Part030
  exact certify_split_of_true
    okg241x0x2f4Part0300
    okg241x0x2f4Part0301
    okg241x0x2f4Part0302
    okg241x0x2f4Part0303

end Sun273568.Panels
