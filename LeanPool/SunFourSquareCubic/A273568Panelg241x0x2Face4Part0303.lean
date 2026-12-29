/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelSplit
public import LeanPool.SunFourSquareCubic.A273568Panelg241x0x2Face4Part03030
public import LeanPool.SunFourSquareCubic.A273568Panelg241x0x2Face4Part03031
public import LeanPool.SunFourSquareCubic.A273568Panelg241x0x2Face4Part03032
public import LeanPool.SunFourSquareCubic.A273568Panelg241x0x2Face4Part03033

/-! # Verified panel subdivision -/

@[expose] public section

namespace Sun273568.Panels

/-- Subdivision tree for one part of the geometric face. -/
noncomputable def g241x0x2f4Part0303 : Tree :=
  .split g241x0x2f4Part03030
    g241x0x2f4Part03031
    g241x0x2f4Part03032
    g241x0x2f4Part03033

theorem okg241x0x2f4Part0303 :
    certify 241 ds241 48 false (1, 2, 4) (5, 5, 16) (1, 1, 0) g241x0x2f4Part0303 = true := by
  unfold g241x0x2f4Part0303
  exact certify_split_of_true
    okg241x0x2f4Part03030
    okg241x0x2f4Part03031
    okg241x0x2f4Part03032
    okg241x0x2f4Part03033

end Sun273568.Panels
