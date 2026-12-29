/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelMoves241

/-! # Panel subdivision certificate -/

@[expose] public section

namespace Sun273568.Panels

/-- Subdivision tree for one part of the geometric face. -/
noncomputable def g241x0x3f1Part01 : Tree :=
  (.leaf [e241x4908, e241x7206, e241x7207, e241x6430, e241x7389, e241x5356, e241x7390, e241x7391,
   e241x7392, e241x7393])

theorem okg241x0x3f1Part01 :
    certify 241 ds241 48 false (2, 5, 5) (-4, 1, 1) (0, 1, 1) g241x0x3f1Part01 = true := by
  decide +kernel

end Sun273568.Panels
