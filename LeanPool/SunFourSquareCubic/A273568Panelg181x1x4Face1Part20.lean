/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelMoves181

/-! # Panel subdivision certificate -/

@[expose] public section

namespace Sun273568.Panels

/-- Subdivision tree for one part of the geometric face. -/
noncomputable def g181x1x4f1Part20 : Tree :=
  (.split (.leaf [e181x1392])
 (.leaf [e181x7722,e181x1875,e181x7444,e181x7445,e181x7612,e181x7447,e181x7449,e181x7724])
 (.leaf [e181x1392])
 (.leaf [e181x7722,e181x1875,e181x7444,e181x2295,e181x7612,e181x7447,e181x7449,e181x7723]))

theorem okg181x1x4f1Part20 :
    certify 181 ds181 16 true (3, 3, 5) (-4, 3, -1) (0, 1, 1) g181x1x4f1Part20 = true := by
  decide +kernel

end Sun273568.Panels
