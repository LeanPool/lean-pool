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
noncomputable def g181x0x4f3Part1321 : Tree :=
  (.split (.leaf [e181x7986, e181x7444, e181x1398, e181x1399, e181x1401, e181x1408, e181x1403,
   e181x7449, e181x2580])
 (.leaf [e181x7722,e181x7986,e181x7444,e181x1398])
 (.leaf [e181x7722,e181x7986,e181x7444,e181x1398])
 (.leaf [e181x7722,e181x7986,e181x7444,e181x1398]))

theorem okg181x0x4f3Part1321 :
    certify 181 ds181 32 false (3, 3, 5) (3, -16, -7) (1, 0, 1) g181x0x4f3Part1321 = true := by
  decide +kernel

end Sun273568.Panels
