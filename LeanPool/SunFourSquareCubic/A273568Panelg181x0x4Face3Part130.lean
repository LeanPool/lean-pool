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
noncomputable def g181x0x4f3Part130 : Tree :=
  (.split (.leaf [e181x7443])
 (.leaf [e181x1879, e181x7986, e181x1398, e181x1399, e181x1401, e181x1408, e181x1403, e181x7208,
   e181x2859])
 (.split (.leaf [e181x7443])
 (.leaf [e181x1879, e181x7986, e181x1398, e181x1399, e181x1401, e181x1408, e181x1403, e181x7208,
   e181x2859])
 (.leaf [e181x7443])
 (.leaf [e181x7443]))
 (.leaf [e181x7443]))

theorem okg181x0x4f3Part130 :
    certify 181 ds181 32 false (3, 3, 5) (3, -8, -1) (1, 0, 1) g181x0x4f3Part130 = true := by
  decide +kernel

end Sun273568.Panels
