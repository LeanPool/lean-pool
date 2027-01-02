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
noncomputable def g181x0x3f1Part20 : Tree :=
  (.split (.leaf [e181x4114,e181x5979,e181x5495,e181x6136,e181x6161,e181x5980,e181x6346])
 (.leaf [e181x4058])
 (.leaf [e181x4058])
 (.split (.leaf [e181x4114,e181x5978,e181x5979,e181x5495,e181x6136,e181x4408,e181x5980,e181x6346])
 (.leaf [e181x4058])
 (.leaf [e181x4058])
 (.leaf [e181x4114, e181x5978, e181x5979, e181x5495, e181x6136, e181x4408, e181x5980, e181x6138,
   e181x6140])))

theorem okg181x0x3f1Part20 :
    certify 181 ds181 32 false (2, 5, 5) (-4, 3, -1) (0, 1, 1) g181x0x3f1Part20 = true := by
  decide +kernel

end Sun273568.Panels
