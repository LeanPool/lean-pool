/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelMoves181

/-! # Panelg181x0x3 -/

@[expose] public section

namespace Sun273568.Panels

/-- Subdivision tree `g181x0x3f5` for the panelg181x0x3 case. -/
noncomputable def g181x0x3f5 : Tree := (.split (.leaf [e181x5826])
 (.split (.leaf [e181x5826])
 (.leaf [e181x5826])
 (.leaf [e181x5826])
 (.leaf [e181x4058]))
 (.split (.leaf [e181x4058])
 (.leaf [e181x4058])
 (.leaf [e181x4058])
 (.leaf [e181x4058]))
 (.leaf [e181x4058]))
theorem okg181x0x3f5 : certify 181 ds181 32 false (2, 5, 5) (0, 0, -1) (1, 1, 0) g181x0x3f5 =
  true := by decide +kernel

end Sun273568.Panels
