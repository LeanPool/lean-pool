/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelMoves181

/-! # Panelg181x1x0 -/

@[expose] public section

namespace Sun273568.Panels

/-- Subdivision tree `g181x1x0f0` for the panelg181x1x0 case. -/
noncomputable def g181x1x0f0 : Tree := (.split (.split (.leaf [e181x0])
 (.leaf [e181x0])
 (.leaf [e181x0])
 (.leaf [e181x0]))
 (.split (.split (.leaf [e181x0])
 (.leaf [e181x1])
 (.leaf [e181x1])
 (.leaf [e181x0]))
 (.leaf [e181x1])
 (.leaf [e181x1])
 (.leaf [e181x0]))
 (.split (.leaf [e181x0])
 (.leaf [e181x1])
 (.leaf [e181x1])
 (.leaf [e181x2,e181x5,e181x6,e181x7,e181x8,e181x9,e181x1187,e181x15]))
 (.leaf [e181x0]))
theorem okg181x1x0f0 : certify 181 ds181 16 true (0, 1, 3) (1, 0, 0) (0, 1, 1) g181x1x0f0 = true
  := by decide +kernel

end Sun273568.Panels
