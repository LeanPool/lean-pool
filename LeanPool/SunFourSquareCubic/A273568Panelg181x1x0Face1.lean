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

/-- Subdivision tree `g181x1x0f1` for the panelg181x1x0 case. -/
noncomputable def g181x1x0f1 : Tree := (.split (.split (.leaf [e181x16])
 (.leaf [e181x16])
 (.leaf [e181x16])
 (.leaf [e181x16]))
 (.split (.split (.leaf [e181x16])
 (.leaf [e181x17])
 (.leaf [e181x17])
 (.leaf [e181x16]))
 (.leaf [e181x17])
 (.leaf [e181x17])
 (.leaf [e181x16]))
 (.split (.leaf [e181x16])
 (.leaf [e181x17])
 (.leaf [e181x17])
 (.leaf [e181x20,e181x21,e181x22,e181x23,e181x24,e181x31,e181x1188,e181x25]))
 (.leaf [e181x16]))
theorem okg181x1x0f1 : certify 181 ds181 16 true (0, 1, 3) (-1, 0, 0) (0, 1, 1) g181x1x0f1 = true
  := by decide +kernel

end Sun273568.Panels
