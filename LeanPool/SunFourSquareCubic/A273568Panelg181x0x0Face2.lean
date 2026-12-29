/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelMoves181

/-! # Panelg181x0x0 -/

@[expose] public section

namespace Sun273568.Panels

/-- Subdivision tree `g181x0x0f2` for the panelg181x0x0 case. -/
noncomputable def g181x0x0f2 : Tree := (.split (.leaf [e181x0])
 (.split (.leaf [e181x0])
 (.leaf [e181x0])
 (.leaf [e181x32,e181x14,e181x30,e181x33])
 (.leaf [e181x0]))
 (.split (.leaf [e181x16])
 (.leaf [e181x32,e181x14,e181x30,e181x33])
 (.leaf [e181x16])
 (.leaf [e181x16]))
 (.leaf [e181x16]))
theorem okg181x0x0f2 : certify 181 ds181 32 false (0, 1, 3) (0, 1, 0) (1, 0, 1) g181x0x0f2 = true
  := by decide +kernel

end Sun273568.Panels
