/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelMoves181

/-! # Panelg181x0x4 -/

@[expose] public section

namespace Sun273568.Panels

/-- Subdivision tree `g181x0x4f4` for the panelg181x0x4 case. -/
noncomputable def g181x0x4f4 : Tree := (.split (.split (.split (.leaf [e181x7204])
 (.leaf [e181x1392])
 (.leaf [e181x7204])
 (.leaf [e181x7206,e181x7446,e181x2465,e181x1409,e181x2254,e181x7208]))
 (.leaf [e181x1871])
 (.leaf [e181x7443])
 (.split (.leaf [e181x2295,e181x7446,e181x2465,e181x7207,e181x2254,e181x7208])
 (.leaf [e181x1871])
 (.leaf [e181x7443])
 (.leaf [e181x7443])))
 (.leaf [e181x1871])
 (.leaf [e181x7443])
 (.split (.leaf [e181x7443])
 (.leaf [e181x7443])
 (.leaf [e181x7443])
 (.leaf [e181x7443])))
theorem okg181x0x4f4 : certify 181 ds181 32 false (3, 3, 5) (0, 0, 1) (1, 1, 0) g181x0x4f4 = true
  := by decide +kernel

end Sun273568.Panels
