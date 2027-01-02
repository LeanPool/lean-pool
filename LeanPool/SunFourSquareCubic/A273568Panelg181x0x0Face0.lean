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

/-- Subdivision tree `g181x0x0f0` for the panelg181x0x0 case. -/
noncomputable def g181x0x0f0 : Tree := (.split (.split (.leaf [e181x0])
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
 (.split (.leaf [e181x2,e181x3,e181x4,e181x5,e181x6,e181x7,e181x8,e181x9,e181x10])
 (.leaf [e181x2,e181x11,e181x5,e181x6,e181x7,e181x8,e181x12,e181x9,e181x13])
 (.leaf [e181x2,e181x14,e181x11,e181x5,e181x6,e181x7,e181x8,e181x13,e181x15])
 (.leaf [e181x2,e181x3,e181x4,e181x5,e181x6,e181x7,e181x8,e181x12,e181x9])))
 (.leaf [e181x0]))
theorem okg181x0x0f0 : certify 181 ds181 32 false (0, 1, 3) (1, 0, 0) (0, 1, 1) g181x0x0f0 = true
  := by decide +kernel

end Sun273568.Panels
