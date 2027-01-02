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

/-- Subdivision tree `g181x0x0f1` for the panelg181x0x0 case. -/
noncomputable def g181x0x0f1 : Tree := (.split (.split (.leaf [e181x16])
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
 (.split (.leaf [e181x18,e181x19,e181x20,e181x21,e181x22,e181x23,e181x24,e181x25,e181x26])
 (.leaf [e181x27,e181x20,e181x21,e181x22,e181x23,e181x24,e181x28,e181x29,e181x25])
 (.leaf [e181x27,e181x30,e181x20,e181x21,e181x22,e181x23,e181x24,e181x29,e181x31])
 (.leaf [e181x18,e181x19,e181x20,e181x21,e181x22,e181x23,e181x24,e181x28,e181x25])))
 (.leaf [e181x16]))
theorem okg181x0x0f1 : certify 181 ds181 32 false (0, 1, 3) (-1, 0, 0) (0, 1, 1) g181x0x0f1 =
  true := by decide +kernel

end Sun273568.Panels
