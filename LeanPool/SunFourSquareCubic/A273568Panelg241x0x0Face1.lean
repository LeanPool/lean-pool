/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelMoves241

/-! # Panelg241x0x0 -/

@[expose] public section

namespace Sun273568.Panels

/-- Subdivision tree `g241x0x0f1` for the panelg241x0x0 case. -/
noncomputable def g241x0x0f1 : Tree := (.split (.split (.leaf [e241x16])
 (.leaf [e241x16])
 (.leaf [e241x16])
 (.leaf [e241x16]))
 (.split (.split (.leaf [e241x16])
 (.leaf [e241x17])
 (.leaf [e241x17])
 (.leaf [e241x16]))
 (.leaf [e241x17])
 (.leaf [e241x17])
 (.leaf [e241x16]))
 (.split (.leaf [e241x16])
 (.leaf [e241x17])
 (.leaf [e241x17])
 (.split (.leaf [e241x18,e241x19,e241x20,e241x21,e241x22,e241x23,e241x24,e241x25,e241x26])
 (.leaf [e241x27,e241x20,e241x21,e241x22,e241x23,e241x24,e241x28,e241x29,e241x25])
 (.leaf [e241x27,e241x30,e241x20,e241x21,e241x22,e241x23,e241x24,e241x29,e241x31])
 (.leaf [e241x18,e241x19,e241x20,e241x21,e241x22,e241x23,e241x24,e241x28,e241x25])))
 (.leaf [e241x16]))
theorem okg241x0x0f1 : certify 241 ds241 48 false (0, 1, 3) (-1, 0, 0) (0, 1, 1) g241x0x0f1 =
  true := by decide +kernel

end Sun273568.Panels
