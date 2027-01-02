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

/-- Subdivision tree `g241x0x0f2` for the panelg241x0x0 case. -/
noncomputable def g241x0x0f2 : Tree := (.split (.leaf [e241x0])
 (.split (.leaf [e241x0])
 (.leaf [e241x0])
 (.leaf [e241x32,e241x14,e241x30,e241x33])
 (.leaf [e241x0]))
 (.split (.leaf [e241x16])
 (.leaf [e241x32,e241x14,e241x30,e241x33])
 (.leaf [e241x16])
 (.leaf [e241x16]))
 (.leaf [e241x16]))
theorem okg241x0x0f2 : certify 241 ds241 48 false (0, 1, 3) (0, 1, 0) (1, 0, 1) g241x0x0f2 = true
  := by decide +kernel

end Sun273568.Panels
