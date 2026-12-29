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

/-- Subdivision tree `g241x0x0f5` for the panelg241x0x0 case. -/
noncomputable def g241x0x0f5 : Tree := (.split (.leaf [e241x1])
 (.split (.leaf [e241x1])
 (.leaf [e241x1])
 (.leaf [e241x1])
 (.leaf [e241x1]))
 (.leaf [e241x17])
 (.split (.leaf [e241x17])
 (.leaf [e241x1])
 (.leaf [e241x17])
 (.leaf [e241x17])))
theorem okg241x0x0f5 : certify 241 ds241 48 false (0, 1, 3) (0, 0, -1) (1, 1, 0) g241x0x0f5 =
  true := by decide +kernel

end Sun273568.Panels
