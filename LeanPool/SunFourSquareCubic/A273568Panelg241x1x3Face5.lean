/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelMoves241

/-! # Panelg241x1x3 -/

@[expose] public section

namespace Sun273568.Panels

/-- Subdivision tree `g241x1x3f5` for the panelg241x1x3 case. -/
noncomputable def g241x1x3f5 : Tree := (.split (.leaf [e241x6965])
 (.split (.leaf [e241x6965])
 (.leaf [e241x6965])
 (.leaf [e241x6965])
 (.leaf [e241x4860]))
 (.split (.leaf [e241x4860])
 (.leaf [e241x4860])
 (.leaf [e241x4860])
 (.leaf [e241x4860]))
 (.leaf [e241x4860]))
theorem okg241x1x3f5 : certify 241 ds241 12 true (2, 5, 5) (0, 0, -1) (1, 1, 0) g241x1x3f5 = true
  := by decide +kernel

end Sun273568.Panels
