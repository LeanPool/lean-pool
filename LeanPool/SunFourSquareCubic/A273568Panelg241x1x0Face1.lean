/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelMoves241

/-! # Panelg241x1x0 -/

@[expose] public section

namespace Sun273568.Panels

/-- Subdivision tree `g241x1x0f1` for the panelg241x1x0 case. -/
noncomputable def g241x1x0f1 : Tree := (.split (.split (.leaf [e241x16])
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
 (.leaf [e241x20,e241x21,e241x22,e241x23,e241x24,e241x31,e241x829,e241x26]))
 (.leaf [e241x16]))
theorem okg241x1x0f1 : certify 241 ds241 12 true (0, 1, 3) (-1, 0, 0) (0, 1, 1) g241x1x0f1 = true
  := by decide +kernel

end Sun273568.Panels
