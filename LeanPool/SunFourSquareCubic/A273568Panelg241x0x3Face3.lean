/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelMoves241

/-! # Panelg241x0x3 -/

@[expose] public section

namespace Sun273568.Panels

/-- Subdivision tree `g241x0x3f3` for the panelg241x0x3 case. -/
noncomputable def g241x0x3f3 : Tree := (.split (.leaf [e241x4414])
 (.split (.leaf [e241x4414])
 (.leaf [e241x4414])
 (.leaf [e241x7668])
 (.leaf [e241x4414]))
 (.leaf [e241x7668])
 (.split (.leaf [e241x7668])
 (.leaf [e241x7668])
 (.leaf [e241x7668])
 (.leaf [e241x7668])))
theorem okg241x0x3f3 : certify 241 ds241 48 false (2, 5, 5) (0, -1, 0) (1, 0, 1) g241x0x3f3 =
  true := by decide +kernel

end Sun273568.Panels
