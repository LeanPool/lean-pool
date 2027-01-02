/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelMoves241

/-! # Panelg241x1x2 -/

@[expose] public section

namespace Sun273568.Panels

/-- Subdivision tree `g241x1x2f0` for the panelg241x1x2 case. -/
noncomputable def g241x1x2f0 : Tree := (.split (.leaf [e241x4414])
 (.split (.leaf [e241x4426,e241x4418,e241x4419,e241x4420,e241x4421,e241x4422])
 (.leaf [e241x4425])
 (.leaf [e241x4426,e241x4418,e241x4419,e241x4421,e241x4422,e241x4428])
 (.leaf [e241x4414]))
 (.split (.leaf [e241x4414])
 (.leaf [e241x4426,e241x4418,e241x4419,e241x4676,e241x4422,e241x4670])
 (.leaf [e241x4426,e241x4861,e241x5358,e241x4676,e241x4670,e241x4903,e241x4672,e241x4905])
 (.leaf [e241x4426,e241x4861,e241x4419,e241x4420,e241x4676,e241x4903,e241x4904,e241x4905]))
 (.split (.leaf [e241x4414])
 (.leaf [e241x4414])
 (.leaf [e241x4414])
 (.leaf [e241x4414])))
theorem okg241x1x2f0 : certify 241 ds241 12 true (1, 2, 4) (1, 0, 0) (0, 1, 1) g241x1x2f0 = true
  := by decide +kernel

end Sun273568.Panels
