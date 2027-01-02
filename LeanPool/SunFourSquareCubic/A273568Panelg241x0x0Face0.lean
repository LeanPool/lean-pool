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

/-- Subdivision tree `g241x0x0f0` for the panelg241x0x0 case. -/
noncomputable def g241x0x0f0 : Tree := (.split (.split (.leaf [e241x0])
 (.leaf [e241x0])
 (.leaf [e241x0])
 (.leaf [e241x0]))
 (.split (.split (.leaf [e241x0])
 (.leaf [e241x1])
 (.leaf [e241x1])
 (.leaf [e241x0]))
 (.leaf [e241x1])
 (.leaf [e241x1])
 (.leaf [e241x0]))
 (.split (.leaf [e241x0])
 (.leaf [e241x1])
 (.leaf [e241x1])
 (.split (.leaf [e241x2,e241x3,e241x4,e241x5,e241x6,e241x7,e241x8,e241x9,e241x10])
 (.leaf [e241x2,e241x11,e241x5,e241x6,e241x7,e241x8,e241x12,e241x9,e241x13])
 (.leaf [e241x2,e241x14,e241x11,e241x5,e241x6,e241x7,e241x8,e241x13,e241x15])
 (.leaf [e241x2,e241x3,e241x4,e241x5,e241x6,e241x7,e241x8,e241x12,e241x9])))
 (.leaf [e241x0]))
theorem okg241x0x0f0 : certify 241 ds241 48 false (0, 1, 3) (1, 0, 0) (0, 1, 1) g241x0x0f0 = true
  := by decide +kernel

end Sun273568.Panels
