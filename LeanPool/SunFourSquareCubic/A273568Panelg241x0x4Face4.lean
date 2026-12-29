/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelMoves241

/-! # Panelg241x0x4 -/

@[expose] public section

namespace Sun273568.Panels

/-- Subdivision tree `g241x0x4f4` for the panelg241x0x4 case. -/
noncomputable def g241x0x4f4 : Tree := (.split (.split (.split (.leaf [e241x8834])
 (.leaf [e241x1532])
 (.leaf [e241x8834])
 (.leaf [e241x8835,e241x9041,e241x2502,e241x1549,e241x2496,e241x8838]))
 (.leaf [e241x2045])
 (.leaf [e241x9038])
 (.split (.leaf [e241x2498,e241x9041,e241x2502,e241x8836,e241x2496,e241x8838])
 (.leaf [e241x2045])
 (.leaf [e241x9038])
 (.leaf [e241x9038])))
 (.leaf [e241x2045])
 (.leaf [e241x9038])
 (.split (.leaf [e241x9038])
 (.leaf [e241x9038])
 (.leaf [e241x9038])
 (.leaf [e241x9038])))
theorem okg241x0x4f4 : certify 241 ds241 48 false (3, 3, 5) (0, 0, 1) (1, 1, 0) g241x0x4f4 = true
  := by decide +kernel

end Sun273568.Panels
