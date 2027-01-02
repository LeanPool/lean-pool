/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelMoves241

/-! # Panelg241x1x4 -/

@[expose] public section

namespace Sun273568.Panels

/-- Subdivision tree `g241x1x4f4` for the panelg241x1x4 case. -/
noncomputable def g241x1x4f4 : Tree := (.split (.split (.split (.leaf [e241x8834])
 (.leaf [e241x1532])
 (.leaf [e241x8834])
 (.leaf [e241x8835,e241x9041,e241x2502,e241x1549,e241x2496]))
 (.leaf [e241x2045])
 (.leaf [e241x9038])
 (.leaf [e241x9041,e241x2502,e241x2496,e241x8838,e241x10092,e241x10634,e241x10635,e241x10636]))
 (.leaf [e241x2045])
 (.leaf [e241x9038])
 (.split (.leaf [e241x9038])
 (.leaf [e241x9038])
 (.leaf [e241x9038])
 (.leaf [e241x9038])))
theorem okg241x1x4f4 : certify 241 ds241 12 true (3, 3, 5) (0, 0, 1) (1, 1, 0) g241x1x4f4 = true
  := by decide +kernel

end Sun273568.Panels
