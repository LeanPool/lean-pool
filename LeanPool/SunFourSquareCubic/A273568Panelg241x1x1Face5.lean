/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelMoves241

/-! # Panelg241x1x1 -/

@[expose] public section

namespace Sun273568.Panels

/-- Subdivision tree `g241x1x1f5` for the panelg241x1x1 case. -/
noncomputable def g241x1x1f5 : Tree := (.split (.split (.leaf [e241x2044])
 (.split (.leaf [e241x1532])
 (.leaf [e241x2053,e241x1545,e241x1547,e241x1549,e241x1543,e241x1826,e241x3565,e241x4412])
 (.leaf [e241x1532])
 (.leaf [e241x2053,e241x1545,e241x2056,e241x1547,e241x1549,e241x1543,e241x1826]))
 (.leaf [e241x2044])
 (.split (.leaf [e241x1532])
 (.leaf [e241x2053,e241x1545,e241x2056,e241x1547,e241x1549,e241x1543,e241x1826])
 (.leaf [e241x1532])
 (.leaf [e241x2053,e241x1545,e241x2057,e241x2056,e241x1547,e241x1549,e241x2304])))
 (.split (.leaf [e241x1534,e241x1545,e241x1539,e241x1540,e241x1547,e241x1549,e241x1543])
 (.leaf [e241x1534,e241x1545,e241x1539,e241x1540,e241x1547,e241x1542,e241x1543])
 (.leaf [e241x2053,e241x1545,e241x2056,e241x1547,e241x1542,e241x1543,e241x2463,e241x2497])
 (.leaf [e241x1539,e241x2056,e241x1547,e241x1542,e241x1543]))
 (.split (.leaf [e241x2044])
 (.split (.leaf [e241x2044])
 (.leaf [e241x2053,e241x1545,e241x2057,e241x2056,e241x1547,e241x1549,e241x2304])
 (.leaf [e241x2044])
 (.leaf [e241x2053,e241x1545,e241x2057,e241x2056,e241x1547,e241x2051,e241x2304]))
 (.leaf [e241x2044])
 (.split (.leaf [e241x2044])
 (.leaf [e241x2053,e241x1545,e241x2057,e241x2056,e241x1547,e241x2051,e241x2304])
 (.leaf [e241x2044])
 (.leaf [e241x2053,e241x1545,e241x2057,e241x2056,e241x2051,e241x2304,e241x4413,e241x3220])))
 (.split (.leaf [e241x2053,e241x1545,e241x1539,e241x2056,e241x1547,e241x2051,e241x2043,e241x2006])
 (.leaf [e241x1539,e241x2056,e241x1547,e241x1542,e241x2051])
 (.leaf [e241x2053,e241x1538,e241x2057,e241x2056,e241x1541,e241x1542,e241x2051])
 (.leaf [e241x2053,e241x1538,e241x1539,e241x2056,e241x1541,e241x1542,e241x2051])))
theorem okg241x1x1f5 : certify 241 ds241 12 true (0, 4, 4) (0, 0, -1) (1, 1, 0) g241x1x1f5 = true
  := by decide +kernel

end Sun273568.Panels
