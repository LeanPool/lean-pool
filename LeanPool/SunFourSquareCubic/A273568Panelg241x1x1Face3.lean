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

/-- Subdivision tree `g241x1x1f3` for the panelg241x1x1 case. -/
noncomputable def g241x1x1f3 : Tree := (.split (.split (.leaf [e241x2045])
 (.split (.leaf [e241x1533])
 (.leaf [e241x1534,e241x1538,e241x1541,e241x1548,e241x2042,e241x1544,e241x4137,e241x3566])
 (.leaf [e241x1534,e241x1538,e241x2055,e241x1541,e241x1548,e241x2042,e241x1544])
 (.leaf [e241x1533]))
 (.split (.leaf [e241x1533])
 (.leaf [e241x1534,e241x1538,e241x2055,e241x1541,e241x1548,e241x2042,e241x1544])
 (.leaf [e241x1534,e241x1538,e241x2055,e241x3060,e241x1541,e241x1548,e241x2496])
 (.leaf [e241x1533]))
 (.leaf [e241x2045]))
 (.split (.leaf [e241x1534,e241x1538,e241x1539,e241x1540,e241x1541,e241x1548,e241x2042])
 (.leaf [e241x1534,e241x1538,e241x1539,e241x1540,e241x1541,e241x1548,e241x1543])
 (.leaf [e241x2055,e241x1540,e241x1541,e241x1548,e241x1543])
 (.leaf [e241x1534,e241x1538,e241x2055,e241x1541,e241x1548,e241x1544,e241x2305,e241x2306]))
 (.split (.leaf [e241x1534,e241x1538,e241x2055,e241x1540,e241x1548,e241x2052,e241x1828,e241x1827])
 (.leaf [e241x2055,e241x1540,e241x1541,e241x1548,e241x2051])
 (.leaf [e241x1534,e241x1538,e241x2055,e241x1540,e241x1541,e241x1542,e241x2051])
 (.leaf [e241x1534,e241x1538,e241x2055,e241x1540,e241x1541,e241x1542,e241x2496]))
 (.split (.leaf [e241x2045])
 (.split (.leaf [e241x2045])
 (.leaf [e241x1534,e241x1538,e241x2055,e241x1540,e241x2500,e241x1548,e241x2496])
 (.leaf [e241x1534,e241x1538,e241x2055,e241x1540,e241x1548,e241x2496,e241x2052])
 (.leaf [e241x2045]))
 (.split (.leaf [e241x2045])
 (.leaf [e241x1534,e241x1538,e241x2055,e241x1540,e241x1548,e241x2496,e241x2052])
 (.leaf [e241x1534,e241x1538,e241x2055,e241x1540,e241x2496,e241x2052,e241x3255,e241x4138])
 (.leaf [e241x2045]))
 (.leaf [e241x2045])))
theorem okg241x1x1f3 : certify 241 ds241 12 true (0, 4, 4) (0, -1, 0) (1, 0, 1) g241x1x1f3 = true
  := by decide +kernel

end Sun273568.Panels
