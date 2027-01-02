/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelMoves181

/-! # Panelg181x1x1 -/

@[expose] public section

namespace Sun273568.Panels

/-- Subdivision tree `g181x1x1f3` for the panelg181x1x1 case. -/
noncomputable def g181x1x1f3 : Tree := (.split (.split (.leaf [e181x1871])
 (.split (.leaf [e181x1393])
 (.leaf [e181x1394,e181x1398,e181x1401,e181x1408,e181x1827,e181x1404,e181x2857,e181x2858])
 (.leaf [e181x1394,e181x1398,e181x1881,e181x1401,e181x1408,e181x1827,e181x1404])
 (.leaf [e181x1393]))
 (.split (.leaf [e181x1393])
 (.leaf [e181x1394,e181x1398,e181x1881,e181x1401,e181x1408,e181x1827,e181x1404])
 (.leaf [e181x1394,e181x1398,e181x1881,e181x2824,e181x1401,e181x1408,e181x2254])
 (.leaf [e181x1393]))
 (.leaf [e181x1871]))
 (.split (.leaf [e181x1394,e181x1398,e181x1399,e181x1400,e181x1401,e181x1408,e181x1827])
 (.leaf [e181x1394,e181x1398,e181x1399,e181x1400,e181x1401,e181x1408,e181x1403])
 (.leaf [e181x1881,e181x1400,e181x1401,e181x1408,e181x1403])
 (.leaf [e181x1394,e181x1398,e181x1881,e181x1401,e181x1408,e181x1404,e181x2893,e181x2105]))
 (.split (.leaf [e181x1394,e181x1398,e181x1881,e181x1400,e181x1408,e181x1878,e181x1667,e181x2974])
 (.leaf [e181x1881,e181x1400,e181x1401,e181x1408,e181x1877])
 (.leaf [e181x1394,e181x1398,e181x1881,e181x1400,e181x1401,e181x1402,e181x1877])
 (.leaf [e181x1394,e181x1398,e181x1881,e181x1400,e181x1401,e181x1402,e181x2254]))
 (.split (.leaf [e181x1871])
 (.split (.leaf [e181x1871])
 (.leaf [e181x1394,e181x1398,e181x1881,e181x1400,e181x2297,e181x1408,e181x2254])
 (.leaf [e181x1394,e181x1398,e181x1881,e181x1400,e181x1408,e181x2254,e181x1878])
 (.leaf [e181x1871]))
 (.split (.leaf [e181x1871])
 (.leaf [e181x1394,e181x1398,e181x1881,e181x1400,e181x1408,e181x2254,e181x1878])
 (.leaf [e181x1394,e181x1398,e181x1881,e181x1400,e181x2254,e181x1878,e181x3007,e181x3041])
 (.leaf [e181x1871]))
 (.leaf [e181x1871])))
theorem okg181x1x1f3 : certify 181 ds181 16 true (0, 4, 4) (0, -1, 0) (1, 0, 1) g181x1x1f3 = true
  := by decide +kernel

end Sun273568.Panels
