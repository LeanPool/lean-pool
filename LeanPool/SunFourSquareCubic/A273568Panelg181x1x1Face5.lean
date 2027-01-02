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

/-- Subdivision tree `g181x1x1f5` for the panelg181x1x1 case. -/
noncomputable def g181x1x1f5 : Tree := (.split (.split (.leaf [e181x1870])
 (.split (.leaf [e181x1392])
 (.leaf [e181x1879,e181x1405,e181x1407,e181x1409,e181x1403,e181x1625,e181x3370,e181x3371])
 (.leaf [e181x1392])
 (.leaf [e181x1879,e181x1405,e181x1882,e181x1407,e181x1409,e181x1403,e181x1625]))
 (.leaf [e181x1870])
 (.split (.leaf [e181x1392])
 (.leaf [e181x1879,e181x1405,e181x1882,e181x1407,e181x1409,e181x1403,e181x1625])
 (.leaf [e181x1392])
 (.leaf [e181x1879,e181x1405,e181x1883,e181x1882,e181x1407,e181x1409,e181x2068])))
 (.split (.leaf [e181x1394,e181x1405,e181x1399,e181x1400,e181x1407,e181x1409,e181x1403])
 (.leaf [e181x1394,e181x1405,e181x1399,e181x1400,e181x1407,e181x1402,e181x1403])
 (.leaf [e181x1879,e181x1405,e181x1882,e181x1407,e181x1402,e181x1403,e181x2231,e181x2858])
 (.leaf [e181x1399,e181x1882,e181x1407,e181x1402,e181x1403]))
 (.split (.leaf [e181x1870])
 (.split (.leaf [e181x1870])
 (.leaf [e181x1879,e181x1405,e181x1883,e181x1882,e181x1407,e181x1409,e181x2068])
 (.leaf [e181x1870])
 (.leaf [e181x1879,e181x1405,e181x1883,e181x1882,e181x1407,e181x1877,e181x2068]))
 (.leaf [e181x1870])
 (.split (.leaf [e181x1870])
 (.leaf [e181x1879,e181x1405,e181x1883,e181x1882,e181x1407,e181x1877,e181x2068])
 (.leaf [e181x1870])
 (.leaf [e181x1879,e181x1405,e181x1883,e181x1882,e181x1877,e181x2068,e181x3535,e181x2974])))
 (.split (.leaf [e181x1879,e181x1405,e181x1399,e181x1882,e181x1407,e181x1877,e181x3040,e181x1803])
 (.leaf [e181x1399,e181x1882,e181x1407,e181x1402,e181x1877])
 (.leaf [e181x1879,e181x1398,e181x1883,e181x1882,e181x1401,e181x1402,e181x1877])
 (.leaf [e181x1879,e181x1398,e181x1399,e181x1882,e181x1401,e181x1402,e181x1877])))
theorem okg181x1x1f5 : certify 181 ds181 16 true (0, 4, 4) (0, 0, -1) (1, 1, 0) g181x1x1f5 = true
  := by decide +kernel

end Sun273568.Panels
