/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelMoves241

/-! # Panel subdivision certificate -/

@[expose] public section

namespace Sun273568.Panels

/-- Subdivision tree for one part of the geometric face. -/
noncomputable def g241x0x4f5Part3 : Tree :=
  (.split (.split (.leaf [e241x2053,e241x1539,e241x2056,e241x8841,e241x9042,e241x8837,e241x1826])
 (.leaf [e241x2053,e241x1539,e241x2056,e241x1541,e241x9042,e241x8837,e241x9044])
 (.leaf [e241x2053,e241x1539,e241x2056,e241x1541,e241x9042,e241x8837,e241x9044])
 (.leaf [e241x2053,e241x1539,e241x2056,e241x1541,e241x9042,e241x8837,e241x9044]))
 (.leaf [e241x9323,e241x9039,e241x1539,e241x2056,e241x1541,e241x9042,e241x8837,e241x9044])
 (.leaf [e241x2053,e241x1538,e241x1539,e241x2056,e241x1541,e241x9042,e241x8837,e241x9044])
 (.leaf [e241x2053, e241x9039, e241x1538, e241x1539, e241x2056, e241x1541, e241x9042, e241x8837,
   e241x9044]))

theorem okg241x0x4f5Part3 :
    certify 241 ds241 48 false (3, 3, 5) (-1, -1, -2) (1, 1, 0) g241x0x4f5Part3 = true := by
  decide +kernel

end Sun273568.Panels
