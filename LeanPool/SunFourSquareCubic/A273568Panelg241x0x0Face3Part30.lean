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
noncomputable def g241x0x0f3Part30 : Tree :=
  (.split (.leaf [e241x2,e241x369,e241x293,e241x35])
 (.leaf [e241x2,e241x369,e241x293,e241x35])
 (.split (.leaf [e241x18,e241x369,e241x293,e241x35])
 (.split (.leaf [e241x34,e241x369,e241x293,e241x35])
 (.leaf [e241x34,e241x369,e241x293,e241x35])
 (.leaf [e241x18,e241x369,e241x293,e241x35])
 (.leaf [e241x18,e241x369,e241x293,e241x35]))
 (.leaf [e241x18,e241x369,e241x293,e241x35])
 (.leaf [e241x18,e241x369,e241x293,e241x35]))
 (.leaf [e241x18,e241x369,e241x293,e241x35]))

theorem okg241x0x0f3Part30 :
    certify 241 ds241 48 false (0, 1, 3) (-1, -4, 3) (1, 0, 1) g241x0x0f3Part30 = true := by
  decide +kernel

end Sun273568.Panels
