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
noncomputable def g241x1x0f3Part33 : Tree :=
  (.split (.leaf [e241x16])
 (.leaf [e241x16])
 (.leaf [e241x16])
 (.leaf [e241x16]))

theorem okg241x1x0f3Part33 :
    certify 241 ds241 12 true (0, 1, 3) (-3, -4, 3) (1, 0, 1) g241x1x0f3Part33 = true := by
  decide +kernel

end Sun273568.Panels
