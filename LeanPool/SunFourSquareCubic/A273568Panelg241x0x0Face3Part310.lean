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
noncomputable def g241x0x0f3Part310 : Tree :=
  (.leaf [e241x34,e241x19,e241x3,e241x35])

theorem okg241x0x0f3Part310 :
    certify 241 ds241 48 false (0, 1, 3) (-1, -8, 3) (1, 0, 1) g241x0x0f3Part310 = true := by
  decide +kernel

end Sun273568.Panels
