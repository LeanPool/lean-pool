/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelMoves181

/-! # Panel subdivision certificate -/

@[expose] public section

namespace Sun273568.Panels

/-- Subdivision tree for one part of the geometric face. -/
noncomputable def g181x0x3f1Part323 : Tree :=
  (.leaf [e181x6341])

theorem okg181x0x3f1Part323 :
    certify 181 ds181 32 false (2, 5, 5) (-8, -3, 3) (0, 1, 1) g181x0x3f1Part323 = true := by
  decide +kernel

end Sun273568.Panels
