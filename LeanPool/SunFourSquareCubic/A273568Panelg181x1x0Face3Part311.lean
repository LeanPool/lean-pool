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
noncomputable def g181x1x0f3Part311 : Tree :=
  (.leaf [e181x34,e181x19,e181x3,e181x35])

theorem okg181x1x0f3Part311 :
    certify 181 ds181 16 true (0, 1, 3) (-1, -8, 1) (1, 0, 1) g181x1x0f3Part311 = true := by
  decide +kernel

end Sun273568.Panels
