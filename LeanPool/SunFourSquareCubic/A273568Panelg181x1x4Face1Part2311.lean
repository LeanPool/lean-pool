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
noncomputable def g181x1x4f1Part2311 : Tree :=
  (.leaf [e181x1875,e181x7444,e181x1398,e181x7445,e181x7612,e181x1401,e181x7447,e181x7449])

theorem okg181x1x4f1Part2311 :
    certify 181 ds181 16 true (3, 3, 5) (-16, 1, -7) (0, 1, 1) g181x1x4f1Part2311 = true := by
  decide +kernel

end Sun273568.Panels
