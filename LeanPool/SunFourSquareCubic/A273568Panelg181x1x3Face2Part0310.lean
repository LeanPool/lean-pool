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
noncomputable def g181x1x3f2Part0310 : Tree :=
  (.leaf [e181x5827,e181x3701,e181x5828,e181x4351])

theorem okg181x1x3f2Part0310 :
    certify 181 ds181 16 true (2, 5, 5) (7, 16, 11) (1, 0, 1) g181x1x3f2Part0310 = true := by
  decide +kernel

end Sun273568.Panels
