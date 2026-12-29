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
noncomputable def g181x1x3f1Part03 : Tree :=
  (.leaf [e181x5978,e181x5979,e181x5495,e181x4408,e181x5980,e181x4118])

theorem okg181x1x3f1Part03 :
    certify 181 ds181 16 true (2, 5, 5) (-4, 1, 3) (0, 1, 1) g181x1x3f1Part03 = true := by
  decide +kernel

end Sun273568.Panels
