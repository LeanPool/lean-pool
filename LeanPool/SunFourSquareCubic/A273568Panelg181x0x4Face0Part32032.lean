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
noncomputable def g181x0x4f0Part32032 : Tree :=
  (.leaf [e181x1392])

theorem okg181x0x4f0Part32032 :
    certify 181 ds181 32 false (3, 3, 5) (32, -5, 13) (0, 1, 1) g181x0x4f0Part32032 = true := by
  decide +kernel

end Sun273568.Panels
