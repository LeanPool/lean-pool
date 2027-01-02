/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelMoves181

/-! # Panelg181x1x2 -/

@[expose] public section

namespace Sun273568.Panels

/-- Subdivision tree `g181x1x2f0` for the panelg181x1x2 case. -/
noncomputable def g181x1x2f0 : Tree := (.split (.leaf [e181x3699])
 (.split (.leaf [e181x3711,e181x3703,e181x3704,e181x3705,e181x3706,e181x3707])
 (.leaf [e181x3710])
 (.leaf [e181x3711,e181x3703,e181x3704,e181x3706,e181x3707,e181x3713])
 (.leaf [e181x3699]))
 (.split (.leaf [e181x3699])
 (.leaf [e181x3711,e181x3703,e181x3704,e181x3967,e181x3707,e181x3968])
 (.leaf [e181x3711,e181x4059,e181x4410,e181x3967,e181x5451,e181x3968])
 (.leaf [e181x3711,e181x4059,e181x3704,e181x3705,e181x3967,e181x4109,e181x4110,e181x4111]))
 (.split (.leaf [e181x3699])
 (.leaf [e181x3699])
 (.leaf [e181x3699])
 (.leaf [e181x3699])))
theorem okg181x1x2f0 : certify 181 ds181 16 true (1, 2, 4) (1, 0, 0) (0, 1, 1) g181x1x2f0 = true
  := by decide +kernel

end Sun273568.Panels
