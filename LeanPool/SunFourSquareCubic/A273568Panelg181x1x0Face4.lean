/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelMoves181

/-! # Panelg181x1x0 -/

@[expose] public section

namespace Sun273568.Panels

/-- Subdivision tree `g181x1x0f4` for the panelg181x1x0 case. -/
noncomputable def g181x1x0f4 : Tree := (.split (.split (.leaf [e181x0])
 (.leaf [e181x0])
 (.leaf [e181x435,e181x258,e181x5,e181x6,e181x22,e181x23,e181x769,e181x770])
 (.split (.leaf [e181x0])
 (.leaf [e181x0])
 (.leaf [e181x435,e181x258,e181x5,e181x6,e181x22,e181x23,e181x959])
 (.leaf [e181x435,e181x258,e181x5,e181x6,e181x22,e181x23,e181x959])))
 (.split (.leaf [e181x0])
 (.leaf [e181x0])
 (.split (.leaf [e181x435,e181x258,e181x4,e181x5,e181x6,e181x436,e181x8,e181x959])
 (.leaf [e181x435,e181x258,e181x4,e181x259,e181x36,e181x436,e181x8,e181x959])
 (.leaf [e181x435,e181x258,e181x5,e181x6,e181x436,e181x959,e181x769,e181x770])
 (.leaf [e181x435,e181x258,e181x4,e181x259,e181x36,e181x436,e181x8,e181x959]))
 (.leaf [e181x2,e181x435,e181x258,e181x259,e181x436,e181x8,e181x1115,e181x261]))
 (.split (.leaf [e181x435,e181x258,e181x5,e181x6,e181x22,e181x23,e181x769,e181x770])
 (.split (.leaf [e181x435,e181x258,e181x5,e181x6,e181x22,e181x23,e181x959])
 (.leaf [e181x435,e181x258,e181x5,e181x6,e181x22,e181x23,e181x959])
 (.leaf [e181x16])
 (.leaf [e181x16]))
 (.leaf [e181x16])
 (.leaf [e181x16]))
 (.split (.split (.leaf [e181x435,e181x258,e181x259,e181x22,e181x23,e181x959,e181x769,e181x770])
 (.leaf [e181x18,e181x435,e181x258,e181x259,e181x478,e181x436,e181x24,e181x959])
 (.leaf [e181x18,e181x435,e181x258,e181x259,e181x22,e181x23,e181x24,e181x959])
 (.leaf [e181x18,e181x435,e181x258,e181x259,e181x478,e181x436,e181x24,e181x959]))
 (.leaf [e181x435,e181x258,e181x20,e181x259,e181x436,e181x24,e181x959,e181x479])
 (.leaf [e181x16])
 (.leaf [e181x16])))
theorem okg181x1x0f4 : certify 181 ds181 16 true (0, 1, 3) (0, 0, 1) (1, 1, 0) g181x1x0f4 = true
  := by decide +kernel

end Sun273568.Panels
