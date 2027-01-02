/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelMoves149

/-! # Panelg149x0x3 -/

@[expose] public section

namespace Sun273568.Panels

/-- Subdivision tree `g149x0x3f5` for the panelg149x0x3 case. -/
noncomputable def g149x0x3f5 : Tree := (.split (.leaf [e149x4929])
 (.split (.leaf [e149x4929])
 (.leaf [e149x4929])
 (.leaf [e149x4929])
 (.leaf [e149x3544]))
 (.split (.leaf [e149x3544])
 (.leaf [e149x3544])
 (.leaf [e149x3544])
 (.leaf [e149x3544]))
 (.leaf [e149x3544]))
theorem okg149x0x3f5 : certify 149 ds149 24 false (2, 5, 5) (0, 0, -1) (1, 1, 0) g149x0x3f5 =
  true := by decide +kernel

end Sun273568.Panels
