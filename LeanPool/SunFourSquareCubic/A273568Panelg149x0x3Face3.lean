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

/-- Subdivision tree `g149x0x3f3` for the panelg149x0x3 case. -/
noncomputable def g149x0x3f3 : Tree := (.split (.leaf [e149x3213])
 (.split (.leaf [e149x3213])
 (.leaf [e149x3213])
 (.leaf [e149x5418])
 (.leaf [e149x3213]))
 (.leaf [e149x5418])
 (.split (.leaf [e149x5418])
 (.leaf [e149x5418])
 (.leaf [e149x5418])
 (.leaf [e149x5418])))
theorem okg149x0x3f3 : certify 149 ds149 24 false (2, 5, 5) (0, -1, 0) (1, 0, 1) g149x0x3f3 =
  true := by decide +kernel

end Sun273568.Panels
