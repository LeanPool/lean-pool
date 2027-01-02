/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelMoves149

/-! # Panel subdivision certificate -/

@[expose] public section

namespace Sun273568.Panels

/-- Subdivision tree for one part of the geometric face. -/
noncomputable def g149x0x3f2Part33 : Tree :=
  (.split (.leaf [e149x3585, e149x5078, e149x3806, e149x5079, e149x4696, e149x5080, e149x3589,
   e149x5669, e149x5670])
 (.leaf [e149x3585, e149x5078, e149x3806, e149x5079, e149x4696, e149x5080, e149x3589, e149x5669,
   e149x5671])
 (.leaf [e149x3585, e149x5078, e149x5213, e149x5079, e149x4696, e149x5080, e149x3589, e149x5081,
   e149x5082])
 (.leaf [e149x3585, e149x5078, e149x3806, e149x5079, e149x4696, e149x5080, e149x3589, e149x5751,
   e149x5671]))

theorem okg149x0x3f2Part33 :
    certify 149 ds149 24 false (2, 5, 5) (-3, 4, 3) (1, 0, 1) g149x0x3f2Part33 = true := by
  decide +kernel

end Sun273568.Panels
