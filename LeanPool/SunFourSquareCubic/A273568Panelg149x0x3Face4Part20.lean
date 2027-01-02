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
noncomputable def g149x0x3f4Part20 : Tree :=
  (.leaf [e149x3585, e149x5078, e149x3806, e149x3847, e149x5488, e149x5080, e149x3589,
   e149x5669, e149x5670])

theorem okg149x0x3f4Part20 :
    certify 149 ds149 24 false (2, 5, 5) (-1, 3, 4) (1, 1, 0) g149x0x3f4Part20 = true := by
  decide +kernel

end Sun273568.Panels
