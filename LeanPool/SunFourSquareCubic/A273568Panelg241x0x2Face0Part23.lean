/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelMoves241

/-! # Panel subdivision certificate -/

@[expose] public section

namespace Sun273568.Panels

/-- Subdivision tree for one part of the geometric face. -/
noncomputable def g241x0x2f0Part23 : Tree :=
  (.leaf [e241x4426, e241x4861, e241x4419, e241x4420, e241x4676, e241x4903, e241x4427, e241x4904,
   e241x4424, e241x4905, e241x4423])

theorem okg241x0x2f0Part23 :
    certify 241 ds241 48 false (1, 2, 4) (4, 1, -1) (0, 1, 1) g241x0x2f0Part23 = true := by
  decide +kernel

end Sun273568.Panels
