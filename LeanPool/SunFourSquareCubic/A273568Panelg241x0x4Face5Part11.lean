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
noncomputable def g241x0x4f5Part11 : Tree :=
  (.leaf [e241x8834])

theorem okg241x0x4f5Part11 :
    certify 241 ds241 48 false (3, 3, 5) (3, -3, -4) (1, 1, 0) g241x0x4f5Part11 = true := by
  decide +kernel

end Sun273568.Panels
