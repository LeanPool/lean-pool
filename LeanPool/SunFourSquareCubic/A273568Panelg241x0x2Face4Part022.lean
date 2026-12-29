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
noncomputable def g241x0x2f4Part022 : Tree :=
  (.leaf [e241x5349, e241x4908, e241x5275, e241x5276, e241x5358, e241x5155, e241x4911, e241x6149,
   e241x6253])

theorem okg241x0x2f4Part022 :
    certify 241 ds241 48 false (1, 2, 4) (1, 7, 8) (1, 1, 0) g241x0x2f4Part022 = true := by
  decide +kernel

end Sun273568.Panels
