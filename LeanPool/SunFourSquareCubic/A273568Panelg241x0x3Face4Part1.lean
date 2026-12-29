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
noncomputable def g241x0x3f4Part1 : Tree :=
  (.split (.leaf [e241x4414])
 (.leaf [e241x4414])
 (.leaf [e241x7668])
 (.leaf [e241x7668]))

theorem okg241x0x3f4Part1 :
    certify 241 ds241 48 false (2, 5, 5) (1, -1, 2) (1, 1, 0) g241x0x3f4Part1 = true := by
  decide +kernel

end Sun273568.Panels
