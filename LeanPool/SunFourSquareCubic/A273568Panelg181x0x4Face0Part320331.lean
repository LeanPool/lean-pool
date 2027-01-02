/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelSplit
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x4Face0Part3203310
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x4Face0Part3203311
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x4Face0Part3203312
public import LeanPool.SunFourSquareCubic.A273568Panelg181x0x4Face0Part3203313

/-! # Verified panel subdivision -/

@[expose] public section

namespace Sun273568.Panels

/-- Subdivision tree for one part of the geometric face. -/
noncomputable def g181x0x4f0Part320331 : Tree :=
  .split g181x0x4f0Part3203310
    g181x0x4f0Part3203311
    g181x0x4f0Part3203312
    g181x0x4f0Part3203313

theorem okg181x0x4f0Part320331 :
    certify 181 ds181 32 false (3, 3, 5) (64, -15, 29) (0, 1, 1) g181x0x4f0Part320331 = true := by
  unfold g181x0x4f0Part320331
  exact certify_split_of_true
    okg181x0x4f0Part3203310
    okg181x0x4f0Part3203311
    okg181x0x4f0Part3203312
    okg181x0x4f0Part3203313

end Sun273568.Panels
