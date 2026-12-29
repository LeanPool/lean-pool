/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568MarkDefs
public import LeanPool.SunFourSquareCubic.A273568Walk7

/-! # Mark7 -/

@[expose] public section

namespace Sun273568.Mark
open Sun273568.Walk
/-- The book7 data for the mark7 construction. -/
def book7 : Book :=
  ⟨3, 1, 331776, [(0, 1, 3), (0, 4, 4), (1, 0, 3), (1, 2, 4), (2, 1, 4), (2, 5, 5), (3, 0, 1),
    (3, 3, 5), (4, 0, 4), (4, 1, 2), (5, 2, 5), (5, 3, 3)], [(1, 1, 1), (1, 1, 2), (1, 2, 1), (1,
    2, 2)], [(5, 16, 2, [(1, 3, 0), (1, 0, 3), (1, 0, 2), (1, 2, 0), (0, 1, 3), (0, 1, 2)]), (23,
    576, 2, [(1, 8, 21), (1, 3, 6), (1, 17, 3), (1, 21, 15), (1, 2, 8), (1, 6, 20), (1, 20, 17),
    (1, 15, 2), (1, 11, 19), (1, 19, 12), (1, 4, 11), (1, 12, 4), (1, 4, 12), (1, 12, 19), (1,
    11, 4), (1, 19, 11), (1, 20, 6), (1, 15, 21), (1, 2, 15), (1, 6, 3), (1, 17, 20), (1, 21, 8),
    (1, 8, 2), (1, 3, 17)])]⟩


theorem ok7 : family7.all (valid book7) = true := by decide +kernel
end Sun273568.Mark
