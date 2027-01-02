/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568MarkDefs
public import LeanPool.SunFourSquareCubic.A273568Walk2

/-! # Mark2 -/

@[expose] public section

namespace Sun273568.Mark
open Sun273568.Walk
/-- The book2 data for the mark2 construction. -/
def book2 : Book :=
  ⟨17, 24, 4478976, [(0, 1, 3), (0, 4, 4), (1, 0, 3), (1, 2, 4), (2, 1, 4), (2, 5, 5), (3, 0, 1),
    (3, 3, 5), (4, 0, 4), (4, 1, 2), (5, 2, 5), (5, 3, 3)], [(1, 13, 0), (1, 0, 13), (1, 0, 4),
    (1, 4, 0), (1, 12, 12), (1, 12, 5), (1, 5, 12), (1, 5, 5), (1, 10, 1), (1, 10, 16), (1, 1,
    10), (1, 1, 7), (1, 16, 10), (1, 16, 7), (1, 7, 1), (1, 7, 16), (0, 1, 13), (0, 1, 4)], [(3,
    1, 1, [(1, 1, 1), (1, 1, 2), (1, 2, 1), (1, 2, 2)]), (5, 4, 1, [(1, 3, 0), (1, 0, 3), (1, 0,
    2), (1, 2, 0), (0, 1, 3), (0, 1, 2)]), (23, 7776, 2, [(1, 8, 21), (1, 3, 6), (1, 17, 3), (1,
    21, 15), (1, 2, 8), (1, 6, 20), (1, 20, 17), (1, 15, 2), (1, 11, 19), (1, 19, 12), (1, 4,
    11), (1, 12, 4), (1, 4, 12), (1, 12, 19), (1, 11, 4), (1, 19, 11), (1, 20, 6), (1, 15, 21),
    (1, 2, 15), (1, 6, 3), (1, 17, 20), (1, 21, 8), (1, 8, 2), (1, 3, 17)])]⟩


theorem ok2 : family2.all (valid book2) = true := by decide +kernel
end Sun273568.Mark
