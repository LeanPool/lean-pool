/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568MarkDefs
public import LeanPool.SunFourSquareCubic.A273568Walk3

/-! # Mark3 -/

@[expose] public section

namespace Sun273568.Mark
open Sun273568.Walk
/-- The book3 data for the mark3 construction. -/
def book3 : Book :=
  ⟨17, 24, 6998400, [(0, 1, 3), (0, 4, 4), (1, 0, 3), (1, 2, 4), (2, 1, 4), (2, 5, 5), (3, 0, 1),
    (3, 3, 5), (4, 0, 4), (4, 1, 2), (5, 2, 5), (5, 3, 3)], [(1, 13, 0), (1, 0, 13), (1, 0, 4),
    (1, 4, 0), (1, 12, 12), (1, 12, 5), (1, 5, 12), (1, 5, 5), (1, 10, 1), (1, 10, 16), (1, 1,
    10), (1, 1, 7), (1, 16, 10), (1, 16, 7), (1, 7, 1), (1, 7, 16), (0, 1, 13), (0, 1, 4)], [(3,
    1, 1, [(1, 1, 1), (1, 1, 2), (1, 2, 1), (1, 2, 2)]), (5, 4, 1, [(1, 3, 0), (1, 0, 3), (1, 0,
    2), (1, 2, 0), (0, 1, 3), (0, 1, 2)]), (29, 7776, 2, [(1, 12, 0), (1, 0, 12), (1, 0, 17), (1,
    17, 0), (1, 8, 15), (1, 8, 14), (1, 15, 8), (1, 15, 21), (1, 14, 8), (1, 14, 21), (1, 21,
    15), (1, 21, 14), (1, 11, 20), (1, 11, 9), (1, 20, 11), (1, 20, 18), (1, 9, 11), (1, 9, 18),
    (1, 18, 20), (1, 18, 9), (1, 2, 16), (1, 2, 13), (1, 16, 2), (1, 16, 27), (1, 13, 2), (1, 13,
    27), (1, 27, 16), (1, 27, 13), (0, 1, 12), (0, 1, 17)])]⟩


theorem ok3 : family3.all (valid book3) = true := by decide +kernel
end Sun273568.Mark
