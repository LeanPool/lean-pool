/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568MarkDefs
public import LeanPool.SunFourSquareCubic.A273568Walk6

/-! # Mark6 -/

@[expose] public section

namespace Sun273568.Mark
open Sun273568.Walk
/-- The book6 data for the mark6 construction. -/
def book6 : Book :=
  ⟨19, 24, 8640000, [(0, 1, 3), (0, 4, 4), (1, 0, 3), (1, 2, 4), (2, 1, 4), (2, 5, 5), (3, 0, 1),
    (3, 3, 5), (4, 0, 4), (4, 1, 2), (5, 2, 5), (5, 3, 3)], [(1, 1, 13), (1, 1, 6), (1, 13, 1),
    (1, 13, 18), (1, 6, 1), (1, 6, 18), (1, 18, 13), (1, 18, 6), (1, 3, 3), (1, 3, 16), (1, 16,
    3), (1, 16, 16), (1, 7, 8), (1, 8, 12), (1, 11, 7), (1, 12, 11), (1, 12, 8), (1, 8, 7), (1,
    11, 12), (1, 7, 11)], [(3, 1, 1, [(1, 1, 1), (1, 1, 2), (1, 2, 1), (1, 2, 2)]), (5, 4, 1,
    [(1, 3, 0), (1, 0, 3), (1, 0, 2), (1, 2, 0), (0, 1, 3), (0, 1, 2)]), (29, 9600, 2, [(1, 12,
    0), (1, 0, 12), (1, 0, 17), (1, 17, 0), (1, 8, 15), (1, 8, 14), (1, 15, 8), (1, 15, 21), (1,
    14, 8), (1, 14, 21), (1, 21, 15), (1, 21, 14), (1, 11, 20), (1, 11, 9), (1, 20, 11), (1, 20,
    18), (1, 9, 11), (1, 9, 18), (1, 18, 20), (1, 18, 9), (1, 2, 16), (1, 2, 13), (1, 16, 2), (1,
    16, 27), (1, 13, 2), (1, 13, 27), (1, 27, 16), (1, 27, 13), (0, 1, 12), (0, 1, 17)])]⟩


theorem ok6 : family6.all (valid book6) = true := by decide +kernel
end Sun273568.Mark
