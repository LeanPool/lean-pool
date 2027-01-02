/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568MarkDefs
public import LeanPool.SunFourSquareCubic.A273568Walk0

/-! # Mark0 -/

@[expose] public section

namespace Sun273568.Mark
open Sun273568.Walk
/-- The book0 data for the mark0 construction. -/
def book0 : Book :=
  ⟨3, 1, 186624, [(0, 1, 3), (0, 4, 4), (1, 0, 3), (1, 2, 4), (2, 1, 4), (2, 5, 5), (3, 0, 1),
    (3, 3, 5), (4, 0, 4), (4, 1, 2), (5, 2, 5), (5, 3, 3)], [(1, 1, 1), (1, 1, 2), (1, 2, 1), (1,
    2, 2)], [(5, 16, 2, [(1, 3, 0), (1, 0, 3), (1, 0, 2), (1, 2, 0), (0, 1, 3), (0, 1, 2)]), (17,
    576, 2, [(1, 13, 0), (1, 0, 13), (1, 0, 4), (1, 4, 0), (1, 12, 12), (1, 12, 5), (1, 5, 12),
    (1, 5, 5), (1, 10, 1), (1, 10, 16), (1, 1, 10), (1, 1, 7), (1, 16, 10), (1, 16, 7), (1, 7,
    1), (1, 7, 16), (0, 1, 13), (0, 1, 4)])]⟩


theorem ok0 : family0.all (valid book0) = true := by decide +kernel
end Sun273568.Mark
