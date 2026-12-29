/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568MarkDefs
public import LeanPool.SunFourSquareCubic.A273568Walk4

/-! # Mark4 -/

@[expose] public section

namespace Sun273568.Mark
open Sun273568.Walk
/-- The book4 data for the mark4 construction. -/
def book4 : Book :=
  ⟨3, 1, 230400, [(0, 1, 3), (0, 4, 4), (1, 0, 3), (1, 2, 4), (2, 1, 4), (2, 5, 5), (3, 0, 1),
    (3, 3, 5), (4, 0, 4), (4, 1, 2), (5, 2, 5), (5, 3, 3)], [(1, 1, 1), (1, 1, 2), (1, 2, 1), (1,
    2, 2)], [(5, 16, 2, [(1, 3, 0), (1, 0, 3), (1, 0, 2), (1, 2, 0), (0, 1, 3), (0, 1, 2)]), (19,
    576, 2, [(1, 1, 13), (1, 1, 6), (1, 13, 1), (1, 13, 18), (1, 6, 1), (1, 6, 18), (1, 18, 13),
    (1, 18, 6), (1, 3, 3), (1, 3, 16), (1, 16, 3), (1, 16, 16), (1, 7, 8), (1, 8, 12), (1, 11,
    7), (1, 12, 11), (1, 12, 8), (1, 8, 7), (1, 11, 12), (1, 7, 11)])]⟩


theorem ok4 : family4.all (valid book4) = true := by decide +kernel
end Sun273568.Mark
