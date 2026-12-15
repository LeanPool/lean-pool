/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate25SharedSlices350Shape
public import LeanPool.Freely290.SharedBinaryWindowBasisR1024

/-! # Candidate 25 shared slices 350 block 00

Finite checks and representation data for escalation candidate 25.
-/


@[expose] public section
namespace Freely290

private def candidate25SharedSlices350Block00Pairs : List (ℤ × ℤ) :=
  [(0, 0), (-1, 0), (0, 1), (-2, 0), (-1, 1), (1, 1), (2, 1), (-2, 1), (-3, 0), (3, 1),
    (-3, 1), (0, 2), (1, 2), (-1, 2), (-4, 0), (2, 2), (-2, 2), (4, 1), (-4, 1), (3, 2),
    (-3, 2), (-5, 0), (5, 1), (-5, 1), (4, 2), (0, 3), (-4, 2), (1, 3), (2, 3), (-2, 3),
    (5, 2), (-6, 1), (-4, 3)]

private theorem candidate25SharedSlices350Block00Check :
    (candidate25SharedSlices350Shape.sharedSlice sharedBinaryWindowBasisR1024 0
            candidate25SharedSlices350Block00Pairs |||
          (fourMultipleMask 18 |||
            smallExceptionMask
              [1, 2, 3, 5, 6, 7, 10, 13, 14, 15, 17, 19, 21, 22, 23, 26, 29, 30, 31, 34,
                35, 37, 42, 58, 93, 110, 145, 203, 290])) &&&
        (2 ^ 1048576 - 1) =
      2 ^ 1048576 - 1 :=
  by decide +kernel

theorem candidate25SharedSlices350Block00 (j : ℕ) (hj : j < 1048576)
    (hs : Squarefree (0 + j)) (he : 0 + j ∉ critical) :
    Represents candidate25SharedSlices350Shape.matrix.toQuadraticForm' (0 + j) :=
  candidate25SharedSlices350Shape.represents_initial_of_shared_slice
    sharedBinaryWindowBasisR1024 0 1048576 18 candidate25SharedSlices350Block00Pairs
    [1, 2, 3, 5, 6, 7, 10, 13, 14, 15, 17, 19, 21, 22, 23, 26, 29, 30, 31, 34, 35, 37, 42,
      58, 93, 110, 145, 203, 290]
    (by decide)
    (by
      intro e he hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel)
    candidate25SharedSlices350Block00Check hj hs he

end Freely290
