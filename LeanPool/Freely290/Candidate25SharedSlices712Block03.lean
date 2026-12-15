/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate25SharedSlices712Shape
public import LeanPool.Freely290.SharedBinaryWindowBasisR1024

/-! # Candidate 25 shared slices 712 block 03

Finite checks and representation data for escalation candidate 25.
-/


@[expose] public section
namespace Freely290

private def candidate25SharedSlices712Block03Pairs : List (ℤ × ℤ) :=
  [(939, 9), (-928, 4), (935, 4), (-929, 3), (948, 21), (943, 14), (946, 18), (934, 3),
    (-914, 19), (-913, 20), (-915, 18), (-912, 21), (-916, 17), (-911, 22), (-927, 5),
    (942, 13), (-917, 16), (945, 17), (-910, 23), (950, 24), (-918, 15), (940, 10),
    (-930, 2), (-909, 24), (938, 8), (949, 22), (-919, 14), (936, 5), (-926, 6), (933, 2),
    (-920, 13), (-921, 12), (-922, 11), (941, 12), (944, 16)]

private theorem candidate25SharedSlices712Block03Check :
    (candidate25SharedSlices712Shape.sharedSlice sharedBinaryWindowBasisR1024 3145728
            candidate25SharedSlices712Block03Pairs |||
          (fourMultipleMask 18 ||| smallExceptionMask [])) &&&
        (2 ^ 1048576 - 1) =
      2 ^ 1048576 - 1 :=
  by decide +kernel

theorem candidate25SharedSlices712Block03 (j : ℕ) (hj : j < 1048576)
    (hs : Squarefree (3145728 + j)) (he : 3145728 + j ∉ critical) :
    Represents candidate25SharedSlices712Shape.matrix.toQuadraticForm' (3145728 + j) :=
  candidate25SharedSlices712Shape.represents_initial_of_shared_slice
    sharedBinaryWindowBasisR1024 3145728 1048576 18 candidate25SharedSlices712Block03Pairs
    [] (by decide) (by simp) candidate25SharedSlices712Block03Check hj hs he

end Freely290
