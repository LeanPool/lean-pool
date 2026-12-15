/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate25SharedSlices712Shape
public import LeanPool.Freely290.SharedBinaryWindowBasisR1024

/-! # Candidate 25 shared slices 712 block 16

Finite checks and representation data for escalation candidate 25.
-/


@[expose] public section
namespace Freely290

private def candidate25SharedSlices712Block16Pairs : List (ℤ × ℤ) :=
  [(-2147, 5), (2153, 2), (2159, 9), (-2138, 15), (-2139, 14), (2168, 20), (2163, 14),
    (2164, 15), (-2146, 6), (2154, 3), (2171, 24), (2158, 8), (-2137, 16), (2167, 19),
    (-2140, 13), (-2148, 4), (2152, 1), (2160, 10), (-2145, 7), (-2136, 17), (-2141, 12),
    (2155, 4), (2169, 21), (-2130, 24), (2162, 13), (-2149, 3), (2165, 16), (2157, 7),
    (-2135, 18), (-2151, 0), (2170, 23), (-2142, 11), (-2134, 19), (2157, 6), (2167, 18)]

private theorem candidate25SharedSlices712Block16Check :
    (candidate25SharedSlices712Shape.sharedSlice sharedBinaryWindowBasisR1024 16777216
            candidate25SharedSlices712Block16Pairs |||
          (fourMultipleMask 18 ||| smallExceptionMask [])) &&&
        (2 ^ 1048576 - 1) =
      2 ^ 1048576 - 1 :=
  by decide +kernel

theorem candidate25SharedSlices712Block16 (j : ℕ) (hj : j < 1048576)
    (hs : Squarefree (16777216 + j)) (he : 16777216 + j ∉ critical) :
    Represents candidate25SharedSlices712Shape.matrix.toQuadraticForm' (16777216 + j) :=
  candidate25SharedSlices712Shape.represents_initial_of_shared_slice
    sharedBinaryWindowBasisR1024 16777216 1048576 18
    candidate25SharedSlices712Block16Pairs [] (by decide) (by simp)
    candidate25SharedSlices712Block16Check hj hs he

end Freely290
