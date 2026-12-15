/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.SplitPrimePeriodicDepth
public import LeanPool.Freely290.Candidate28OrdinaryD9
public import LeanPool.Freely290.Candidate28OrdinaryD33

/-! # Split prime 28 depth 64 d9 d33

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section
namespace Freely290

/-- The split prime 28 depth 64 d 9 d 33 data used in the quadratic-form certificates. -/
def splitPrime28Depth64D9D33 : PeriodicTernaryRepresentation candidate28FullSeedMatrix :=
  splitPrimePeriodicUnion
    (splitPrimePeriodicDepth oneOneTwoDepthThreePeriodic 19 9 576 (by decide) (by decide)
      (by decide) [0, 1, 4, 7] candidate28OrdinaryD9_represents)
    (splitPrimePeriodicDepth oneOneTwoDepthThreePeriodic 19 33 2112 (by decide)
      (by decide) (by decide)
      [0, 1, 3, 4, 7, 9, 10, 12, 13, 15, 16, 19, 22, 25, 27, 28, 31]
      candidate28OrdinaryD33_represents)
    6336 (by decide) (by decide) (by decide)

end Freely290
