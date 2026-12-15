/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.SplitPrimePeriodicDepth
public import LeanPool.Freely290.Candidate28OrdinaryD5
public import LeanPool.Freely290.Candidate28OrdinaryD221Projective

/-! # Split prime 28 depth 16 d5 d221

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section
namespace Freely290

/-- The split prime 28 depth 16 d 5 d 221 data used in the quadratic-form certificates. -/
def splitPrime28Depth16D5D221 : PeriodicTernaryRepresentation candidate28FullSeedMatrix :=
  splitPrimePeriodicUnion
    (splitPrimePeriodicDepth splitPrimeOneOneTwoSixteen 19 5 80 (by decide) (by decide)
      (by decide) [0, 2, 3] candidate28OrdinaryD5_represents)
    (splitPrimePeriodicDepth splitPrimeOneOneTwoSixteen 19 221 3536 (by decide)
      (by decide) (by decide) candidate28OrdinaryD221Good
      candidate28OrdinaryD221Projective_represents)
    17680 (by decide) (by decide) (by decide)

end Freely290
