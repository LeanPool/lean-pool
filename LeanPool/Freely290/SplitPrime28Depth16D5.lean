/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.SplitPrimePeriodicDepth
public import LeanPool.Freely290.Candidate28OrdinaryD5

/-! # Split prime 28 depth 16 d5

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section
namespace Freely290

/-- The split prime 28 depth 16 d 5 data used in the quadratic-form certificates. -/
def splitPrime28Depth16D5 : PeriodicTernaryRepresentation candidate28FullSeedMatrix :=
  (splitPrimePeriodicDepth splitPrimeOneOneTwoSixteen 19 5 80 (by decide) (by decide)
    (by decide) [0, 2, 3] candidate28OrdinaryD5_represents)

end Freely290
