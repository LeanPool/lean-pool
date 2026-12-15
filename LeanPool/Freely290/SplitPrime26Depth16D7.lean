/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.SplitPrimePeriodicDepth
public import LeanPool.Freely290.Candidate26OrdinaryD7

/-! # Split prime 26 depth 16 d7

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section
namespace Freely290

/-- The split prime 26 depth 16 d 7 data used in the quadratic-form certificates. -/
def splitPrime26Depth16D7 : PeriodicTernaryRepresentation candidate26FullSeedMatrix :=
  (splitPrimePeriodicDepth splitPrimeOneOneTwoSixteen 17 7 112 (by decide) (by decide)
    (by decide) [0, 3, 5, 6] candidate26OrdinaryD7_represents)

end Freely290
