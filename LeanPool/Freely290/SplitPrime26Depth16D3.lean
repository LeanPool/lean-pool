/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.SplitPrimePeriodicDepth
public import LeanPool.Freely290.Candidate26OrdinaryD3

/-! # Split prime 26 depth 16 d3

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section
namespace Freely290

/-- The split prime 26 depth 16 d 3 data used in the quadratic-form certificates. -/
def splitPrime26Depth16D3 : PeriodicTernaryRepresentation candidate26FullSeedMatrix :=
  (splitPrimePeriodicDepth splitPrimeOneOneTwoSixteen 17 3 48 (by decide) (by decide)
    (by decide) [0, 1] candidate26OrdinaryD3_represents)

end Freely290
