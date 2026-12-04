/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.SplitPrimePeriodicDepth
public import LeanPool.Freely290.Candidate26OrdinaryD3
public import LeanPool.Freely290.Candidate26OrdinaryD55

/-! # Split prime 26 depth 64 d3 d55

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section
namespace Freely290

/-- The split prime 26 depth 64 d 3 d 55 data used in the quadratic-form certificates. -/
def splitPrime26Depth64D3D55 : PeriodicTernaryRepresentation candidate26FullSeedMatrix :=
  splitPrimePeriodicUnion
    (splitPrimePeriodicDepth oneOneTwoDepthThreePeriodic 17 3 192 (by decide) (by decide)
      (by decide) [0, 1] candidate26OrdinaryD3_represents)
    (splitPrimePeriodicDepth oneOneTwoDepthThreePeriodic 17 55 3520 (by decide)
      (by decide) (by decide) [3, 12, 22, 23, 27, 33, 37, 38, 42, 47, 48, 53]
      candidate26OrdinaryD55_represents)
    10560 (by decide) (by decide) (by decide)

end Freely290
