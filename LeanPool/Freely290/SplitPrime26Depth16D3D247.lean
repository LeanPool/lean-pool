/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.SplitPrimePeriodicDepth
public import LeanPool.Freely290.Candidate26OrdinaryD3
public import LeanPool.Freely290.Candidate26OrdinaryD247Projective

/-! # Split prime 26 depth 16 d3 d247

Integer data and soundness lemmas for the quadratic-form representation checks.
-/


@[expose] public section
namespace Freely290

/-- The split prime 26 depth 16 d 3 d 247 data used in the quadratic-form certificates. -/
def splitPrime26Depth16D3D247 : PeriodicTernaryRepresentation candidate26FullSeedMatrix :=
  splitPrimePeriodicUnion
    (splitPrimePeriodicDepth splitPrimeOneOneTwoSixteen 17 3 48 (by decide) (by decide)
      (by decide) [0, 1] candidate26OrdinaryD3_represents)
    (splitPrimePeriodicDepth splitPrimeOneOneTwoSixteen 17 247 3952 (by decide)
      (by decide) (by decide) candidate26OrdinaryD247Good
      candidate26OrdinaryD247Projective_represents)
    11856 (by decide) (by decide) (by decide)

end Freely290
