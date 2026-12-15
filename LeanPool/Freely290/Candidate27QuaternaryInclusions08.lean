/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27UpgradeTargets

/-! # Candidate 27 quaternary inclusions 08

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

/-- The integral matrix for the candidate 27 quaternary inclusion 098 change computation. -/
def candidate27QuaternaryInclusion098Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 4], ![0, 1, 0, 4], ![0, 0, 1, -1], ![0, 0, 0, 2]]
theorem candidate27QuaternaryInclusion098Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 98)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 726)
        candidate27QuaternaryInclusion098Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 099 change computation. -/
def candidate27QuaternaryInclusion099Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 7], ![0, 1, 0, 2], ![0, 0, 1, 1], ![0, 0, 0, 2]]
theorem candidate27QuaternaryInclusion099Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 99)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 728)
        candidate27QuaternaryInclusion099Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 100 change computation. -/
def candidate27QuaternaryInclusion100Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, -11], ![0, 1, 0, -2], ![0, 0, 1, -2], ![0, 0, 0, -2]]
theorem candidate27QuaternaryInclusion100Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 100)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 737)
        candidate27QuaternaryInclusion100Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 101 change computation. -/
def candidate27QuaternaryInclusion101Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 5], ![0, 1, 0, 1], ![0, 0, 1, -2], ![0, 0, 0, 2]]
theorem candidate27QuaternaryInclusion101Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 101)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 742)
        candidate27QuaternaryInclusion101Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 102 change computation. -/
def candidate27QuaternaryInclusion102Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, -7], ![0, 1, 0, -3], ![0, 0, 1, 2], ![0, 0, 0, -2]]
theorem candidate27QuaternaryInclusion102Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 102)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 745)
        candidate27QuaternaryInclusion102Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 104 change computation. -/
def candidate27QuaternaryInclusion104Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, -7], ![0, 1, 0, -4], ![0, 0, 1, -3], ![0, 0, 0, -2]]
theorem candidate27QuaternaryInclusion104Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 104)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 748)
        candidate27QuaternaryInclusion104Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 105 change computation. -/
def candidate27QuaternaryInclusion105Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 7], ![0, 1, 0, 0], ![0, 0, 1, -1], ![0, 0, 0, 2]]
theorem candidate27QuaternaryInclusion105Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 105)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 753)
        candidate27QuaternaryInclusion105Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 106 change computation. -/
def candidate27QuaternaryInclusion106Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 1, 0, 4], ![0, 0, 1, 3], ![0, 0, 0, 2]]
theorem candidate27QuaternaryInclusion106Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 106)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 754)
        candidate27QuaternaryInclusion106Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 107 change computation. -/
def candidate27QuaternaryInclusion107Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, -9], ![0, 1, 0, -6], ![0, 0, 1, -1], ![0, 0, 0, -2]]
theorem candidate27QuaternaryInclusion107Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 107)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 758)
        candidate27QuaternaryInclusion107Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 108 change computation. -/
def candidate27QuaternaryInclusion108Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, -7], ![0, 1, 0, -7], ![0, 0, 1, -2], ![0, 0, 0, -2]]
theorem candidate27QuaternaryInclusion108Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 108)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 760)
        candidate27QuaternaryInclusion108Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 109 change computation. -/
def candidate27QuaternaryInclusion109Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 6], ![0, 1, 0, 2], ![0, 0, 1, -1], ![0, 0, 0, 2]]
theorem candidate27QuaternaryInclusion109Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 109)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 763)
        candidate27QuaternaryInclusion109Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 110 change computation. -/
def candidate27QuaternaryInclusion110Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 3], ![0, 1, 0, 6], ![0, 0, 1, 3], ![0, 0, 0, 2]]
theorem candidate27QuaternaryInclusion110Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 110)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 772)
        candidate27QuaternaryInclusion110Change =
      true :=
  by decide +kernel

end Freely290
