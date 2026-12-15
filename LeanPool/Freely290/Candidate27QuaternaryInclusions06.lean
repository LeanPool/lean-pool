/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27UpgradeTargets

/-! # Candidate 27 quaternary inclusions 06

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

/-- The integral matrix for the candidate 27 quaternary inclusion 073 change computation. -/
def candidate27QuaternaryInclusion073Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, -9], ![0, 1, 0, -6], ![0, 0, 1, 0], ![0, 0, 0, -2]]
theorem candidate27QuaternaryInclusion073Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 73)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 615)
        candidate27QuaternaryInclusion073Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 074 change computation. -/
def candidate27QuaternaryInclusion074Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, -11], ![0, 1, 0, -4], ![0, 0, 1, -3], ![0, 0, 0, -2]]
theorem candidate27QuaternaryInclusion074Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 74)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 618)
        candidate27QuaternaryInclusion074Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 075 change computation. -/
def candidate27QuaternaryInclusion075Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 4], ![0, 1, 0, 0], ![0, 0, 1, -3], ![0, 0, 0, 2]]
theorem candidate27QuaternaryInclusion075Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 75)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 638)
        candidate27QuaternaryInclusion075Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 076 change computation. -/
def candidate27QuaternaryInclusion076Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, -10], ![0, 1, 0, -4], ![0, 0, 1, 1], ![0, 0, 0, -2]]
theorem candidate27QuaternaryInclusion076Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 76)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 641)
        candidate27QuaternaryInclusion076Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 077 change computation. -/
def candidate27QuaternaryInclusion077Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, -11], ![0, 1, 0, -5], ![0, 0, 1, -2], ![0, 0, 0, -2]]
theorem candidate27QuaternaryInclusion077Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 77)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 644)
        candidate27QuaternaryInclusion077Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 078 change computation. -/
def candidate27QuaternaryInclusion078Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, -11], ![0, 1, 0, -4], ![0, 0, 1, -1], ![0, 0, 0, -2]]
theorem candidate27QuaternaryInclusion078Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 78)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 649)
        candidate27QuaternaryInclusion078Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 079 change computation. -/
def candidate27QuaternaryInclusion079Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, -8], ![0, 1, 0, -6], ![0, 0, 1, 1], ![0, 0, 0, -2]]
theorem candidate27QuaternaryInclusion079Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 79)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 653)
        candidate27QuaternaryInclusion079Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 080 change computation. -/
def candidate27QuaternaryInclusion080Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, -11], ![0, 1, 0, -2], ![0, 0, 1, 1], ![0, 0, 0, -2]]
theorem candidate27QuaternaryInclusion080Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 80)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 657)
        candidate27QuaternaryInclusion080Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 081 change computation. -/
def candidate27QuaternaryInclusion081Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 7], ![0, 1, 0, 2], ![0, 0, 1, 1], ![0, 0, 0, 2]]
theorem candidate27QuaternaryInclusion081Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 81)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 665)
        candidate27QuaternaryInclusion081Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 082 change computation. -/
def candidate27QuaternaryInclusion082Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 7], ![0, 1, 0, 2], ![0, 0, 1, 1], ![0, 0, 0, 2]]
theorem candidate27QuaternaryInclusion082Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 82)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 668)
        candidate27QuaternaryInclusion082Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 083 change computation. -/
def candidate27QuaternaryInclusion083Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, -6], ![0, 1, 0, -6], ![0, 0, 1, -3], ![0, 0, 0, -2]]
theorem candidate27QuaternaryInclusion083Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 83)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 676)
        candidate27QuaternaryInclusion083Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 084 change computation. -/
def candidate27QuaternaryInclusion084Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 6], ![0, 1, 0, 2], ![0, 0, 1, -1], ![0, 0, 0, 2]]
theorem candidate27QuaternaryInclusion084Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 84)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 682)
        candidate27QuaternaryInclusion084Change =
      true :=
  by decide +kernel

end Freely290
