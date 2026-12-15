/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27UpgradeTargets

/-! # Candidate 27 quaternary inclusions 05

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

/-- The integral matrix for the candidate 27 quaternary inclusion 061 change computation. -/
def candidate27QuaternaryInclusion061Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, -9], ![0, 1, 0, -6], ![0, 0, 1, 0], ![0, 0, 0, -2]]
theorem candidate27QuaternaryInclusion061Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 61)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 573)
        candidate27QuaternaryInclusion061Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 062 change computation. -/
def candidate27QuaternaryInclusion062Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, -6], ![0, 1, 0, 0], ![0, 0, 1, 3], ![0, 0, 0, -2]]
theorem candidate27QuaternaryInclusion062Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 62)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 577)
        candidate27QuaternaryInclusion062Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 063 change computation. -/
def candidate27QuaternaryInclusion063Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, -7], ![0, 1, 0, -8], ![0, 0, 1, -1], ![0, 0, 0, -2]]
theorem candidate27QuaternaryInclusion063Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 63)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 578)
        candidate27QuaternaryInclusion063Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 064 change computation. -/
def candidate27QuaternaryInclusion064Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 8], ![0, 1, 0, 0], ![0, 0, 1, -1], ![0, 0, 0, 2]]
theorem candidate27QuaternaryInclusion064Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 64)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 580)
        candidate27QuaternaryInclusion064Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 065 change computation. -/
def candidate27QuaternaryInclusion065Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, -5], ![0, 1, 0, -5], ![0, 0, 1, 2], ![0, 0, 0, -2]]
theorem candidate27QuaternaryInclusion065Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 65)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 582)
        candidate27QuaternaryInclusion065Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 066 change computation. -/
def candidate27QuaternaryInclusion066Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 3], ![0, 1, 0, 5], ![0, 0, 1, 0], ![0, 0, 0, 2]]
theorem candidate27QuaternaryInclusion066Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 66)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 591)
        candidate27QuaternaryInclusion066Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 067 change computation. -/
def candidate27QuaternaryInclusion067Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, -9], ![0, 1, 0, -2], ![0, 0, 1, 3], ![0, 0, 0, -2]]
theorem candidate27QuaternaryInclusion067Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 67)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 596)
        candidate27QuaternaryInclusion067Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 068 change computation. -/
def candidate27QuaternaryInclusion068Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 5], ![0, 1, 0, 2], ![0, 0, 1, -1], ![0, 0, 0, 2]]
theorem candidate27QuaternaryInclusion068Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 68)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 599)
        candidate27QuaternaryInclusion068Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 069 change computation. -/
def candidate27QuaternaryInclusion069Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, -13], ![0, 1, 0, -2], ![0, 0, 1, -2], ![0, 0, 0, -2]]
theorem candidate27QuaternaryInclusion069Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 69)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 603)
        candidate27QuaternaryInclusion069Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 070 change computation. -/
def candidate27QuaternaryInclusion070Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, -10], ![0, 1, 0, -6], ![0, 0, 1, -1], ![0, 0, 0, -2]]
theorem candidate27QuaternaryInclusion070Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 70)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 608)
        candidate27QuaternaryInclusion070Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 071 change computation. -/
def candidate27QuaternaryInclusion071Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, -13], ![0, 1, 0, -1], ![0, 0, 1, -2], ![0, 0, 0, -2]]
theorem candidate27QuaternaryInclusion071Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 71)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 609)
        candidate27QuaternaryInclusion071Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 072 change computation. -/
def candidate27QuaternaryInclusion072Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, -12], ![0, 1, 0, -4], ![0, 0, 1, -1], ![0, 0, 0, -2]]
theorem candidate27QuaternaryInclusion072Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 72)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 613)
        candidate27QuaternaryInclusion072Change =
      true :=
  by decide +kernel

end Freely290
