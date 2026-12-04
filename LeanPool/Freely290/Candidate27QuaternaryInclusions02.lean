/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27UpgradeTargets

/-! # Candidate 27 quaternary inclusions 02

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

/-- The integral matrix for the candidate 27 quaternary inclusion 024 change computation. -/
def candidate27QuaternaryInclusion024Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, -13], ![0, 1, 0, -4], ![0, 0, 1, -3], ![0, 0, 0, -2]]
theorem candidate27QuaternaryInclusion024Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 24)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 370)
        candidate27QuaternaryInclusion024Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 025 change computation. -/
def candidate27QuaternaryInclusion025Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, -3], ![0, 1, 0, 7], ![0, 0, 1, 2], ![0, 0, 0, 2]]
theorem candidate27QuaternaryInclusion025Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 25)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 374)
        candidate27QuaternaryInclusion025Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 026 change computation. -/
def candidate27QuaternaryInclusion026Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, -14], ![0, 1, 0, -2], ![0, 0, 1, -1], ![0, 0, 0, -2]]
theorem candidate27QuaternaryInclusion026Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 26)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 382)
        candidate27QuaternaryInclusion026Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 027 change computation. -/
def candidate27QuaternaryInclusion027Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 3], ![0, 1, 0, 0], ![0, 0, 1, 3], ![0, 0, 0, 2]]
theorem candidate27QuaternaryInclusion027Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 27)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 388)
        candidate27QuaternaryInclusion027Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 028 change computation. -/
def candidate27QuaternaryInclusion028Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 6], ![0, 1, 0, 2], ![0, 0, 1, 1], ![0, 0, 0, 2]]
theorem candidate27QuaternaryInclusion028Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 28)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 393)
        candidate27QuaternaryInclusion028Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 029 change computation. -/
def candidate27QuaternaryInclusion029Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 2], ![0, 1, 0, 2], ![0, 0, 1, 5], ![0, 0, 0, 2]]
theorem candidate27QuaternaryInclusion029Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 29)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 405)
        candidate27QuaternaryInclusion029Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 030 change computation. -/
def candidate27QuaternaryInclusion030Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, -13], ![0, 1, 0, -2], ![0, 0, 1, 0], ![0, 0, 0, -2]]
theorem candidate27QuaternaryInclusion030Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 30)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 407)
        candidate27QuaternaryInclusion030Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 031 change computation. -/
def candidate27QuaternaryInclusion031Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, -7], ![0, 1, 0, -2], ![0, 0, 1, 3], ![0, 0, 0, -2]]
theorem candidate27QuaternaryInclusion031Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 31)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 417)
        candidate27QuaternaryInclusion031Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 032 change computation. -/
def candidate27QuaternaryInclusion032Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 6], ![0, 1, 0, 4], ![0, 0, 1, 3], ![0, 0, 0, 2]]
theorem candidate27QuaternaryInclusion032Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 32)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 423)
        candidate27QuaternaryInclusion032Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 033 change computation. -/
def candidate27QuaternaryInclusion033Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 7], ![0, 1, 0, 0], ![0, 0, 1, 1], ![0, 0, 0, 2]]
theorem candidate27QuaternaryInclusion033Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 33)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 425)
        candidate27QuaternaryInclusion033Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 034 change computation. -/
def candidate27QuaternaryInclusion034Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 6], ![0, 1, 0, 2], ![0, 0, 1, 1], ![0, 0, 0, 2]]
theorem candidate27QuaternaryInclusion034Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 34)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 429)
        candidate27QuaternaryInclusion034Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 035 change computation. -/
def candidate27QuaternaryInclusion035Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, -12], ![0, 1, 0, -4], ![0, 0, 1, -1], ![0, 0, 0, -2]]
theorem candidate27QuaternaryInclusion035Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 35)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 430)
        candidate27QuaternaryInclusion035Change =
      true :=
  by decide +kernel

end Freely290
