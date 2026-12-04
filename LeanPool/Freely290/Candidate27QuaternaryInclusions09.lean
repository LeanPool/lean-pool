/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27UpgradeTargets

/-! # Candidate 27 quaternary inclusions 09

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

/-- The integral matrix for the candidate 27 quaternary inclusion 111 change computation. -/
def candidate27QuaternaryInclusion111Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, -8], ![0, 1, 0, -4], ![0, 0, 1, -1], ![0, 0, 0, -2]]
theorem candidate27QuaternaryInclusion111Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 111)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 779)
        candidate27QuaternaryInclusion111Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 112 change computation. -/
def candidate27QuaternaryInclusion112Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 7], ![0, 1, 0, 1], ![0, 0, 1, 2], ![0, 0, 0, 2]]
theorem candidate27QuaternaryInclusion112Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 112)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 784)
        candidate27QuaternaryInclusion112Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 114 change computation. -/
def candidate27QuaternaryInclusion114Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 9], ![0, 1, 0, 1], ![0, 0, 1, 0], ![0, 0, 0, 2]]
theorem candidate27QuaternaryInclusion114Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 114)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 789)
        candidate27QuaternaryInclusion114Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 115 change computation. -/
def candidate27QuaternaryInclusion115Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 7], ![0, 1, 0, 3], ![0, 0, 1, 0], ![0, 0, 0, 2]]
theorem candidate27QuaternaryInclusion115Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 115)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 794)
        candidate27QuaternaryInclusion115Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 116 change computation. -/
def candidate27QuaternaryInclusion116Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, -11], ![0, 1, 0, -2], ![0, 0, 1, -2], ![0, 0, 0, -2]]
theorem candidate27QuaternaryInclusion116Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 116)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 798)
        candidate27QuaternaryInclusion116Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 117 change computation. -/
def candidate27QuaternaryInclusion117Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 8], ![0, 1, 0, 0], ![0, 0, 1, 1], ![0, 0, 0, 2]]
theorem candidate27QuaternaryInclusion117Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 117)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 803)
        candidate27QuaternaryInclusion117Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 118 change computation. -/
def candidate27QuaternaryInclusion118Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, -11], ![0, 1, 0, -3], ![0, 0, 1, -2], ![0, 0, 0, -2]]
theorem candidate27QuaternaryInclusion118Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 118)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 808)
        candidate27QuaternaryInclusion118Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 119 change computation. -/
def candidate27QuaternaryInclusion119Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, -10], ![0, 1, 0, -4], ![0, 0, 1, -1], ![0, 0, 0, -2]]
theorem candidate27QuaternaryInclusion119Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 119)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 812)
        candidate27QuaternaryInclusion119Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 120 change computation. -/
def candidate27QuaternaryInclusion120Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 3], ![0, 1, 0, 3], ![0, 0, 1, 4], ![0, 0, 0, 2]]
theorem candidate27QuaternaryInclusion120Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 120)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 816)
        candidate27QuaternaryInclusion120Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 121 change computation. -/
def candidate27QuaternaryInclusion121Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, -11], ![0, 1, 0, -2], ![0, 0, 1, -1], ![0, 0, 0, -2]]
theorem candidate27QuaternaryInclusion121Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 121)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 824)
        candidate27QuaternaryInclusion121Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 122 change computation. -/
def candidate27QuaternaryInclusion122Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 5], ![0, 1, 0, 4], ![0, 0, 1, -1], ![0, 0, 0, 2]]
theorem candidate27QuaternaryInclusion122Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 122)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 829)
        candidate27QuaternaryInclusion122Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 123 change computation. -/
def candidate27QuaternaryInclusion123Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 5], ![0, 1, 0, 4], ![0, 0, 1, 2], ![0, 0, 0, 2]]
theorem candidate27QuaternaryInclusion123Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 123)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 833)
        candidate27QuaternaryInclusion123Change =
      true :=
  by decide +kernel

end Freely290
