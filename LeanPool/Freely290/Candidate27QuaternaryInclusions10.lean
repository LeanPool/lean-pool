/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27UpgradeTargets

/-! # Candidate 27 quaternary inclusions 10

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

/-- The integral matrix for the candidate 27 quaternary inclusion 124 change computation. -/
def candidate27QuaternaryInclusion124Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, -1], ![0, 1, 0, 6], ![0, 0, 1, 1], ![0, 0, 0, 2]]
theorem candidate27QuaternaryInclusion124Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 124)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 834)
        candidate27QuaternaryInclusion124Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 125 change computation. -/
def candidate27QuaternaryInclusion125Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, -10], ![0, 1, 0, -2], ![0, 0, 1, 1], ![0, 0, 0, -2]]
theorem candidate27QuaternaryInclusion125Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 125)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 837)
        candidate27QuaternaryInclusion125Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 126 change computation. -/
def candidate27QuaternaryInclusion126Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 8], ![0, 1, 0, 2], ![0, 0, 1, 1], ![0, 0, 0, 2]]
theorem candidate27QuaternaryInclusion126Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 126)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 839)
        candidate27QuaternaryInclusion126Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 127 change computation. -/
def candidate27QuaternaryInclusion127Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 9], ![0, 1, 0, 0], ![0, 0, 1, 3], ![0, 0, 0, 2]]
theorem candidate27QuaternaryInclusion127Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 127)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 845)
        candidate27QuaternaryInclusion127Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 128 change computation. -/
def candidate27QuaternaryInclusion128Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 8], ![0, 1, 0, 0], ![0, 0, 1, 1], ![0, 0, 0, 2]]
theorem candidate27QuaternaryInclusion128Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 128)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 847)
        candidate27QuaternaryInclusion128Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 129 change computation. -/
def candidate27QuaternaryInclusion129Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 5], ![0, 1, 0, 2], ![0, 0, 1, -2], ![0, 0, 0, 2]]
theorem candidate27QuaternaryInclusion129Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 129)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 850)
        candidate27QuaternaryInclusion129Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 130 change computation. -/
def candidate27QuaternaryInclusion130Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 7], ![0, 1, 0, 0], ![0, 0, 1, -1], ![0, 0, 0, 2]]
theorem candidate27QuaternaryInclusion130Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 130)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 853)
        candidate27QuaternaryInclusion130Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 131 change computation. -/
def candidate27QuaternaryInclusion131Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, -10], ![0, 1, 0, -2], ![0, 0, 1, -3], ![0, 0, 0, -2]]
theorem candidate27QuaternaryInclusion131Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 131)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 857)
        candidate27QuaternaryInclusion131Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 133 change computation. -/
def candidate27QuaternaryInclusion133Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, -9], ![0, 1, 0, -4], ![0, 0, 1, 0], ![0, 0, 0, -2]]
theorem candidate27QuaternaryInclusion133Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 133)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 864)
        candidate27QuaternaryInclusion133Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 135 change computation. -/
def candidate27QuaternaryInclusion135Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 9], ![0, 1, 0, 2], ![0, 0, 1, 1], ![0, 0, 0, 2]]
theorem candidate27QuaternaryInclusion135Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 135)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 868)
        candidate27QuaternaryInclusion135Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 136 change computation. -/
def candidate27QuaternaryInclusion136Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, -11], ![0, 1, 0, -2], ![0, 0, 1, -1], ![0, 0, 0, -2]]
theorem candidate27QuaternaryInclusion136Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 136)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 870)
        candidate27QuaternaryInclusion136Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 137 change computation. -/
def candidate27QuaternaryInclusion137Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, -6], ![0, 1, 0, -2], ![0, 0, 1, 3], ![0, 0, 0, -2]]
theorem candidate27QuaternaryInclusion137Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 137)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 872)
        candidate27QuaternaryInclusion137Change =
      true :=
  by decide +kernel

end Freely290
