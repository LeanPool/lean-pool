/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27UpgradeTargets

/-! # Candidate 27 quaternary inclusions 04

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

/-- The integral matrix for the candidate 27 quaternary inclusion 048 change computation. -/
def candidate27QuaternaryInclusion048Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, -10], ![0, 1, 0, -6], ![0, 0, 1, -1], ![0, 0, 0, -2]]
theorem candidate27QuaternaryInclusion048Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 48)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 501)
        candidate27QuaternaryInclusion048Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 049 change computation. -/
def candidate27QuaternaryInclusion049Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 7], ![0, 1, 0, 2], ![0, 0, 1, 1], ![0, 0, 0, 2]]
theorem candidate27QuaternaryInclusion049Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 49)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 515)
        candidate27QuaternaryInclusion049Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 050 change computation. -/
def candidate27QuaternaryInclusion050Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, -9], ![0, 1, 0, -6], ![0, 0, 1, -4], ![0, 0, 0, -2]]
theorem candidate27QuaternaryInclusion050Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 50)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 519)
        candidate27QuaternaryInclusion050Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 051 change computation. -/
def candidate27QuaternaryInclusion051Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 6], ![0, 1, 0, 2], ![0, 0, 1, -1], ![0, 0, 0, 2]]
theorem candidate27QuaternaryInclusion051Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 51)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 523)
        candidate27QuaternaryInclusion051Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 052 change computation. -/
def candidate27QuaternaryInclusion052Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, -9], ![0, 1, 0, -6], ![0, 0, 1, 0], ![0, 0, 0, -2]]
theorem candidate27QuaternaryInclusion052Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 52)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 530)
        candidate27QuaternaryInclusion052Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 053 change computation. -/
def candidate27QuaternaryInclusion053Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 3], ![0, 1, 0, 6], ![0, 0, 1, 0], ![0, 0, 0, 2]]
theorem candidate27QuaternaryInclusion053Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 53)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 536)
        candidate27QuaternaryInclusion053Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 054 change computation. -/
def candidate27QuaternaryInclusion054Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 3], ![0, 1, 0, 1], ![0, 0, 1, -4], ![0, 0, 0, 2]]
theorem candidate27QuaternaryInclusion054Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 54)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 542)
        candidate27QuaternaryInclusion054Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 056 change computation. -/
def candidate27QuaternaryInclusion056Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 7], ![0, 1, 0, 3], ![0, 0, 1, 0], ![0, 0, 0, 2]]
theorem candidate27QuaternaryInclusion056Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 56)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 546)
        candidate27QuaternaryInclusion056Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 057 change computation. -/
def candidate27QuaternaryInclusion057Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, -12], ![0, 1, 0, -4], ![0, 0, 1, -3], ![0, 0, 0, -2]]
theorem candidate27QuaternaryInclusion057Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 57)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 553)
        candidate27QuaternaryInclusion057Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 058 change computation. -/
def candidate27QuaternaryInclusion058Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, -13], ![0, 1, 0, -3], ![0, 0, 1, -2], ![0, 0, 0, -2]]
theorem candidate27QuaternaryInclusion058Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 58)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 555)
        candidate27QuaternaryInclusion058Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 059 change computation. -/
def candidate27QuaternaryInclusion059Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, -6], ![0, 1, 0, -6], ![0, 0, 1, -3], ![0, 0, 0, -2]]
theorem candidate27QuaternaryInclusion059Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 59)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 565)
        candidate27QuaternaryInclusion059Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 060 change computation. -/
def candidate27QuaternaryInclusion060Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, -11], ![0, 1, 0, -4], ![0, 0, 1, -1], ![0, 0, 0, -2]]
theorem candidate27QuaternaryInclusion060Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 60)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 571)
        candidate27QuaternaryInclusion060Change =
      true :=
  by decide +kernel

end Freely290
