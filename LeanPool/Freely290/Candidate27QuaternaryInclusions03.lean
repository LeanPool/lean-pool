/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27UpgradeTargets

/-! # Candidate 27 quaternary inclusions 03

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

/-- The integral matrix for the candidate 27 quaternary inclusion 036 change computation. -/
def candidate27QuaternaryInclusion036Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 3], ![0, 1, 0, 5], ![0, 0, 1, 0], ![0, 0, 0, 2]]
theorem candidate27QuaternaryInclusion036Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 36)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 434)
        candidate27QuaternaryInclusion036Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 037 change computation. -/
def candidate27QuaternaryInclusion037Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 6], ![0, 1, 0, 0], ![0, 0, 1, -1], ![0, 0, 0, 2]]
theorem candidate27QuaternaryInclusion037Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 37)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 443)
        candidate27QuaternaryInclusion037Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 038 change computation. -/
def candidate27QuaternaryInclusion038Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, -3], ![0, 1, 0, 4], ![0, 0, 1, -3], ![0, 0, 0, 2]]
theorem candidate27QuaternaryInclusion038Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 38)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 448)
        candidate27QuaternaryInclusion038Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 039 change computation. -/
def candidate27QuaternaryInclusion039Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, -13], ![0, 1, 0, -4], ![0, 0, 1, -1], ![0, 0, 0, -2]]
theorem candidate27QuaternaryInclusion039Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 39)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 451)
        candidate27QuaternaryInclusion039Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 040 change computation. -/
def candidate27QuaternaryInclusion040Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 7], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, 2]]
theorem candidate27QuaternaryInclusion040Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 40)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 455)
        candidate27QuaternaryInclusion040Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 041 change computation. -/
def candidate27QuaternaryInclusion041Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, -13], ![0, 1, 0, -2], ![0, 0, 1, 0], ![0, 0, 0, -2]]
theorem candidate27QuaternaryInclusion041Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 41)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 461)
        candidate27QuaternaryInclusion041Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 042 change computation. -/
def candidate27QuaternaryInclusion042Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 6], ![0, 1, 0, 0], ![0, 0, 1, 3], ![0, 0, 0, 2]]
theorem candidate27QuaternaryInclusion042Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 42)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 465)
        candidate27QuaternaryInclusion042Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 043 change computation. -/
def candidate27QuaternaryInclusion043Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 7], ![0, 1, 0, -1], ![0, 0, 1, 0], ![0, 0, 0, 2]]
theorem candidate27QuaternaryInclusion043Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 43)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 467)
        candidate27QuaternaryInclusion043Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 044 change computation. -/
def candidate27QuaternaryInclusion044Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, -9], ![0, 1, 0, -6], ![0, 0, 1, 1], ![0, 0, 0, -2]]
theorem candidate27QuaternaryInclusion044Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 44)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 470)
        candidate27QuaternaryInclusion044Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 045 change computation. -/
def candidate27QuaternaryInclusion045Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 7], ![0, 1, 0, 1], ![0, 0, 1, 0], ![0, 0, 0, 2]]
theorem candidate27QuaternaryInclusion045Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 45)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 490)
        candidate27QuaternaryInclusion045Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 046 change computation. -/
def candidate27QuaternaryInclusion046Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, -13], ![0, 1, 0, -2], ![0, 0, 1, -3], ![0, 0, 0, -2]]
theorem candidate27QuaternaryInclusion046Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 46)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 493)
        candidate27QuaternaryInclusion046Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 047 change computation. -/
def candidate27QuaternaryInclusion047Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, -10], ![0, 1, 0, 0], ![0, 0, 1, 3], ![0, 0, 0, -2]]
theorem candidate27QuaternaryInclusion047Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 47)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 496)
        candidate27QuaternaryInclusion047Change =
      true :=
  by decide +kernel

end Freely290
