/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27UpgradeTargets

/-! # Candidate 27 quaternary inclusions 11

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

/-- The integral matrix for the candidate 27 quaternary inclusion 138 change computation. -/
def candidate27QuaternaryInclusion138Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 7], ![0, 1, 0, 3], ![0, 0, 1, 0], ![0, 0, 0, 2]]
theorem candidate27QuaternaryInclusion138Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 138)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 881)
        candidate27QuaternaryInclusion138Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 139 change computation. -/
def candidate27QuaternaryInclusion139Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 9], ![0, 1, 0, 1], ![0, 0, 1, 0], ![0, 0, 0, 2]]
theorem candidate27QuaternaryInclusion139Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 139)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 886)
        candidate27QuaternaryInclusion139Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 140 change computation. -/
def candidate27QuaternaryInclusion140Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, -6], ![0, 1, 0, -6], ![0, 0, 1, -3], ![0, 0, 0, -2]]
theorem candidate27QuaternaryInclusion140Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 140)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 888)
        candidate27QuaternaryInclusion140Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 141 change computation. -/
def candidate27QuaternaryInclusion141Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, -7], ![0, 1, 0, -2], ![0, 0, 1, 2], ![0, 0, 0, -2]]
theorem candidate27QuaternaryInclusion141Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 141)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 891)
        candidate27QuaternaryInclusion141Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 142 change computation. -/
def candidate27QuaternaryInclusion142Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, -9], ![0, 1, 0, -4], ![0, 0, 1, 0], ![0, 0, 0, -2]]
theorem candidate27QuaternaryInclusion142Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 142)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 892)
        candidate27QuaternaryInclusion142Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 143 change computation. -/
def candidate27QuaternaryInclusion143Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 9], ![0, 1, 0, 0], ![0, 0, 1, 1], ![0, 0, 0, 2]]
theorem candidate27QuaternaryInclusion143Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 143)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 895)
        candidate27QuaternaryInclusion143Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 144 change computation. -/
def candidate27QuaternaryInclusion144Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 7], ![0, 1, 0, 3], ![0, 0, 1, 0], ![0, 0, 0, 2]]
theorem candidate27QuaternaryInclusion144Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 144)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 896)
        candidate27QuaternaryInclusion144Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 145 change computation. -/
def candidate27QuaternaryInclusion145Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, -9], ![0, 1, 0, -2], ![0, 0, 1, 1], ![0, 0, 0, -2]]
theorem candidate27QuaternaryInclusion145Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 145)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 899)
        candidate27QuaternaryInclusion145Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 146 change computation. -/
def candidate27QuaternaryInclusion146Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, -9], ![0, 1, 0, -4], ![0, 0, 1, 0], ![0, 0, 0, -2]]
theorem candidate27QuaternaryInclusion146Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 146)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 901)
        candidate27QuaternaryInclusion146Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 147 change computation. -/
def candidate27QuaternaryInclusion147Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, -10], ![0, 1, 0, -2], ![0, 0, 1, -1], ![0, 0, 0, -2]]
theorem candidate27QuaternaryInclusion147Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 147)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 904)
        candidate27QuaternaryInclusion147Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 148 change computation. -/
def candidate27QuaternaryInclusion148Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, -9], ![0, 1, 0, -4], ![0, 0, 1, -2], ![0, 0, 0, -2]]
theorem candidate27QuaternaryInclusion148Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 148)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 911)
        candidate27QuaternaryInclusion148Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 149 change computation. -/
def candidate27QuaternaryInclusion149Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 3], ![0, 1, 0, 6], ![0, 0, 1, 0], ![0, 0, 0, 2]]
theorem candidate27QuaternaryInclusion149Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 149)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 919)
        candidate27QuaternaryInclusion149Change =
      true :=
  by decide +kernel

end Freely290
