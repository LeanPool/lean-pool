/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate27UpgradeTargets

/-! # Candidate 27 quaternary inclusions 07

Finite checks and representation data for escalation candidate 27.
-/


@[expose] public section
namespace Freely290

/-- The integral matrix for the candidate 27 quaternary inclusion 085 change computation. -/
def candidate27QuaternaryInclusion085Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, -11], ![0, 1, 0, -2], ![0, 0, 1, -1], ![0, 0, 0, -2]]
theorem candidate27QuaternaryInclusion085Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 85)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 687)
        candidate27QuaternaryInclusion085Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 086 change computation. -/
def candidate27QuaternaryInclusion086Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, -10], ![0, 1, 0, -4], ![0, 0, 1, 1], ![0, 0, 0, -2]]
theorem candidate27QuaternaryInclusion086Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 86)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 688)
        candidate27QuaternaryInclusion086Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 087 change computation. -/
def candidate27QuaternaryInclusion087Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 5], ![0, 1, 0, 4], ![0, 0, 1, 1], ![0, 0, 0, 2]]
theorem candidate27QuaternaryInclusion087Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 87)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 691)
        candidate27QuaternaryInclusion087Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 088 change computation. -/
def candidate27QuaternaryInclusion088Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, -9], ![0, 1, 0, 0], ![0, 0, 1, 3], ![0, 0, 0, -2]]
theorem candidate27QuaternaryInclusion088Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 88)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 693)
        candidate27QuaternaryInclusion088Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 089 change computation. -/
def candidate27QuaternaryInclusion089Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, -11], ![0, 1, 0, -4], ![0, 0, 1, -1], ![0, 0, 0, -2]]
theorem candidate27QuaternaryInclusion089Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 89)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 700)
        candidate27QuaternaryInclusion089Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 090 change computation. -/
def candidate27QuaternaryInclusion090Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 5], ![0, 1, 0, 2], ![0, 0, 1, 3], ![0, 0, 0, 2]]
theorem candidate27QuaternaryInclusion090Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 90)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 702)
        candidate27QuaternaryInclusion090Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 091 change computation. -/
def candidate27QuaternaryInclusion091Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 4], ![0, 1, 0, 2], ![0, 0, 1, -3], ![0, 0, 0, 2]]
theorem candidate27QuaternaryInclusion091Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 91)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 705)
        candidate27QuaternaryInclusion091Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 092 change computation. -/
def candidate27QuaternaryInclusion092Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, -12], ![0, 1, 0, -2], ![0, 0, 1, -1], ![0, 0, 0, -2]]
theorem candidate27QuaternaryInclusion092Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 92)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 708)
        candidate27QuaternaryInclusion092Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 094 change computation. -/
def candidate27QuaternaryInclusion094Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 8], ![0, 1, 0, 2], ![0, 0, 1, 1], ![0, 0, 0, 2]]
theorem candidate27QuaternaryInclusion094Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 94)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 717)
        candidate27QuaternaryInclusion094Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 095 change computation. -/
def candidate27QuaternaryInclusion095Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 8], ![0, 1, 0, 0], ![0, 0, 1, 1], ![0, 0, 0, 2]]
theorem candidate27QuaternaryInclusion095Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 95)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 719)
        candidate27QuaternaryInclusion095Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 096 change computation. -/
def candidate27QuaternaryInclusion096Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 7], ![0, 1, 0, 2], ![0, 0, 1, -1], ![0, 0, 0, 2]]
theorem candidate27QuaternaryInclusion096Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 96)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 723)
        candidate27QuaternaryInclusion096Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 27 quaternary inclusion 097 change computation. -/
def candidate27QuaternaryInclusion097Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 7], ![0, 1, 0, 1], ![0, 0, 1, 2], ![0, 0, 0, 2]]
theorem candidate27QuaternaryInclusion097Check :
    matrixSubformCheck (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 97)
        (oneTwoFiveNeighborTwentySevenUpgradeQuadTarget 724)
        candidate27QuaternaryInclusion097Change =
      true :=
  by decide +kernel

end Freely290
