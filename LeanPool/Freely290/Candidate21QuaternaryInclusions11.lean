/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate21FullUpgradeTargets

/-! # Candidate 21 quaternary inclusions 11

Finite checks and representation data for escalation candidate 21.
-/


@[expose] public section
namespace Freely290

/-- The integral matrix for the candidate 21 quaternary inclusion 132 change computation. -/
def candidate21QuaternaryInclusion132Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 9], ![0, 1, 0, 3], ![0, 0, 1, 2], ![0, 0, 0, 2]]
theorem candidate21QuaternaryInclusion132Check :
    matrixSubformCheck (candidate21FullUpgradeQuadTarget 132)
        (candidate21FullUpgradeQuadTarget 527) candidate21QuaternaryInclusion132Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 21 quaternary inclusion 133 change computation. -/
def candidate21QuaternaryInclusion133Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, 9], ![0, 1, 0, 1], ![0, 0, 1, 1], ![0, 0, 0, 2]]
theorem candidate21QuaternaryInclusion133Check :
    matrixSubformCheck (candidate21FullUpgradeQuadTarget 133)
        (candidate21FullUpgradeQuadTarget 530) candidate21QuaternaryInclusion133Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 21 quaternary inclusion 134 change computation. -/
def candidate21QuaternaryInclusion134Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, -9], ![0, 1, 0, -4], ![0, 0, 1, -2], ![0, 0, 0, -2]]
theorem candidate21QuaternaryInclusion134Check :
    matrixSubformCheck (candidate21FullUpgradeQuadTarget 134)
        (candidate21FullUpgradeQuadTarget 532) candidate21QuaternaryInclusion134Change =
      true :=
  by decide +kernel

/-- The integral matrix for the candidate 21 quaternary inclusion 135 change computation. -/
def candidate21QuaternaryInclusion135Change : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 0, 0, -8], ![0, 1, 0, -4], ![0, 0, 1, -1], ![0, 0, 0, -2]]
theorem candidate21QuaternaryInclusion135Check :
    matrixSubformCheck (candidate21FullUpgradeQuadTarget 135)
        (candidate21FullUpgradeQuadTarget 536) candidate21QuaternaryInclusion135Change =
      true :=
  by decide +kernel

end Freely290
