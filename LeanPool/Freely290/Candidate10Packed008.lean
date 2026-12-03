/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate10Packed001

/-! # Candidate 10 packed 008

Finite checks and representation data for escalation candidate 10.
-/


@[expose] public section
namespace Freely290

theorem candidate10Packed008_universal :
    Universal
      (oneTwoThreeNeighborTenUpgradeForm
        oneTwoThreeNeighborTenUpgradeCertificate008Code) :=
  by
  intro n hn
  apply
    matrixSubformCheck_represents (A :=
      oneTwoThreeNeighborTenUpgradeMatrix oneTwoThreeNeighborTenUpgradeCertificate008Code)
      (B :=
      oneTwoThreeNeighborTenUpgradeMatrix oneTwoThreeNeighborTenUpgradeCertificate001Code)
      (T := ![![-1, -1, 2, 0], ![0, 1, 0, -1], ![0, 0, 1, -1], ![0, 0, 0, -1]])
      (by decide +kernel)
  exact candidate10Packed001_universal n hn

theorem candidate10Packed008_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f =
        oneTwoThreeNeighborTenUpgradeForm
          oneTwoThreeNeighborTenUpgradeCertificate008Code) :
    Universal Q := by
  apply universal_of_comp f
  rw [hf]
  exact candidate10Packed008_universal

end Freely290
