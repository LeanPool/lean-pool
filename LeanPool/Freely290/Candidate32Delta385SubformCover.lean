/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate32Delta385Certificate
public import LeanPool.Freely290.Candidate32TwiceCrossCertificateCore

/-! # Candidate 32 delta 385 subform cover

Finite checks and representation data for escalation candidate 32.
-/


@[expose] public section

namespace Freely290

/-- The finite indices used in the candidate 32 delta 385 covered table. -/
def candidate32Delta385CoveredCode : Fin 4 → OneTwoFiveNeighborThirtyTwoUpgradeCode :=
  ![(2, 5, 22), (2, 15, 10), (12, 5, 22), (12, 15, 10)]

/-- The integral matrix for the candidate 32 delta 385 covered change computation. -/
def candidate32Delta385CoveredChange : Fin 4 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![-1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]]

theorem candidate32Delta385Covered_checked :
    ∀ i : Fin 4,
      matrixSubformCheck
          (oneTwoFiveNeighborThirtyTwoUpgradeMatrix (candidate32Delta385CoveredCode i))
          candidate32Delta385Matrix (candidate32Delta385CoveredChange i) =
        true :=
  by decide +kernel

theorem candidate32Delta385Covered_universal (i : Fin 4) :
    Universal
      (oneTwoFiveNeighborThirtyTwoUpgradeForm (candidate32Delta385CoveredCode i)) :=
  matrixSubformCheck_universal (candidate32Delta385Covered_checked i)
    candidate32Delta385_universal

/-- The finite indices used in the candidate 32 delta 385 covered table. -/
def candidate32Delta385CoveredCodes : Finset OneTwoFiveNeighborThirtyTwoUpgradeCode :=
  Finset.univ.image candidate32Delta385CoveredCode

theorem universal_of_mem_candidate32Delta385CoveredCodes
    {c : OneTwoFiveNeighborThirtyTwoUpgradeCode}
    (hc : c ∈ candidate32Delta385CoveredCodes) :
    Universal (oneTwoFiveNeighborThirtyTwoUpgradeForm c) :=
  by
  obtain ⟨i, _hi, rfl⟩ := Finset.mem_image.mp hc
  exact candidate32Delta385Covered_universal i

end Freely290
