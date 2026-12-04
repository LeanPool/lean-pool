/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate32FullUpgradeTargets
public import LeanPool.Freely290.Candidate32TwiceCrossCertificateCore
public import LeanPool.Freely290.Candidate32RationalExample11Chamber
public import LeanPool.Freely290.Candidate32RationalExample02Chamber

/-! # Candidate 32 grouped target proofs 18 part 0

Finite checks and representation data for escalation candidate 32.
-/


@[expose] public section
namespace Freely290

variable {M : Type*} [AddCommGroup M]

theorem candidate32GroupedQuadTarget298_universal_of_comp {Q : QuadraticForm ℤ M}
    (_ : ∀ x, 0 ≤ Q x) (_ : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate32FullUpgradeQuadTarget 298).toQuadraticForm') :
    Universal Q :=
  by
  have hh : Q.comp f = oneTwoFiveNeighborThirtyTwoUpgradeForm (3, 7, 18) :=
    hf.trans
      (matrixQuadraticEqCheck_sound (A := candidate32FullUpgradeQuadTarget 298) (B :=
        oneTwoFiveNeighborThirtyTwoUpgradeMatrix (3, 7, 18)) (by decide +kernel))
  apply universal_of_comp f
  rw [hh]
  exact
    matrixSubformCheck_universal
      (show
        matrixSubformCheck (oneTwoFiveNeighborThirtyTwoUpgradeMatrix (3, 7, 18))
            candidate32RationalExample11Matrix
            ![![1, 0, 0, -4], ![0, -1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, -1]] =
          true
        by decide +kernel)
      candidate32RationalExample11Chamber_universal

theorem candidate32GroupedQuadTarget299_universal_of_comp {Q : QuadraticForm ℤ M}
    (_ : ∀ x, 0 ≤ Q x) (_ : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate32FullUpgradeQuadTarget 299).toQuadraticForm') :
    Universal Q :=
  by
  have hh : Q.comp f = oneTwoFiveNeighborThirtyTwoUpgradeForm (5, 7, 9) :=
    hf.trans
      (matrixQuadraticEqCheck_sound (A := candidate32FullUpgradeQuadTarget 299) (B :=
        oneTwoFiveNeighborThirtyTwoUpgradeMatrix (5, 7, 9)) (by decide +kernel))
  apply universal_of_comp f
  rw [hh]
  exact
    matrixSubformCheck_universal
      (show
        matrixSubformCheck (oneTwoFiveNeighborThirtyTwoUpgradeMatrix (5, 7, 9))
            candidate32RationalExample02Matrix
            ![![1, 0, 0, -2], ![0, -1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, -1]] =
          true
        by decide +kernel)
      candidate32RationalExample02Chamber_universal

end Freely290
