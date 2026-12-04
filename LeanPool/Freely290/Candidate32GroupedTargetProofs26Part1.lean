/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate32FullUpgradeTargets
public import LeanPool.Freely290.Candidate32TwiceCrossCertificateCore
public import LeanPool.Freely290.Candidate32RationalExample05Chamber
public import LeanPool.Freely290.Candidate32RationalExample10Chamber

/-! # Candidate 32 grouped target proofs 26 part 1

Finite checks and representation data for escalation candidate 32.
-/


@[expose] public section
namespace Freely290

variable {M : Type*} [AddCommGroup M]

theorem candidate32GroupedQuadTarget430_universal_of_comp {Q : QuadraticForm ℤ M}
    (_ : ∀ x, 0 ≤ Q x) (_ : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate32FullUpgradeQuadTarget 430).toQuadraticForm') :
    Universal Q :=
  by
  have hh : Q.comp f = oneTwoFiveNeighborThirtyTwoUpgradeForm (5, 8, 16) :=
    hf.trans
      (matrixQuadraticEqCheck_sound (A := candidate32FullUpgradeQuadTarget 430) (B :=
        oneTwoFiveNeighborThirtyTwoUpgradeMatrix (5, 8, 16)) (by decide +kernel))
  apply universal_of_comp f
  rw [hh]
  exact
    matrixSubformCheck_universal
      (show
        matrixSubformCheck (oneTwoFiveNeighborThirtyTwoUpgradeMatrix (5, 8, 16))
            candidate32RationalExample05Matrix
            ![![1, 0, 0, -2], ![0, -1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, -1]] =
          true
        by decide +kernel)
      candidate32RationalExample05Chamber_universal

theorem candidate32GroupedQuadTarget431_universal_of_comp {Q : QuadraticForm ℤ M}
    (_ : ∀ x, 0 ≤ Q x) (_ : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate32FullUpgradeQuadTarget 431).toQuadraticForm') :
    Universal Q :=
  by
  have hh : Q.comp f = oneTwoFiveNeighborThirtyTwoUpgradeForm (5, 9, 19) :=
    hf.trans
      (matrixQuadraticEqCheck_sound (A := candidate32FullUpgradeQuadTarget 431) (B :=
        oneTwoFiveNeighborThirtyTwoUpgradeMatrix (5, 9, 19)) (by decide +kernel))
  apply universal_of_comp f
  rw [hh]
  exact
    matrixSubformCheck_universal
      (show
        matrixSubformCheck (oneTwoFiveNeighborThirtyTwoUpgradeMatrix (5, 9, 19))
            candidate32RationalExample10Matrix
            ![![1, 0, 0, -2], ![0, -1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, -1]] =
          true
        by decide +kernel)
      candidate32RationalExample10Chamber_universal

end Freely290
