/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate32FullUpgradeTargets
public import LeanPool.Freely290.Candidate32NaturalMixedCoset106Packed
public import LeanPool.Freely290.Candidate32CosetParity108

/-! # Candidate 32 grouped target proofs 16 part 0

Finite checks and representation data for escalation candidate 32.
-/


@[expose] public section
namespace Freely290

variable {M : Type*} [AddCommGroup M]

theorem candidate32GroupedQuadTarget269_universal_of_comp {Q : QuadraticForm ℤ M}
    (_ : ∀ x, 0 ≤ Q x) (hchecks : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate32FullUpgradeQuadTarget 269).toQuadraticForm') :
    Universal Q :=
  by
  apply candidate32NaturalMixedCoset106Packed_universal_of_comp hchecks f
  exact
    hf.trans
      (matrixQuadraticEqCheck_sound (B := candidate32NaturalMixedCoset106Matrix)
        (by decide +kernel))

theorem candidate32GroupedQuadTarget271_universal_of_comp {Q : QuadraticForm ℤ M}
    (_ : ∀ x, 0 ≤ Q x) (_ : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate32FullUpgradeQuadTarget 271).toQuadraticForm') :
    Universal Q :=
  by
  have hh : Q.comp f = oneTwoFiveNeighborThirtyTwoUpgradeForm (4, 9, 8) :=
    hf.trans
      (matrixQuadraticEqCheck_sound (A := candidate32FullUpgradeQuadTarget 271) (B :=
        oneTwoFiveNeighborThirtyTwoUpgradeMatrix (4, 9, 8)) (by decide +kernel))
  apply universal_of_comp f
  rw [hh]
  exact candidate32CosetParity108_universal

end Freely290
