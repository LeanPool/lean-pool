/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate22UpgradeTargets
public import LeanPool.Freely290.Candidate22Natural14Packed
public import LeanPool.Freely290.Candidate22Natural15Packed
public import LeanPool.Freely290.Candidate22Natural16Packed
public import LeanPool.Freely290.Candidate22Natural17Packed
public import LeanPool.Freely290.Candidate22Natural18Packed
public import LeanPool.Freely290.Candidate22Natural19Packed
public import LeanPool.Freely290.Candidate22Natural20Packed
public import LeanPool.Freely290.Candidate22Natural21Packed

/-! # Candidate 22 quad target proofs 04

Finite checks and representation data for escalation candidate 22.
-/


@[expose] public section
namespace Freely290

variable {M : Type*} [AddCommGroup M]

theorem oneTwoFiveNeighborTwentyTwoUpgradeQuadTarget32_universal_of_comp
    {Q : QuadraticForm ℤ M} (hchecks : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (oneTwoFiveNeighborTwentyTwoUpgradeQuadTarget 32).toQuadraticForm') :
    Universal Q := by exact candidate22Natural14Packed_universal_of_comp hchecks f hf

theorem oneTwoFiveNeighborTwentyTwoUpgradeQuadTarget33_universal_of_comp
    {Q : QuadraticForm ℤ M} (hchecks : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (oneTwoFiveNeighborTwentyTwoUpgradeQuadTarget 33).toQuadraticForm') :
    Universal Q := by exact candidate22Natural15Packed_universal_of_comp hchecks f hf

theorem oneTwoFiveNeighborTwentyTwoUpgradeQuadTarget34_universal_of_comp
    {Q : QuadraticForm ℤ M} (hchecks : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (oneTwoFiveNeighborTwentyTwoUpgradeQuadTarget 34).toQuadraticForm') :
    Universal Q := by exact candidate22Natural16Packed_universal_of_comp hchecks f hf

theorem oneTwoFiveNeighborTwentyTwoUpgradeQuadTarget35_universal_of_comp
    {Q : QuadraticForm ℤ M} (hchecks : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (oneTwoFiveNeighborTwentyTwoUpgradeQuadTarget 35).toQuadraticForm') :
    Universal Q := by exact candidate22Natural17Packed_universal_of_comp hchecks f hf

theorem oneTwoFiveNeighborTwentyTwoUpgradeQuadTarget36_universal_of_comp
    {Q : QuadraticForm ℤ M} (hchecks : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (oneTwoFiveNeighborTwentyTwoUpgradeQuadTarget 36).toQuadraticForm') :
    Universal Q := by exact candidate22Natural18Packed_universal_of_comp hchecks f hf

theorem oneTwoFiveNeighborTwentyTwoUpgradeQuadTarget37_universal_of_comp
    {Q : QuadraticForm ℤ M} (hchecks : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (oneTwoFiveNeighborTwentyTwoUpgradeQuadTarget 37).toQuadraticForm') :
    Universal Q := by exact candidate22Natural19Packed_universal_of_comp hchecks f hf

theorem oneTwoFiveNeighborTwentyTwoUpgradeQuadTarget38_universal_of_comp
    {Q : QuadraticForm ℤ M} (hchecks : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (oneTwoFiveNeighborTwentyTwoUpgradeQuadTarget 38).toQuadraticForm') :
    Universal Q := by exact candidate22Natural20Packed_universal_of_comp hchecks f hf

theorem oneTwoFiveNeighborTwentyTwoUpgradeQuadTarget39_universal_of_comp
    {Q : QuadraticForm ℤ M} (hchecks : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (oneTwoFiveNeighborTwentyTwoUpgradeQuadTarget 39).toQuadraticForm') :
    Universal Q := by exact candidate22Natural21Packed_universal_of_comp hchecks f hf

end Freely290
