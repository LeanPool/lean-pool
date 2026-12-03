/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate22UpgradeTargets
public import LeanPool.Freely290.Candidate22Delta516Universal
public import LeanPool.Freely290.Candidate22Delta768Universal
public import LeanPool.Freely290.Candidate22Delta468BUniversal
public import LeanPool.Freely290.Candidate22Delta528Universal
public import LeanPool.Freely290.Candidate22Delta336Universal
public import LeanPool.Freely290.Candidate22Delta612Universal
public import LeanPool.Freely290.Candidate22Delta420Universal
public import LeanPool.Freely290.Candidate22Delta672Universal

/-! # Candidate 22 quad target proofs 01

Finite checks and representation data for escalation candidate 22.
-/


@[expose] public section
namespace Freely290

variable {M : Type*} [AddCommGroup M]

theorem oneTwoFiveNeighborTwentyTwoUpgradeQuadTarget08_universal_of_comp
    {Q : QuadraticForm ℤ M} (_hchecks : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (oneTwoFiveNeighborTwentyTwoUpgradeQuadTarget 8).toQuadraticForm') :
    Universal Q := by
  apply universal_of_comp f
  rw [hf]
  exact candidate22Delta516_universal

theorem oneTwoFiveNeighborTwentyTwoUpgradeQuadTarget09_universal_of_comp
    {Q : QuadraticForm ℤ M} (_hchecks : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (oneTwoFiveNeighborTwentyTwoUpgradeQuadTarget 9).toQuadraticForm') :
    Universal Q := by
  apply universal_of_comp f
  rw [hf]
  exact candidate22Delta768_universal

theorem oneTwoFiveNeighborTwentyTwoUpgradeQuadTarget10_universal_of_comp
    {Q : QuadraticForm ℤ M} (_hchecks : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (oneTwoFiveNeighborTwentyTwoUpgradeQuadTarget 10).toQuadraticForm') :
    Universal Q := by
  apply universal_of_comp f
  rw [hf]
  exact candidate22Delta468B_universal

theorem oneTwoFiveNeighborTwentyTwoUpgradeQuadTarget11_universal_of_comp
    {Q : QuadraticForm ℤ M} (_hchecks : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (oneTwoFiveNeighborTwentyTwoUpgradeQuadTarget 11).toQuadraticForm') :
    Universal Q := by
  apply universal_of_comp f
  rw [hf]
  exact candidate22Delta528_universal

theorem oneTwoFiveNeighborTwentyTwoUpgradeQuadTarget12_universal_of_comp
    {Q : QuadraticForm ℤ M} (_hchecks : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (oneTwoFiveNeighborTwentyTwoUpgradeQuadTarget 12).toQuadraticForm') :
    Universal Q := by
  apply universal_of_comp f
  rw [hf]
  exact candidate22Delta336_universal

theorem oneTwoFiveNeighborTwentyTwoUpgradeQuadTarget13_universal_of_comp
    {Q : QuadraticForm ℤ M} (_hchecks : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (oneTwoFiveNeighborTwentyTwoUpgradeQuadTarget 13).toQuadraticForm') :
    Universal Q := by
  apply universal_of_comp f
  rw [hf]
  exact candidate22Delta612_universal

theorem oneTwoFiveNeighborTwentyTwoUpgradeQuadTarget14_universal_of_comp
    {Q : QuadraticForm ℤ M} (_hchecks : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (oneTwoFiveNeighborTwentyTwoUpgradeQuadTarget 14).toQuadraticForm') :
    Universal Q := by
  apply universal_of_comp f
  rw [hf]
  exact candidate22Delta420_universal

theorem oneTwoFiveNeighborTwentyTwoUpgradeQuadTarget15_universal_of_comp
    {Q : QuadraticForm ℤ M} (_hchecks : Checks Q critical) (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (oneTwoFiveNeighborTwentyTwoUpgradeQuadTarget 15).toQuadraticForm') :
    Universal Q := by
  apply universal_of_comp f
  rw [hf]
  exact candidate22Delta672_universal

end Freely290
