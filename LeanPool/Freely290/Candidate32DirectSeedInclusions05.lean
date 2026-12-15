/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate32FullUpgradeTargets
public import LeanPool.Freely290.ClosedPrimeTernarySubform

/-! # Candidate 32 direct seed inclusions 05

Finite checks and representation data for escalation candidate 32.
-/


@[expose] public section
namespace Freely290

theorem candidate32ClosedSeedQuadTarget143_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hQ : ∀ x, 0 ≤ Q x) (hc : Checks Q critical)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate32FullUpgradeQuadTarget 143).toQuadraticForm') :
    Universal Q :=
  by
  let T : Matrix (Fin 4) (Fin 3) ℤ := ![![1, 0, 2], ![0, -1, 0], ![0, 0, 0], ![0, 0, 1]]
  exact
    ClosedPrimeTernarySubform.universal_of_matrix (.regular 18) T (by decide +kernel) hQ
      hc f hf

theorem candidate32ClosedSeedQuadTarget146_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hQ : ∀ x, 0 ≤ Q x) (hc : Checks Q critical)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate32FullUpgradeQuadTarget 146).toQuadraticForm') :
    Universal Q :=
  by
  let T : Matrix (Fin 4) (Fin 3) ℤ :=
    ![![1, 0, -2], ![0, -1, -1], ![0, 0, 0], ![0, 0, -1]]
  exact
    ClosedPrimeTernarySubform.universal_of_matrix (.regular 21) T (by decide +kernel) hQ
      hc f hf

theorem candidate32ClosedSeedQuadTarget151_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hQ : ∀ x, 0 ≤ Q x) (hc : Checks Q critical)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate32FullUpgradeQuadTarget 151).toQuadraticForm') :
    Universal Q :=
  by
  let T : Matrix (Fin 4) (Fin 3) ℤ := ![![1, 0, 2], ![0, -1, 0], ![0, 0, 0], ![0, 0, 1]]
  exact
    ClosedPrimeTernarySubform.universal_of_matrix (.regular 18) T (by decide +kernel) hQ
      hc f hf

theorem candidate32ClosedSeedQuadTarget152_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hQ : ∀ x, 0 ≤ Q x) (hc : Checks Q critical)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate32FullUpgradeQuadTarget 152).toQuadraticForm') :
    Universal Q :=
  by
  let T : Matrix (Fin 4) (Fin 3) ℤ := ![![1, 0, 2], ![0, -1, 0], ![0, 0, 0], ![0, 0, 1]]
  exact
    ClosedPrimeTernarySubform.universal_of_matrix (.regular 18) T (by decide +kernel) hQ
      hc f hf

theorem candidate32ClosedSeedQuadTarget155_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hQ : ∀ x, 0 ≤ Q x) (hc : Checks Q critical)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate32FullUpgradeQuadTarget 155).toQuadraticForm') :
    Universal Q :=
  by
  let T : Matrix (Fin 4) (Fin 3) ℤ :=
    ![![1, 0, -2], ![0, -1, -1], ![0, 0, 0], ![0, 0, -1]]
  exact
    ClosedPrimeTernarySubform.universal_of_matrix (.regular 21) T (by decide +kernel) hQ
      hc f hf

theorem candidate32ClosedSeedQuadTarget156_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hQ : ∀ x, 0 ≤ Q x) (hc : Checks Q critical)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate32FullUpgradeQuadTarget 156).toQuadraticForm') :
    Universal Q :=
  by
  let T : Matrix (Fin 4) (Fin 3) ℤ :=
    ![![1, 0, -2], ![0, -1, -1], ![0, 0, 1], ![0, 0, -1]]
  exact
    ClosedPrimeTernarySubform.universal_of_matrix (.regular 22) T (by decide +kernel) hQ
      hc f hf

theorem candidate32ClosedSeedQuadTarget163_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hQ : ∀ x, 0 ≤ Q x) (hc : Checks Q critical)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate32FullUpgradeQuadTarget 163).toQuadraticForm') :
    Universal Q :=
  by
  let T : Matrix (Fin 4) (Fin 3) ℤ :=
    ![![1, 0, -2], ![0, -1, -1], ![0, 0, 0], ![0, 0, -1]]
  exact
    ClosedPrimeTernarySubform.universal_of_matrix (.regular 21) T (by decide +kernel) hQ
      hc f hf

theorem candidate32ClosedSeedQuadTarget167_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hQ : ∀ x, 0 ≤ Q x) (hc : Checks Q critical)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate32FullUpgradeQuadTarget 167).toQuadraticForm') :
    Universal Q :=
  by
  let T : Matrix (Fin 4) (Fin 3) ℤ :=
    ![![1, 0, -2], ![0, -1, -1], ![0, 0, 0], ![0, 0, -1]]
  exact
    ClosedPrimeTernarySubform.universal_of_matrix (.regular 21) T (by decide +kernel) hQ
      hc f hf

theorem candidate32ClosedSeedQuadTarget169_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hQ : ∀ x, 0 ≤ Q x) (hc : Checks Q critical)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate32FullUpgradeQuadTarget 169).toQuadraticForm') :
    Universal Q :=
  by
  let T : Matrix (Fin 4) (Fin 3) ℤ := ![![1, 0, 0], ![0, -1, -2], ![0, 0, 0], ![0, 0, -1]]
  exact
    ClosedPrimeTernarySubform.universal_of_matrix (.regular 22) T (by decide +kernel) hQ
      hc f hf

theorem candidate32ClosedSeedQuadTarget181_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hQ : ∀ x, 0 ≤ Q x) (hc : Checks Q critical)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate32FullUpgradeQuadTarget 181).toQuadraticForm') :
    Universal Q :=
  by
  let T : Matrix (Fin 4) (Fin 3) ℤ :=
    ![![1, 0, -2], ![0, -1, -1], ![0, 0, -1], ![0, 0, -1]]
  exact
    ClosedPrimeTernarySubform.universal_of_matrix (.regular 22) T (by decide +kernel) hQ
      hc f hf

theorem candidate32ClosedSeedQuadTarget189_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hQ : ∀ x, 0 ≤ Q x) (hc : Checks Q critical)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate32FullUpgradeQuadTarget 189).toQuadraticForm') :
    Universal Q :=
  by
  let T : Matrix (Fin 4) (Fin 3) ℤ := ![![1, 0, -2], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1]]
  exact
    ClosedPrimeTernarySubform.universal_of_matrix (.regular 22) T (by decide +kernel) hQ
      hc f hf

theorem candidate32ClosedSeedQuadTarget191_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hQ : ∀ x, 0 ≤ Q x) (hc : Checks Q critical)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate32FullUpgradeQuadTarget 191).toQuadraticForm') :
    Universal Q :=
  by
  let T : Matrix (Fin 4) (Fin 3) ℤ := ![![1, 0, 0], ![0, -1, -2], ![0, 0, 0], ![0, 0, -1]]
  exact
    ClosedPrimeTernarySubform.universal_of_matrix (.regular 22) T (by decide +kernel) hQ
      hc f hf

end Freely290
