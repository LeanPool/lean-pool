/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate32FullUpgradeTargets
public import LeanPool.Freely290.ClosedPrimeTernarySubform

/-! # Candidate 32 direct seed inclusions 02

Finite checks and representation data for escalation candidate 32.
-/


@[expose] public section
namespace Freely290

theorem candidate32ClosedSeedQuadTarget059_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hQ : ∀ x, 0 ≤ Q x) (hc : Checks Q critical)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate32FullUpgradeQuadTarget 59).toQuadraticForm') :
    Universal Q :=
  by
  let T : Matrix (Fin 4) (Fin 3) ℤ :=
    ![![1, -2, -1], ![0, -1, -1], ![0, -1, 0], ![0, -1, 0]]
  exact
    ClosedPrimeTernarySubform.universal_of_matrix .ten T (by decide +kernel) hQ hc f hf

theorem candidate32ClosedSeedQuadTarget060_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hQ : ∀ x, 0 ≤ Q x) (hc : Checks Q critical)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate32FullUpgradeQuadTarget 60).toQuadraticForm') :
    Universal Q :=
  by
  let T : Matrix (Fin 4) (Fin 3) ℤ :=
    ![![1, 0, -2], ![0, -1, -2], ![0, 0, 0], ![0, 0, -1]]
  exact
    ClosedPrimeTernarySubform.universal_of_matrix .eighteen T (by decide +kernel) hQ hc f
      hf

theorem candidate32ClosedSeedQuadTarget062_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hQ : ∀ x, 0 ≤ Q x) (hc : Checks Q critical)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate32FullUpgradeQuadTarget 62).toQuadraticForm') :
    Universal Q :=
  by
  let T : Matrix (Fin 4) (Fin 3) ℤ := ![![1, 0, 2], ![0, -1, 2], ![0, 0, 1], ![0, 0, 1]]
  exact
    ClosedPrimeTernarySubform.universal_of_matrix (.regular 19) T (by decide +kernel) hQ
      hc f hf

theorem candidate32ClosedSeedQuadTarget063_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hQ : ∀ x, 0 ≤ Q x) (hc : Checks Q critical)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate32FullUpgradeQuadTarget 63).toQuadraticForm') :
    Universal Q :=
  by
  let T : Matrix (Fin 4) (Fin 3) ℤ :=
    ![![1, -2, -1], ![0, 0, -1], ![0, 1, 0], ![0, -1, 0]]
  exact
    ClosedPrimeTernarySubform.universal_of_matrix .ten T (by decide +kernel) hQ hc f hf

theorem candidate32ClosedSeedQuadTarget064_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hQ : ∀ x, 0 ≤ Q x) (hc : Checks Q critical)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate32FullUpgradeQuadTarget 64).toQuadraticForm') :
    Universal Q :=
  by
  let T : Matrix (Fin 4) (Fin 3) ℤ := ![![1, 0, -4], ![0, -1, 0], ![0, 0, 0], ![0, 0, -1]]
  exact
    ClosedPrimeTernarySubform.universal_of_matrix (.regular 17) T (by decide +kernel) hQ
      hc f hf

theorem candidate32ClosedSeedQuadTarget065_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hQ : ∀ x, 0 ≤ Q x) (hc : Checks Q critical)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate32FullUpgradeQuadTarget 65).toQuadraticForm') :
    Universal Q :=
  by
  let T : Matrix (Fin 4) (Fin 3) ℤ :=
    ![![1, 0, -1], ![0, -1, -1], ![0, 0, 0], ![0, 0, -1]]
  exact
    ClosedPrimeTernarySubform.universal_of_matrix (.regular 19) T (by decide +kernel) hQ
      hc f hf

theorem candidate32ClosedSeedQuadTarget066_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hQ : ∀ x, 0 ≤ Q x) (hc : Checks Q critical)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate32FullUpgradeQuadTarget 66).toQuadraticForm') :
    Universal Q :=
  by
  let T : Matrix (Fin 4) (Fin 3) ℤ :=
    ![![1, 0, -1], ![0, -1, -1], ![0, 0, 0], ![0, 0, -1]]
  exact
    ClosedPrimeTernarySubform.universal_of_matrix (.regular 19) T (by decide +kernel) hQ
      hc f hf

theorem candidate32ClosedSeedQuadTarget067_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hQ : ∀ x, 0 ≤ Q x) (hc : Checks Q critical)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate32FullUpgradeQuadTarget 67).toQuadraticForm') :
    Universal Q :=
  by
  let T : Matrix (Fin 4) (Fin 3) ℤ :=
    ![![1, 0, -2], ![0, -1, 0], ![0, 0, -1], ![0, 0, -1]]
  exact
    ClosedPrimeTernarySubform.universal_of_matrix (.regular 19) T (by decide +kernel) hQ
      hc f hf

theorem candidate32ClosedSeedQuadTarget069_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hQ : ∀ x, 0 ≤ Q x) (hc : Checks Q critical)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate32FullUpgradeQuadTarget 69).toQuadraticForm') :
    Universal Q :=
  by
  let T : Matrix (Fin 4) (Fin 3) ℤ :=
    ![![1, 0, -2], ![0, -1, -2], ![0, 0, 0], ![0, 0, -1]]
  exact
    ClosedPrimeTernarySubform.universal_of_matrix .eighteen T (by decide +kernel) hQ hc f
      hf

theorem candidate32ClosedSeedQuadTarget070_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hQ : ∀ x, 0 ≤ Q x) (hc : Checks Q critical)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate32FullUpgradeQuadTarget 70).toQuadraticForm') :
    Universal Q :=
  by
  let T : Matrix (Fin 4) (Fin 3) ℤ := ![![1, 0, 1], ![0, -1, 2], ![0, 0, 0], ![0, 0, 1]]
  exact
    ClosedPrimeTernarySubform.universal_of_matrix (.regular 15) T (by decide +kernel) hQ
      hc f hf

theorem candidate32ClosedSeedQuadTarget071_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hQ : ∀ x, 0 ≤ Q x) (hc : Checks Q critical)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate32FullUpgradeQuadTarget 71).toQuadraticForm') :
    Universal Q :=
  by
  let T : Matrix (Fin 4) (Fin 3) ℤ := ![![1, 0, 1], ![0, -1, 1], ![0, 0, -1], ![0, 0, 1]]
  exact
    ClosedPrimeTernarySubform.universal_of_matrix (.regular 16) T (by decide +kernel) hQ
      hc f hf

theorem candidate32ClosedSeedQuadTarget072_universal_of_comp {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (hQ : ∀ x, 0 ≤ Q x) (hc : Checks Q critical)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf : Q.comp f = (candidate32FullUpgradeQuadTarget 72).toQuadraticForm') :
    Universal Q :=
  by
  let T : Matrix (Fin 4) (Fin 3) ℤ := ![![1, 0, -4], ![0, -1, 0], ![0, 0, 0], ![0, 0, -1]]
  exact
    ClosedPrimeTernarySubform.universal_of_matrix (.regular 17) T (by decide +kernel) hQ
      hc f hf

end Freely290
