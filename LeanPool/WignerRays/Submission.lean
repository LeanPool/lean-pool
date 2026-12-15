/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.WignerRays
meta import LeanPoolLinters.Challenge

/-! # Wigner's theorem for finite-dimensional complex rays -/

challenge_pair

open Projectivization
open scoped LinearAlgebra.Projectivization

public theorem problem_wigner :
    ∀ {N : ℕ} {f : ℙ ℂ (EuclideanSpace ℂ (Fin N)) → ℙ ℂ (EuclideanSpace ℂ (Fin N))},
      TransProbPreserving f →
      (∃ e : EuclideanSpace ℂ (Fin N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N),
        ∀ p, f p = projMap e p) ∨
      (∃ e : EuclideanSpace ℂ (Fin N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N),
        ∀ p, f p = projMap e (conjProj p)) :=
  Projectivization.wigner

public theorem problem_wigner_unique :
    ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
      (e₁ e₂ : E ≃ₗᵢ[ℂ] E), (∀ p : ℙ ℂ E, projMap e₁ p = projMap e₂ p) →
      ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ v : E, e₂ v = c • e₁ v :=
  Projectivization.wigner_unique

public theorem problem_wigner_unique_antiunitary :
    ∀ {N : ℕ} (e₁ e₂ : EuclideanSpace ℂ (Fin N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N)),
      (∀ p : ℙ ℂ (EuclideanSpace ℂ (Fin N)),
        projMap e₁ (conjProj p) = projMap e₂ (conjProj p)) →
      ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ v, e₂ v = c • e₁ v :=
  Projectivization.wigner_unique_antiunitary

public theorem problem_wigner_unitaryGroup :
    ∀ {N : ℕ} {f : ℙ ℂ (EuclideanSpace ℂ (Fin N)) → ℙ ℂ (EuclideanSpace ℂ (Fin N))},
      TransProbPreserving f →
      (∃ U : Matrix.unitaryGroup (Fin N) ℂ, ∀ p, f p = U • p) ∨
      (∃ U : Matrix.unitaryGroup (Fin N) ℂ, ∀ p, f p = U • conjProj p) :=
  Projectivization.wigner_unitaryGroup

public theorem problem_wigner_unitaryGroup_unique :
    ∀ {N : ℕ} (A B : Matrix.unitaryGroup (Fin N) ℂ),
      (∀ p : ℙ ℂ (EuclideanSpace ℂ (Fin N)), A • p = B • p) →
      ∃ c : ℂ, ‖c‖ = 1 ∧ (A : Matrix (Fin N) (Fin N) ℂ) = c • (B : Matrix (Fin N) (Fin N) ℂ) :=
  Projectivization.wigner_unitaryGroup_unique

public theorem problem_wigner_unitaryGroup_unique_antiunitary :
    ∀ {N : ℕ} (A B : Matrix.unitaryGroup (Fin N) ℂ),
      (∀ p : ℙ ℂ (EuclideanSpace ℂ (Fin N)), A • conjProj p = B • conjProj p) →
      ∃ c : ℂ, ‖c‖ = 1 ∧ (A : Matrix (Fin N) (Fin N) ℂ) = c • (B : Matrix (Fin N) (Fin N) ℂ) :=
  Projectivization.wigner_unitaryGroup_unique_antiunitary
