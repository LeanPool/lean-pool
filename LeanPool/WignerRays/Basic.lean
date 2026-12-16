/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/

/- Modified by Lean Pool contributors for integration and the pinned toolchain. -/

module

public import LeanPool.WignerRays.PhaseRigidity

/-!
# Wigner's theorem and its uniqueness corollaries

The challenge pair states the existence formulations `wigner` and `wigner_unitaryGroup`.
The project also exports `wigner_unique`, `wigner_unique_antiunitary`,
`wigner_unitaryGroup_unique`, and `wigner_unitaryGroup_unique_antiunitary`. These four
corollaries of Tau Ceti's scalar-action criterion identify same-kind lifts up to phase.
The antiunitary formulations use the involution `conjProj` to reduce to the unitary case.
-/

@[expose] public section

open scoped LinearAlgebra.Projectivization

namespace Projectivization

variable {N : ℕ}

/-- **Wigner uniqueness, matrix form, antiunitary case.** Two unitary matrices that induce the
same antiunitary map on rays, `p ↦ U • conjProj p`, differ by a global phase. -/
theorem exists_unit_smul_of_smul_conjProj_eq (A B : Matrix.unitaryGroup (Fin N) ℂ)
    (h : ∀ p : ℙ ℂ (EuclideanSpace ℂ (Fin N)), A • conjProj p = B • conjProj p) :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      (A : Matrix (Fin N) (Fin N) ℂ) = c • (B : Matrix (Fin N) (Fin N) ℂ) :=
  exists_unit_smul_of_smul_eq_smul A B fun q => by
    simpa only [conjProj_conjProj] using h (conjProj q)

/-! ## Existence and uniqueness statements -/

/-- **Wigner's theorem.** Every transition-probability-preserving map on the rays of `ℂᴺ` is
induced by a unitary, `projMap e`, or by an antiunitary, `projMap e` after `conjProj`, where `e`
is a linear isometry equivalence. -/
theorem wigner {f : ℙ ℂ (EuclideanSpace ℂ (Fin N)) → ℙ ℂ (EuclideanSpace ℂ (Fin N))}
    (hf : TransProbPreserving f) :
    (∃ e : EuclideanSpace ℂ (Fin N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N), ∀ p, f p = projMap e p)
    ∨ (∃ e : EuclideanSpace ℂ (Fin N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N),
        ∀ p, f p = projMap e (conjProj p)) :=
  wigner_rigidity hf

/-- **Uniqueness up to a phase, unitary case.** Two linear isometry equivalences with the same
action on rays differ by a global phase. This holds on any complex inner product space. -/
theorem wigner_unique {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (e₁ e₂ : E ≃ₗᵢ[ℂ] E) (h : ∀ p : ℙ ℂ E, projMap e₁ p = projMap e₂ p) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ v : E, e₂ v = c • e₁ v :=
  exists_unit_smul_of_projMap_eq e₁ e₂ h

/-- **Uniqueness up to a phase, antiunitary case.** Two linear isometry equivalences that induce
the same antiunitary map on rays differ by a global phase. -/
theorem wigner_unique_antiunitary
    (e₁ e₂ : EuclideanSpace ℂ (Fin N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N))
    (h : ∀ p : ℙ ℂ (EuclideanSpace ℂ (Fin N)),
      projMap e₁ (conjProj p) = projMap e₂ (conjProj p)) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ v, e₂ v = c • e₁ v :=
  exists_unit_smul_of_projMap_conjProj_eq e₁ e₂ h

/-- **Wigner's theorem, matrix form.** Every transition-probability-preserving map on the rays of
`ℂᴺ` is `p ↦ U • p` or `p ↦ U • conjProj p` for a unitary matrix `U`. -/
theorem wigner_unitaryGroup
    {f : ℙ ℂ (EuclideanSpace ℂ (Fin N)) → ℙ ℂ (EuclideanSpace ℂ (Fin N))}
    (hf : TransProbPreserving f) :
    (∃ U : Matrix.unitaryGroup (Fin N) ℂ, ∀ p, f p = U • p)
    ∨ (∃ U : Matrix.unitaryGroup (Fin N) ℂ, ∀ p, f p = U • conjProj p) :=
  wigner_rigidity_unitaryGroup hf

/-- **Uniqueness up to a phase, matrix form, unitary case.** Two unitary matrices with the same
action on rays differ by a global phase. -/
theorem wigner_unitaryGroup_unique (A B : Matrix.unitaryGroup (Fin N) ℂ)
    (h : ∀ p : ℙ ℂ (EuclideanSpace ℂ (Fin N)), A • p = B • p) :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      (A : Matrix (Fin N) (Fin N) ℂ) = c • (B : Matrix (Fin N) (Fin N) ℂ) :=
  exists_unit_smul_of_smul_eq_smul A B h

/-- **Uniqueness up to a phase, matrix form, antiunitary case.** Two unitary matrices that induce
the same antiunitary map on rays, `p ↦ U • conjProj p`, differ by a global phase. -/
theorem wigner_unitaryGroup_unique_antiunitary (A B : Matrix.unitaryGroup (Fin N) ℂ)
    (h : ∀ p : ℙ ℂ (EuclideanSpace ℂ (Fin N)), A • conjProj p = B • conjProj p) :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      (A : Matrix (Fin N) (Fin N) ℂ) = c • (B : Matrix (Fin N) (Fin N) ℂ) :=
  exists_unit_smul_of_smul_conjProj_eq A B h

end Projectivization
