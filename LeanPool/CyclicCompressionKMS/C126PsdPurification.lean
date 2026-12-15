/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.Matrix.Order

/-!
# C126: arbitrary finite PSD source purification

Arbitrary finite PSD purification using the positive square root.
The complete owned theorem list is audited below during guarded compilation.

The reference index is the source index itself. The positive square root
discharges eta = p p†, including singular eta, without enumerating dimensions,
requesting an invariant purification, or adding a sector-separation premise.
The faithful corollary is only a positive-definite square-factor result.
-/

@[expose] public section

open scoped BigOperators ComplexOrder MatrixOrder
open Matrix

namespace C126PsdPurification

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- The chosen reference is R=A, with coefficient p(a,r)=(sqrt eta)(a,r). -/
noncomputable def purificationFactor (η : Matrix A A ℂ) : Matrix A A ℂ :=
  CFC.sqrt η

/-- The generic square-root API supplies a PSD, hence Hermitian, factor. -/
theorem purificationFactor_posSemidef (η : Matrix A A ℂ) :
    (purificationFactor η).PosSemidef :=
  (CFC.sqrt_nonneg η).posSemidef

theorem purificationFactor_conjTranspose (η : Matrix A A ℂ) :
    (purificationFactor η)ᴴ = purificationFactor η :=
  (purificationFactor_posSemidef η).isHermitian.eq

/-- Actual arbitrary PSD factorization, with no invertibility premise. -/
theorem purificationFactor_factorization (η : Matrix A A ℂ)
    (hη : η.PosSemidef) :
    purificationFactor η * (purificationFactor η)ᴴ = η := by
  rw [purificationFactor_conjTranspose]
  exact CFC.sqrt_mul_sqrt_self η hη.nonneg

/-- Trace-one normalization transfers to the actual chosen purification. -/
theorem purificationFactor_trace_one (η : Matrix A A ℂ)
    (hη : η.PosSemidef) (htrace : Matrix.trace η = 1) :
    Matrix.trace (purificationFactor η * (purificationFactor η)ᴴ) = 1 := by
  rw [purificationFactor_factorization η hη]
  exact htrace

/-- Expanded coefficient norm equals the source trace, with complex equality.
This is the squared norm of the vector sum_(a,r) p(a,r)|a,r>. -/
theorem purificationFactor_coefficient_norm (η : Matrix A A ℂ)
    (hη : η.PosSemidef) :
    (∑ a, ∑ r, star (purificationFactor η a r) * purificationFactor η a r) =
      Matrix.trace η := by
  calc
    _ = Matrix.trace (purificationFactor η * (purificationFactor η)ᴴ) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply]
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro r hr
      exact mul_comm _ _
    _ = Matrix.trace η := by rw [purificationFactor_factorization η hη]

theorem purificationFactor_normalized_coefficients (η : Matrix A A ℂ)
    (hη : η.PosSemidef) (htrace : Matrix.trace η = 1) :
    (∑ a, ∑ r, star (purificationFactor η a r) * purificationFactor η a r) = 1 := by
  rw [purificationFactor_coefficient_norm η hη]
  exact htrace

omit [DecidableEq A] in
/-- Existential form of the exact interface used by the mixed-source module. -/
theorem exists_normalized_purification (η : Matrix A A ℂ)
    (hη : η.PosSemidef) (htrace : Matrix.trace η = 1) :
    ∃ p : Matrix A A ℂ,
      η = p * pᴴ ∧ Matrix.trace (p * pᴴ) = 1 ∧
      (∑ a, ∑ r, star (p a r) * p a r) = 1 := by
  classical
  exact ⟨purificationFactor η, (purificationFactor_factorization η hη).symm,
    purificationFactor_trace_one η hη htrace,
    purificationFactor_normalized_coefficients η hη htrace⟩

/-- Singular sources stay admitted: the factor is a unit iff eta is a unit.
The factorization theorem above never uses this result as an assumption. -/
theorem purificationFactor_isUnit_iff (η : Matrix A A ℂ)
    (hη : η.PosSemidef) :
    IsUnit (purificationFactor η) ↔ IsUnit η :=
  CFC.isUnit_sqrt_iff η hη.nonneg

/-- On a faithful density the very same square factor is invertible. -/
theorem faithfulFactor_isUnit (σ : Matrix A A ℂ) (hσ : σ.PosDef) :
    IsUnit (purificationFactor σ) :=
  (purificationFactor_isUnit_iff σ hσ.posSemidef).mpr hσ.isUnit

/-- The same generic square-root and matrix inverse APIs supply the exact
right inverse required by `C126FaithfulSector.weighted_square_zero`. -/
theorem faithfulFactor_right_inverse (σ : Matrix A A ℂ) (hσ : σ.PosDef) :
    purificationFactor σ * (purificationFactor σ)⁻¹ = 1 := by
  let : Invertible (purificationFactor σ) := (faithfulFactor_isUnit σ hσ).invertible
  exact Matrix.mul_inv_of_invertible (purificationFactor σ)

theorem faithfulFactor_left_inverse (σ : Matrix A A ℂ) (hσ : σ.PosDef) :
    (purificationFactor σ)⁻¹ * purificationFactor σ = 1 := by
  let : Invertible (purificationFactor σ) := (faithfulFactor_isUnit σ hσ).invertible
  exact Matrix.inv_mul_of_invertible (purificationFactor σ)

/-- One package for faithful density applications; existence of a faithful
stationary state on the recurrent support is a separate source dependency. -/
theorem exists_faithful_density_factor (σ : Matrix A A ℂ)
    (hσ : σ.PosDef) (htrace : Matrix.trace σ = 1) :
    ∃ R S : Matrix A A ℂ,
      σ = R * Rᴴ ∧ R * S = 1 ∧ S * R = 1 ∧ Matrix.trace (R * Rᴴ) = 1 := by
  exact ⟨purificationFactor σ, (purificationFactor σ)⁻¹,
    (purificationFactor_factorization σ hσ.posSemidef).symm,
    faithfulFactor_right_inverse σ hσ, faithfulFactor_left_inverse σ hσ,
    purificationFactor_trace_one σ hσ.posSemidef htrace⟩

end C126PsdPurification
