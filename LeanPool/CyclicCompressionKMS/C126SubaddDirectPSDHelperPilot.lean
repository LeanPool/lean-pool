/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126QuantumEntropyConcavityDraft

/-! Positive semidefiniteness for the product-cell construction. -/

@[expose] public section

noncomputable section
namespace C126QuantumEntropy.SubadditivityDirectDiagonalPilot
open Matrix C126TypedCyclicDraft
open scoped BigOperators Kronecker ComplexOrder MatrixOrder ComplexConjugate
attribute [local instance] Classical.propDecidable
variable {A B : Type} [Fintype A] [Fintype B]

/-- Avoid spectral expansion: a conjugated PSD matrix is PSD, so each
complex diagonal is nonnegative and has nonnegative real part. -/
lemma direct_product_diagonal_nonneg
    (X : Matrix (A × B) (A × B) ℂ) (hX : X.PosSemidef)
    (U : Matrix.unitaryGroup A ℂ) (V : Matrix.unitaryGroup B ℂ)
    (a : A) (b : B) :
    0 ≤ (Unitary.conjStarAlgAut ℂ (Matrix (A × B) (A × B) ℂ)
      (star (productUnitary U V)) X (a,b) (a,b)).re := by
  have hpsd :
      (((productUnitary U V : Matrix (A × B) (A × B) ℂ)ᴴ * X) *
        (productUnitary U V : Matrix (A × B) (A × B) ℂ)).PosSemidef :=
    hX.conjTranspose_mul_mul_same (productUnitary U V : Matrix (A × B) (A × B) ℂ)
  have hdiag :
      0 ≤ (((productUnitary U V : Matrix (A × B) (A × B) ℂ)ᴴ * X) *
        (productUnitary U V : Matrix (A × B) (A × B) ℂ)) (a,b) (a,b) :=
    hpsd.diag_nonneg
  have hre := (Complex.nonneg_iff.mp hdiag).1
  simpa only [Unitary.conjStarAlgAut_star_apply,
    Unitary.coe_star, Matrix.star_eq_conjTranspose] using hre

/-- The old productBasis name is needed only to apply existing marginal
identities. This one-scalar equality should be proved once by rfl. -/
def productBasis (X : Matrix (A × B) (A × B) ℂ)
    (U : Matrix.unitaryGroup A ℂ) (V : Matrix.unitaryGroup B ℂ) :
    Matrix (A × B) (A × B) ℂ :=
  Unitary.conjStarAlgAut ℂ (Matrix (A × B) (A × B) ℂ)
    (star (productUnitary U V)) X

lemma direct_cell_eq_productBasis
    (X : Matrix (A × B) (A × B) ℂ)
    (U : Matrix.unitaryGroup A ℂ) (V : Matrix.unitaryGroup B ℂ)
    (a : A) (b : B) :
    (Unitary.conjStarAlgAut ℂ (Matrix (A × B) (A × B) ℂ)
      (star (productUnitary U V)) X (a,b) (a,b)).re =
      (productBasis X U V (a,b) (a,b)).re := by
  rfl

end C126QuantumEntropy.SubadditivityDirectDiagonalPilot
