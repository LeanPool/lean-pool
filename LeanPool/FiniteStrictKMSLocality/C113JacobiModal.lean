/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Modes of the thermal Jacobi matrix and its parity symmetry. -/

@[expose] public section

open Matrix NormedSpace
open scoped Matrix Matrix.Norms.Operator

namespace C113

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Extend the coefficients of the real Jacobi matrix to the physical complex space. -/
def complexifyMatrix (A : Matrix ι ι ℝ) : Matrix ι ι ℂ :=
  Complex.ofRealHom.mapMatrix A

theorem complexifyMatrix_exp (A : Matrix ι ι ℝ) :
    complexifyMatrix (exp A) = exp (complexifyMatrix A) := by
  exact NormedSpace.map_exp (Complex.ofRealHom.mapMatrix)
    (continuous_matrix fun i j => Complex.continuous_ofReal.comp
      ((continuous_apply j).comp (continuous_apply i))) A

private theorem complexify_diagonal (v : ι → ℝ) :
    complexifyMatrix (Matrix.diagonal v) = Matrix.diagonal (fun i => (v i : ℂ)) := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [complexifyMatrix]
  · simp [complexifyMatrix, h]

/-- The complex extension of the real orthogonal eigenvector matrix. -/
def eigenvectorMatrix {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    Matrix ι ι ℂ :=
  complexifyMatrix (hA.eigenvectorUnitary : Matrix ι ι ℝ)

/-- The inverse of the complexified orthogonal eigenvector matrix. -/
def inverseEigenvectorMatrix {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    Matrix ι ι ℂ :=
  complexifyMatrix (star (hA.eigenvectorUnitary : Matrix ι ι ℝ))

private theorem inverseEigenvectorMatrix_mul {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    inverseEigenvectorMatrix hA * eigenvectorMatrix hA = 1 :=
  (map_mul Complex.ofRealHom.mapMatrix _ _).symm.trans
    ((congrArg complexifyMatrix (Unitary.coe_star_mul_self hA.eigenvectorUnitary)).trans
      (map_one Complex.ofRealHom.mapMatrix))

private theorem eigenvectorMatrix_mul {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    eigenvectorMatrix hA * inverseEigenvectorMatrix hA = 1 :=
  (map_mul Complex.ofRealHom.mapMatrix _ _).symm.trans
    ((congrArg complexifyMatrix (Unitary.coe_mul_star_self hA.eigenvectorUnitary)).trans
      (map_one Complex.ofRealHom.mapMatrix))

/-- Coordinates in the real orthonormal Jacobi eigenbasis, extended complex-linearly. -/
def jacobiModes {A : Matrix ι ι ℝ} (hA : A.IsHermitian) : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ) :=
  { (inverseEigenvectorMatrix hA).mulVecLin with
    invFun := (eigenvectorMatrix hA).mulVecLin
    left_inv := fun v => by
      change eigenvectorMatrix hA *ᵥ (inverseEigenvectorMatrix hA *ᵥ v) = v
      rw [Matrix.mulVec_mulVec, eigenvectorMatrix_mul, Matrix.one_mulVec]
    right_inv := fun v => by
      change inverseEigenvectorMatrix hA *ᵥ (eigenvectorMatrix hA *ᵥ v) = v
      rw [Matrix.mulVec_mulVec, inverseEigenvectorMatrix_mul, Matrix.one_mulVec] }

theorem jacobiModes_single {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (i j : ι) :
    jacobiModes hA (Pi.single i 1) j = ((hA.eigenvectorBasis j) i : ℂ) := by
  change (inverseEigenvectorMatrix hA *ᵥ Pi.single i 1) j = _
  rw [Matrix.mulVec_single_one, Matrix.col_apply]
  change (((star (hA.eigenvectorUnitary : Matrix ι ι ℝ)) j i : ℝ) : ℂ) = _
  simp [Matrix.star_apply]

private theorem orthogonal_diagonalization {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    star (hA.eigenvectorUnitary : Matrix ι ι ℝ) * A * hA.eigenvectorUnitary =
      Matrix.diagonal hA.eigenvalues := by
  simpa only [Unitary.conjStarAlgAut_star_apply, RCLike.ofReal_real_eq_id,
    Function.id_comp] using hA.conjStarAlgAut_star_eigenvectorUnitary

private theorem orthogonal_diagonalization_exp {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (t : ℝ) :
    star (hA.eigenvectorUnitary : Matrix ι ι ℝ) * exp (t • A) * hA.eigenvectorUnitary =
      Matrix.diagonal (fun i => Real.exp (t * hA.eigenvalues i)) := by
  let Q := Unitary.toUnits hA.eigenvectorUnitary
  have hdiag : (↑Q⁻¹ : Matrix ι ι ℝ) * (t • A) * (Q : Matrix ι ι ℝ) =
      Matrix.diagonal (fun i => t * hA.eigenvalues i) := by
    change star (hA.eigenvectorUnitary : Matrix ι ι ℝ) * (t • A) * hA.eigenvectorUnitary = _
    rw [Matrix.mul_smul, Matrix.smul_mul, orthogonal_diagonalization hA, ← Matrix.diagonal_smul]
    rfl
  change (↑Q⁻¹ : Matrix ι ι ℝ) * exp (t • A) * (Q : Matrix ι ι ℝ) = _
  rw [← Matrix.exp_units_conj' Q, hdiag, Matrix.exp_diagonal]
  simp only [Pi.exp_def, Real.exp_eq_exp_ℝ]

private theorem mulVec_of_diagonalization {A B : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (d : ι → ℝ)
    (h : star (hA.eigenvectorUnitary : Matrix ι ι ℝ) * B * hA.eigenvectorUnitary =
      Matrix.diagonal d) (v : ι → ℂ) (i : ι) :
    jacobiModes hA (complexifyMatrix B *ᵥ v) i = (d i : ℂ) * jacobiModes hA v i := by
  have hd : inverseEigenvectorMatrix hA * complexifyMatrix B * eigenvectorMatrix hA =
      Matrix.diagonal (fun j => (d j : ℂ)) := by
    change Complex.ofRealHom.mapMatrix _ * Complex.ofRealHom.mapMatrix B *
      Complex.ofRealHom.mapMatrix _ = _
    rw [← map_mul, ← map_mul, h]
    exact complexify_diagonal d
  have hc : inverseEigenvectorMatrix hA * complexifyMatrix B =
      Matrix.diagonal (fun j => (d j : ℂ)) * inverseEigenvectorMatrix hA := by
    rw [← hd, mul_assoc (inverseEigenvectorMatrix hA * complexifyMatrix B),
      eigenvectorMatrix_mul, mul_one]
  change (inverseEigenvectorMatrix hA *ᵥ (complexifyMatrix B *ᵥ v)) i =
    (d i : ℂ) * (inverseEigenvectorMatrix hA *ᵥ v) i
  rw [Matrix.mulVec_mulVec, hc, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]

/-- The raw Jacobi matrix acts at each complex modal coordinate by its real eigenvalue. -/
theorem jacobiModes_mulVec {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (v : ι → ℂ) (i : ι) :
    jacobiModes hA (complexifyMatrix A *ᵥ v) i =
      (hA.eigenvalues i : ℂ) * jacobiModes hA v i :=
  mulVec_of_diagonalization hA _ (orthogonal_diagonalization hA) v i

/-- The exact real Jacobi exponential acts at each complex modal coordinate by the
exponential of the corresponding eigenvalue. -/
theorem jacobiModes_exp_mulVec {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (t : ℝ)
    (v : ι → ℂ) (i : ι) :
    jacobiModes hA (complexifyMatrix (exp (t • A)) *ᵥ v) i =
      (Real.exp (t * hA.eigenvalues i) : ℂ) * jacobiModes hA v i :=
  mulVec_of_diagonalization hA _ (orthogonal_diagonalization_exp hA t) v i

end

end C113
