/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C003B.ArithmeticResolvent
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Pi

/-! Continuous spectral embeddings and logarithms on a fixed matrix slice. -/

@[expose] public section


noncomputable section
open scoped Matrix.Norms.L2Operator ComplexOrder
open Matrix Unitary
namespace C003B.LogSpectralSlice
open ArithmeticResolvent
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A concrete star algebra embedding of a real diagonal algebra into complex matrices. -/
def realDiagonalHom : (n → ℝ) →⋆ₐ[ℝ] Matrix n n ℂ where
  toFun := realDiagonal
  map_zero' := by ext i j; simp [realDiagonal]
  map_one' := by simp [realDiagonal]
  map_add' p q := by
    change diagonal _ = diagonal _ + diagonal _
    rw [diagonal_add]
    congr 1
    funext i
    exact Complex.ofReal_add _ _
  map_mul' p q := by
    change diagonal _ = diagonal _ * diagonal _
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    exact Complex.ofReal_mul _ _
  commutes' r := by
    simp [realDiagonal, Matrix.algebraMap_eq_diagonal, Pi.algebraMap_def]
  map_star' p := by
    simp [realDiagonal, star_eq_conjTranspose, diagonal_conjTranspose]

omit [Fintype n] in
lemma realDiagonal_isHermitian (p : n → ℝ) : (realDiagonal p).IsHermitian := by
  apply isHermitian_diagonal_of_self_adjoint
  ext i
  simp

lemma realDiagonal_spectrum_mem (p : n → ℝ) (i : n) :
    p i ∈ spectrum ℝ (realDiagonal p) := by
  apply spectrum.of_algebraMap_mem ℂ
  rw [realDiagonal, spectrum_diagonal]
  exact ⟨i, rfl⟩

/-- Small diagonal CFC realization, derived from the uniqueness of the installed
continuous functional calculus, rather than positing a desired entropy formula. -/
def diagonalCFCHom (p : n → ℝ) :
    C(spectrum ℝ (realDiagonal p), ℝ) →⋆ₐ[ℝ] Matrix n n ℂ where
  toFun f := realDiagonal fun i => f ⟨p i, realDiagonal_spectrum_mem p i⟩
  map_zero' := by
    change (diagonal fun _ : n => ((0 : ℝ) : ℂ)) = 0
    simp
  map_one' := by
    change (diagonal fun _ : n => ((1 : ℝ) : ℂ)) = 1
    simp
  map_add' f g := by
    change diagonal _ = diagonal _ + diagonal _
    rw [diagonal_add]
    congr 1
    funext i
    exact Complex.ofReal_add _ _
  map_mul' f g := by
    change diagonal _ = diagonal _ * diagonal _
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    exact Complex.ofReal_mul _ _
  commutes' r := by
    change (diagonal fun _ : n => (r : ℂ)) = algebraMap ℝ (Matrix n n ℂ) r
    simp [Matrix.algebraMap_eq_diagonal, Pi.algebraMap_def]
  map_star' f := by
    change diagonal _ = star (diagonal _)
    rw [star_eq_conjTranspose, diagonal_conjTranspose]
    congr 1
    funext i
    change ((star (f ⟨p i, realDiagonal_spectrum_mem p i⟩) : ℝ) : ℂ) =
      star ((f ⟨p i, realDiagonal_spectrum_mem p i⟩ : ℝ) : ℂ)
    simp

lemma diagonalCFCHom_continuous (p : n → ℝ) : Continuous (diagonalCFCHom p) := by
  have : FiniteDimensional ℝ C(spectrum ℝ (realDiagonal p), ℝ) :=
    FiniteDimensional.of_injective
      (FunLike.coeLinearMap ℝ C(spectrum ℝ (realDiagonal p), ℝ))
      DFunLike.coe_injective
  exact (diagonalCFCHom p).toLinearMap.continuous_of_finiteDimensional

lemma cfc_realDiagonal (f : ℝ → ℝ) (p : n → ℝ) :
    cfc f (realDiagonal p) = realDiagonal (f ∘ p) := by
  have hD := (realDiagonal_isHermitian p).isSelfAdjoint
  have hHom := cfcHom_eq_of_continuous_of_map_id hD (diagonalCFCHom p)
    (diagonalCFCHom_continuous p) (by rfl)
  rw [cfc_apply f (realDiagonal p) hD ((realDiagonal p).finite_real_spectrum.continuousOn f),
    hHom]
  rfl

lemma cfc_unitary_conjugate (f : ℝ → ℝ) (U : unitary (Matrix n n ℂ))
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    cfc f (conjStarAlgAut ℂ _ U A) = conjStarAlgAut ℂ _ U (cfc f A) := by
  let φ := conjStarAlgAut ℂ (Matrix n n ℂ) U
  have hc : Continuous φ := φ.toAlgEquiv.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
  have hs : IsSelfAdjoint (φ A) := by
    change star (φ A) = φ A
    rw [← map_star, hA.isSelfAdjoint.star_eq]
  exact (StarAlgHomClass.map_cfc φ f A (A.finite_real_spectrum.continuousOn f)
    hc hA.isSelfAdjoint hs).symm

/-- The actual CFC logarithm, definitionally the baseline QuantumEntropy.matrixLog. -/
def matrixLog (R : Matrix n n ℂ) : Matrix n n ℂ := cfc Real.log R

lemma matrixLog_spectralMatrix (U : unitary (Matrix n n ℂ)) (p : n → ℝ) :
    matrixLog (spectralMatrix U p) = spectralMatrix U (Real.log ∘ p) := by
  rw [matrixLog, spectralMatrix, cfc_unitary_conjugate Real.log U
    (realDiagonal_isHermitian p), cfc_realDiagonal]
  rfl

/-- The fixed-unitary real spectral embedding, as a genuine continuous linear map. -/
def spectralCLM (U : unitary (Matrix n n ℂ)) : (n → ℝ) →L[ℝ] Matrix n n ℂ :=
  (((conjStarAlgAut ℂ (Matrix n n ℂ) U).toAlgEquiv.toLinearMap.restrictScalars
      ℝ).toContinuousLinearMap).comp
    (realDiagonalHom (n := n)).toLinearMap.toContinuousLinearMap

lemma spectralCLM_apply (U : unitary (Matrix n n ℂ)) (p : n → ℝ) :
    spectralCLM U p = spectralMatrix U p := rfl

/-- The actual real Fréchet derivative on a fixed-unitary commuting slice.
This has spectrum coordinates as its domain; it is not a derivative statement
for all noncommuting Hermitian matrix perturbations. -/
theorem hasFDerivAt_matrixLog_spectralSlice (U : unitary (Matrix n n ℂ))
    (p : n → ℝ) (hp : ∀ i, 0 < p i) :
    HasFDerivAt (fun q : n → ℝ => matrixLog (spectralMatrix U q))
      ((spectralCLM U).comp (ContinuousLinearMap.pi fun i =>
        (p i)⁻¹ • (ContinuousLinearMap.proj i : (n → ℝ) →L[ℝ] ℝ))) p := by
  have hl : HasFDerivAt (fun q : n → ℝ => fun i => Real.log (q i))
      (ContinuousLinearMap.pi fun i =>
        (p i)⁻¹ • (ContinuousLinearMap.proj i : (n → ℝ) →L[ℝ] ℝ)) p := by
    apply hasFDerivAt_pi.2
    intro i
    exact (ContinuousLinearMap.proj i : (n → ℝ) →L[ℝ] ℝ).hasFDerivAt.log (hp i).ne'
  have hc := (spectralCLM U).hasFDerivAt.comp p hl
  simpa only [spectralCLM_apply, matrixLog_spectralMatrix, Function.comp_def] using hc

/-- The derivative on the commuting slice agrees with the actual inverse-arithmetic
integral, rather than receiving that agreement as an analytic premise. -/
theorem spectralSlice_derivative_eq_resolventIntegral (U : unitary (Matrix n n ℂ))
    (p : n → ℝ) (hp : ∀ i, 0 < p i) (h : n → ℝ) :
    ((spectralCLM U).comp (ContinuousLinearMap.pi fun i =>
      (p i)⁻¹ • (ContinuousLinearMap.proj i : (n → ℝ) →L[ℝ] ℝ))) h =
      ∫ t in (0:ℝ)..1, spectralResolvent U p t (spectralMatrix U h) := by
  rw [integral_spectralResolvent U p hp, spectralDividedLog_spectralMatrix]
  rfl

end C003B.LogSpectralSlice
