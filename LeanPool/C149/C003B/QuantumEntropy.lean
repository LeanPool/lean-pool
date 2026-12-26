/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C003B.PositiveTrace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Finite quantum entropy in the spectral representation. -/

@[expose] public section



noncomputable section
open scoped MatrixOrder ComplexOrder
open Matrix Unitary

namespace C003B.QuantumEntropy
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A real spectrum embedded in the actual complex matrix algebra. -/
def realDiagonal (p : n → ℝ) : Matrix n n ℂ := diagonal fun i => (p i : ℂ)

/-- Common-unitary spectral realization, with actual matrix multiplication. -/
def spectralState (U : unitary (Matrix n n ℂ)) (p : n → ℝ) : Matrix n n ℂ :=
  conjStarAlgAut ℂ _ U (realDiagonal p)

/-- The actual continuous-functional-calculus matrix logarithm. -/
def matrixLog (A : Matrix n n ℂ) : Matrix n n ℂ := cfc Real.log A

/-- Genuine trace definition of Umegaki relative entropy; physical use requires
positive definite, trace-one inputs. -/
def quantumRelEntropy (A B : Matrix n n ℂ) : ℝ :=
  PositiveTrace.rTr (A * (matrixLog A - matrixLog B))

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

lemma matrixLog_spectralState (U : unitary (Matrix n n ℂ)) (p : n → ℝ) :
    matrixLog (spectralState U p) = spectralState U (Real.log ∘ p) := by
  rw [matrixLog, spectralState, cfc_unitary_conjugate Real.log U (realDiagonal_isHermitian p),
    cfc_realDiagonal]
  rfl

lemma rTr_unitary_conjugate (U : unitary (Matrix n n ℂ)) (A : Matrix n n ℂ) :
    PositiveTrace.rTr (conjStarAlgAut ℂ _ U A) = PositiveTrace.rTr A := by
  simp only [PositiveTrace.rTr, conjStarAlgAut_apply, Matrix.trace_mul_cycle,
    coe_star_mul_self, one_mul]

lemma quantumRelEntropy_unitary_invariant (U : unitary (Matrix n n ℂ))
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    quantumRelEntropy (conjStarAlgAut ℂ _ U A) (conjStarAlgAut ℂ _ U B) =
      quantumRelEntropy A B := by
  unfold quantumRelEntropy matrixLog
  rw [cfc_unitary_conjugate Real.log U hA, cfc_unitary_conjugate Real.log U hB,
    ← map_sub, ← map_mul, rTr_unitary_conjugate]

lemma quantumRelEntropy_realDiagonal (p q : n → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) :
    quantumRelEntropy (realDiagonal p) (realDiagonal q) =
      ∑ i, p i * Real.log (p i / q i) := by
  unfold quantumRelEntropy matrixLog
  rw [cfc_realDiagonal, cfc_realDiagonal]
  simp only [realDiagonal, diagonal_sub, diagonal_mul_diagonal, PositiveTrace.rTr,
    Matrix.trace_diagonal, Complex.re_sum, Function.comp_apply,
    ← Complex.ofReal_sub, ← Complex.ofReal_mul, Complex.ofReal_re]
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.log_div (ne_of_gt (hp i)) (ne_of_gt (hq i))]

/-- For arbitrary finite strictly positive spectra in a common unitary basis,
the genuine CFC-log trace entropy is exactly the literal finite relative entropy. -/
theorem quantumRelEntropy_spectralState (U : unitary (Matrix n n ℂ))
    (p q : n → ℝ) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) :
    quantumRelEntropy (spectralState U p) (spectralState U q) =
      ∑ i, p i * Real.log (p i / q i) := by
  rw [spectralState, spectralState,
    quantumRelEntropy_unitary_invariant U (realDiagonal_isHermitian p)
      (realDiagonal_isHermitian q)]
  exact quantumRelEntropy_realDiagonal p q hp hq

lemma spectralState_posSemidef (U : unitary (Matrix n n ℂ))
    (p : n → ℝ) (hp : ∀ i, 0 ≤ p i) : (spectralState U p).PosSemidef := by
  have hD : (realDiagonal p).PosSemidef := by
    apply PosSemidef.diagonal
    intro i
    simpa using hp i
  simpa only [spectralState, conjStarAlgAut_apply, star_eq_conjTranspose] using
    hD.mul_mul_conjTranspose_same (U : Matrix n n ℂ)

lemma spectralState_posDef (U : unitary (Matrix n n ℂ))
    (p : n → ℝ) (hp : ∀ i, 0 < p i) : (spectralState U p).PosDef := by
  rw [spectralState, conjStarAlgAut_apply]
  apply isUnit_coe.posDef_star_right_conjugate_iff.mpr
  apply PosDef.diagonal
  intro i
  simpa using hp i

lemma rTr_spectralState (U : unitary (Matrix n n ℂ)) (p : n → ℝ) :
    PositiveTrace.rTr (spectralState U p) = ∑ i, p i := by
  rw [spectralState, rTr_unitary_conjugate]
  simp [PositiveTrace.rTr, realDiagonal, Matrix.trace_diagonal, Complex.re_sum]

lemma spectralState_trace_one (U : unitary (Matrix n n ℂ))
    (p : n → ℝ) (hp : ∑ i, p i = 1) :
    PositiveTrace.rTr (spectralState U p) = 1 := by
  rw [rTr_spectralState, hp]

/-- Simultaneously diagonalized physical matrices commute. -/
lemma spectralState_commute (U : unitary (Matrix n n ℂ)) (p q : n → ℝ) :
    Commute (spectralState U p) (spectralState U q) := by
  exact (Matrix.commute_diagonal (fun i => (p i : ℂ)) (fun i => (q i : ℂ))).map
    (conjStarAlgAut ℂ (Matrix n n ℂ) U)

lemma trace_unitary_conjugate (U : unitary (Matrix n n ℂ)) (A : Matrix n n ℂ) :
    Matrix.trace (conjStarAlgAut ℂ _ U A) = Matrix.trace A := by
  simp only [conjStarAlgAut_apply, Matrix.trace_mul_cycle, coe_star_mul_self, one_mul]

lemma trace_spectralState (U : unitary (Matrix n n ℂ)) (p : n → ℝ) :
    Matrix.trace (spectralState U p) = ((∑ i, p i : ℝ) : ℂ) := by
  rw [spectralState, trace_unitary_conjugate]
  simp [realDiagonal, Matrix.trace_diagonal]

/-- Faithfulness and normalization in the actual complex matrix algebra. -/
def IsFaithfulDensity (A : Matrix n n ℂ) : Prop := A.PosDef ∧ Matrix.trace A = 1

lemma spectralState_faithfulDensity (U : unitary (Matrix n n ℂ))
    (p : n → ℝ) (hp : ∀ i, 0 < p i) (hn : ∑ i, p i = 1) :
    IsFaithfulDensity (spectralState U p) := by
  refine ⟨spectralState_posDef U p hp, ?_⟩
  rw [trace_spectralState, hn, Complex.ofReal_one]

/-- Literal multiplication form of the finite positive commuting entropy join. -/
theorem quantumRelEntropy_unitary_diagonal (U : unitary (Matrix n n ℂ))
    (p q : n → ℝ) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) :
    quantumRelEntropy
      ((U : Matrix n n ℂ) * (diagonal fun i => (p i : ℂ)) * (U : Matrix n n ℂ)ᴴ)
      ((U : Matrix n n ℂ) * (diagonal fun i => (q i : ℂ)) * (U : Matrix n n ℂ)ᴴ) =
      ∑ i, p i * Real.log (p i / q i) := by
  simpa only [spectralState, realDiagonal, conjStarAlgAut_apply, star_eq_conjTranspose] using
    quantumRelEntropy_spectralState U p q hp hq

/-- Fully guarded physical commuting witness interface: arbitrary positive
normalized spectra give faithful states and the actual trace entropy formula. -/
theorem faithful_commuting_entropy_join (U : unitary (Matrix n n ℂ))
    (p q : n → ℝ) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hnp : ∑ i, p i = 1) (hnq : ∑ i, q i = 1) :
    IsFaithfulDensity (spectralState U p) ∧
    IsFaithfulDensity (spectralState U q) ∧
    Commute (spectralState U p) (spectralState U q) ∧
    quantumRelEntropy (spectralState U p) (spectralState U q) =
      ∑ i, p i * Real.log (p i / q i) := by
  exact ⟨spectralState_faithfulDensity U p hp hnp,
    spectralState_faithfulDensity U q hq hnq, spectralState_commute U p q,
    quantumRelEntropy_spectralState U p q hp hq⟩

end C003B.QuantumEntropy
