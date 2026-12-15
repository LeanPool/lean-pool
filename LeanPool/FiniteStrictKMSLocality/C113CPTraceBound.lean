/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113AllMatrixContraction
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! Actual CP trace-norm upper bound from its PSD effect, including all matrices
and every finite ancilla. Standard completely-positive map mathematics. -/

@[expose] public section

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder BigOperators Matrix.Norms.L2Operator
namespace C113.SchattenOne
variable {n p k : Type*} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]

lemma norm_of_posSemidef {X : Matrix n n ℂ} (hX : X.PosSemidef) :
    norm X = (Matrix.trace X).re := by
  rw [norm, CFC.abs_of_nonneg X hX.nonneg]

omit [DecidableEq n] in
lemma trace_mul_nonneg {A P : Matrix n n ℂ}
    (hA : A.PosSemidef) (hP : P.PosSemidef) :
    0 ≤ (Matrix.trace (A * P)).re := by
  classical
  let S := CFC.sqrt P
  have hS : S.IsHermitian := (CFC.sqrt_nonneg P).posSemidef.isHermitian
  have hSS : S * S = P := CFC.sqrt_mul_sqrt_self P hP.nonneg
  have hpos : (S * A * S).PosSemidef := by
    simpa only [hS.eq] using hA.conjTranspose_mul_mul_same S
  have he : Matrix.trace (S * A * S) = Matrix.trace (A * P) := by
    rw [Matrix.trace_mul_cycle, hSS, Matrix.trace_mul_comm]
  rw [← he]
  exact (RCLike.nonneg_iff.mp hpos.trace_nonneg).1

lemma trace_mul_le {Q P : Matrix n n ℂ} (hP : P.PosSemidef)
    {K : ℝ} (hQ : Q ≤ K • (1 : Matrix n n ℂ)) :
    (Matrix.trace (Q * P)).re ≤ K * (Matrix.trace P).re := by
  have h := trace_mul_nonneg (sub_nonneg.mpr hQ).posSemidef hP
  simpa only [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub,
    Matrix.trace_smul, Complex.sub_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, sub_nonneg] using h

omit [DecidableEq n] in
lemma jumpIntensity_posSemidef [Fintype k] (L : k → Matrix n n ℂ) :
    (jumpIntensity L).PosSemidef := by
  apply Matrix.posSemidef_sum
  intro a ha
  exact Matrix.posSemidef_conjTranspose_mul_self (L a)

omit [DecidableEq n] in
lemma noiseMap_trace [Fintype k] (L : k → Matrix n n ℂ) (X : Matrix n n ℂ) :
    Matrix.trace (noiseMap L X) = Matrix.trace (jumpIntensity L * X) := by
  simp only [noiseMap, jumpIntensity, Matrix.trace_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Matrix.trace_mul_cycle]

omit [DecidableEq n] in
lemma noiseMap_posSemidef [Fintype k] (L : k → Matrix n n ℂ)
    {X : Matrix n n ℂ} (hX : X.PosSemidef) : (noiseMap L X).PosSemidef := by
  apply Matrix.posSemidef_sum
  intro a ha
  exact hX.mul_mul_conjTranspose_same (L a)

lemma noiseMap_trace_le [Fintype k] (L : k → Matrix n n ℂ)
    {X : Matrix n n ℂ} (hX : X.PosSemidef) :
    (Matrix.trace (noiseMap L X)).re ≤ ‖jumpIntensity L‖ * (Matrix.trace X).re := by
  rw [noiseMap_trace]
  apply trace_mul_le hX
  simpa only [Algebra.algebraMap_eq_smul_one] using
    IsSelfAdjoint.le_algebraMap_norm_self (jumpIntensity L)
      (jumpIntensity_posSemidef L).isHermitian.isSelfAdjoint

/-- Positivity and an actual trace estimate on PSD matrices imply a Hermitian
trace-norm bound, through the genuine CFC Jordan decomposition. -/
theorem positive_trace_bounded_hermitian
    (T : Matrix n n ℂ →ₗ[ℂ] Matrix p p ℂ)
    (hpos : ∀ {Y : Matrix n n ℂ}, Y.PosSemidef → (T Y).PosSemidef)
    {K : ℝ} (htrace : ∀ {Y : Matrix n n ℂ}, Y.PosSemidef →
      (Matrix.trace (T Y)).re ≤ K * (Matrix.trace Y).re)
    {X : Matrix n n ℂ} (hX : X.IsHermitian) : norm (T X) ≤ K * norm X := by
  obtain ⟨hP, hQ, hPQ, hcost⟩ := jordan_trace hX
  have he : T X = T X⁺ - T X⁻ := by rw [← map_sub, hPQ]
  rw [he]
  calc
    norm (T X⁺ - T X⁻) ≤ (Matrix.trace (T X⁺)).re + (Matrix.trace (T X⁻)).re :=
      norm_sub_le_trace_add (hpos hP) (hpos hQ)
    _ ≤ K * (Matrix.trace X⁺).re + K * (Matrix.trace X⁻).re :=
      add_le_add (htrace hP) (htrace hQ)
    _ = K * norm X := by rw [← mul_add, hcost]

/-- The all-matrix version has no Hermitian-input or assumed-dilation premise. -/
theorem two_positive_trace_bounded
    (T : Matrix n n ℂ →ₗ[ℂ] Matrix p p ℂ)
    (hpos : ∀ {Y : Matrix (n ⊕ n) (n ⊕ n) ℂ},
      Y.PosSemidef → (blockLinearMap T Y).PosSemidef)
    {K : ℝ} (htrace : ∀ {Y : Matrix n n ℂ}, Y.PosSemidef →
      (Matrix.trace (T Y)).re ≤ K * (Matrix.trace Y).re)
    (X : Matrix n n ℂ) : norm (T X) ≤ K * norm X := by
  have hH := positive_preserves_hermitian (blockLinearMap T) hpos (dilation_isHermitian X)
  have hstar : T Xᴴ = (T X)ᴴ := by
    have he := congrArg Matrix.toBlocks₂₁ hH.eq
    simpa [blockLinearMap, dilation, Matrix.fromBlocks_conjTranspose] using he.symm
  have hmap : blockLinearMap T (dilation X) = dilation (T X) := by
    simp [blockLinearMap, dilation, hstar]
  have htr : ∀ {Y : Matrix (n ⊕ n) (n ⊕ n) ℂ}, Y.PosSemidef →
      (Matrix.trace (blockLinearMap T Y)).re ≤ K * (Matrix.trace Y).re := by
    intro Y hY
    have h11 : Y.toBlocks₁₁.PosSemidef := hY.submatrix Sum.inl
    have h22 : Y.toBlocks₂₂.PosSemidef := hY.submatrix Sum.inr
    rw [trace_eq_blocks, trace_eq_blocks Y]
    simp only [blockLinearMap, Complex.add_re, mul_add]
    exact add_le_add (htrace h11) (htrace h22)
  have h := positive_trace_bounded_hermitian (blockLinearMap T) hpos htr
    (dilation_isHermitian X)
  rw [hmap, norm_dilation, norm_dilation] at h
  linarith

lemma noiseMap_amplification_trace_le [Fintype k] {m : Type*}
    [Fintype m] (L : k → Matrix n n ℂ)
    {X : Matrix (n × m) (n × m) ℂ} (hX : X.PosSemidef) :
    (Matrix.trace (matrixAmplification (noiseMap L) X)).re ≤
      ‖jumpIntensity L‖ * (Matrix.trace X).re := by
  simp only [Matrix.trace, Matrix.diag, matrixAmplification, Fintype.sum_prod_type,
    Complex.re_sum]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i u => (X (i,u) (i,u)).re),
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro u hu
  have hs : X.submatrix (fun i => (i,u)) (fun i => (i,u)) =
      (fun i j => X (i,u) (j,u) : Matrix n n ℂ) := by ext i j; rfl
  have h := noiseMap_trace_le L (hX.submatrix (fun i => (i,u)))
  rw [hs] at h
  simpa only [Matrix.trace, Matrix.diag, Complex.re_sum] using h

/-- The genuine all-X, all-finite-ancilla upper estimate for a finite Kraus map. -/
theorem noiseMap_amplification_norm_le [Fintype k] {m : Type*}
    [Fintype m] [DecidableEq m] (L : k → Matrix n n ℂ)
    (X : Matrix (n × m) (n × m) ℂ) :
    norm (matrixAmplification (noiseMap L) X) ≤ ‖jumpIntensity L‖ * norm X := by
  apply two_positive_trace_bounded
    (amplificationLinearMap (noiseOperator L).toLinearMap)
    (htrace := fun {_} hY => noiseMap_amplification_trace_le L hY)
  intro Y hY
  rw [blockLinearMap_amplification_eq]
  exact (noiseMap_amplification_posSemidef L
    (hY.submatrix (Equiv.prodSumDistrib n m m))).submatrix
      (Equiv.prodSumDistrib n m m).symm

end C113.SchattenOne
