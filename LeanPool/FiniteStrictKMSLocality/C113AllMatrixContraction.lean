/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113SchattenDilation

/-! All-matrix Schatten-one contraction from actual two-block positivity,
then for every finite ancilla of the saved arbitrary finite GKSL exponential.
This is standard channel mathematics, with no novelty or diamond-norm claim. -/

@[expose] public section

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder BigOperators Matrix.Norms.L2Operator
namespace C113.SchattenOne
variable {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]

/-- Entrywise two-by-two block amplification of an actual linear map. -/
def blockLinearMap (T : Matrix n n ℂ →ₗ[ℂ] Matrix p p ℂ) :
    Matrix (n ⊕ n) (n ⊕ n) ℂ →ₗ[ℂ] Matrix (p ⊕ p) (p ⊕ p) ℂ where
  toFun Y := Matrix.fromBlocks (T Y.toBlocks₁₁) (T Y.toBlocks₁₂)
    (T Y.toBlocks₂₁) (T Y.toBlocks₂₂)
  map_add' Y Z := by
    have h11 : (Y + Z).toBlocks₁₁ = Y.toBlocks₁₁ + Z.toBlocks₁₁ := rfl
    have h12 : (Y + Z).toBlocks₁₂ = Y.toBlocks₁₂ + Z.toBlocks₁₂ := rfl
    have h21 : (Y + Z).toBlocks₂₁ = Y.toBlocks₂₁ + Z.toBlocks₂₁ := rfl
    have h22 : (Y + Z).toBlocks₂₂ = Y.toBlocks₂₂ + Z.toBlocks₂₂ := rfl
    simp only [h11, h12, h21, h22, map_add, Matrix.fromBlocks_add]
  map_smul' z Y := by
    have h11 : (z • Y).toBlocks₁₁ = z • Y.toBlocks₁₁ := rfl
    have h12 : (z • Y).toBlocks₁₂ = z • Y.toBlocks₁₂ := rfl
    have h21 : (z • Y).toBlocks₂₁ = z • Y.toBlocks₂₁ := rfl
    have h22 : (z • Y).toBlocks₂₂ = z • Y.toBlocks₂₂ := rfl
    simp only [h11, h12, h21, h22, map_smul, RingHom.id_apply, Matrix.fromBlocks_smul]

omit [DecidableEq n] in
lemma trace_eq_blocks (Y : Matrix (n ⊕ n) (n ⊕ n) ℂ) :
    Matrix.trace Y = Matrix.trace Y.toBlocks₁₁ + Matrix.trace Y.toBlocks₂₂ := by
  simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type, Matrix.toBlocks₁₁, Matrix.toBlocks₂₂]

omit [DecidableEq n] [DecidableEq p] in
lemma blockLinearMap_trace
    (T : Matrix n n ℂ →ₗ[ℂ] Matrix p p ℂ)
    (htrace : ∀ Y, Matrix.trace (T Y) = Matrix.trace Y)
    (Y : Matrix (n ⊕ n) (n ⊕ n) ℂ) :
    Matrix.trace (blockLinearMap T Y) = Matrix.trace Y := by
  rw [trace_eq_blocks, trace_eq_blocks Y]
  simp [blockLinearMap, htrace]

/-- Two-block positivity and trace preservation imply the actual trace-norm
contraction on all matrices. The dilation cost and preservation are proved. -/
theorem two_positive_trace_preserving_contraction
    (T : Matrix n n ℂ →ₗ[ℂ] Matrix p p ℂ)
    (hpos : ∀ {Y : Matrix (n ⊕ n) (n ⊕ n) ℂ},
      Y.PosSemidef → (blockLinearMap T Y).PosSemidef)
    (htrace : ∀ Y, Matrix.trace (T Y) = Matrix.trace Y)
    (X : Matrix n n ℂ) : norm (T X) ≤ norm X := by
  have hH := positive_preserves_hermitian (blockLinearMap T) hpos
    (dilation_isHermitian X)
  have hstar : T Xᴴ = (T X)ᴴ := by
    have he := congrArg Matrix.toBlocks₂₁ hH.eq
    simpa [blockLinearMap, dilation, Matrix.fromBlocks_conjTranspose] using he.symm
  have hmap : blockLinearMap T (dilation X) = dilation (T X) := by
    simp [blockLinearMap, dilation, hstar]
  have h := positive_trace_preserving_contraction (blockLinearMap T) hpos
    (blockLinearMap_trace T htrace) (dilation_isHermitian X)
  rw [hmap, norm_dilation, norm_dilation] at h
  linarith

omit [Fintype n] [DecidableEq n] in
/-- The blockwise amplification of an already amplified channel is exactly
its ordinary finite ancilla amplification after distributing the sum index. -/
lemma blockLinearMap_amplification_eq {m : Type*}
    (T : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    (Y : Matrix ((n × m) ⊕ (n × m)) ((n × m) ⊕ (n × m)) ℂ) :
    blockLinearMap (amplificationLinearMap T) Y =
      (matrixAmplification T
        (Y.submatrix (Equiv.prodSumDistrib n m m) (Equiv.prodSumDistrib n m m))).submatrix
        (Equiv.prodSumDistrib n m m).symm (Equiv.prodSumDistrib n m m).symm := by
  ext a b
  rcases a with a | a <;> rcases b with b | b <;> rfl

omit [DecidableEq n] in
/-- Positivity of the needed two-block amplification comes from the saved
actual GKSL complete-positivity theorem with the larger finite ancilla m⊕m. -/
theorem gksl_block_amplification_pos {k m : Type*}
    [Fintype k] [Finite m]
    {B : Matrix n n ℂ} (hB : B.IsHermitian) (L : k → Matrix n n ℂ)
    {t : ℝ} (ht : 0 ≤ t)
    {Y : Matrix ((n × m) ⊕ (n × m)) ((n × m) ⊕ (n × m)) ℂ}
    (hY : Y.PosSemidef) :
    (blockLinearMap (amplificationLinearMap (gkslChannel B L t).toLinearMap) Y).PosSemidef := by
  classical
  let : Fintype m := Fintype.ofFinite m
  rw [blockLinearMap_amplification_eq]
  exact (gksl_exponential_amplification_posSemidef hB L ht
    (hY.submatrix (Equiv.prodSumDistrib n m m))).submatrix
      (Equiv.prodSumDistrib n m m).symm

/-- Every finite ancilla of any finite GKSL CPTP exponential contracts the
genuine square-root Schatten-one quantity on arbitrary complex matrices.
No modular, stationarity, Hermitian-input or norm/dilation premise is needed. -/
theorem gksl_amplification_all_matrix_contraction {k m : Type*}
    [Fintype k] [Fintype m] [DecidableEq m]
    {B : Matrix n n ℂ} (hB : B.IsHermitian) (L : k → Matrix n n ℂ)
    {t : ℝ} (ht : 0 ≤ t) (X : Matrix (n × m) (n × m) ℂ) :
    norm (matrixAmplification (gkslChannel B L t) X) ≤ norm X := by
  cases isEmpty_or_nonempty n with
  | inl h =>
      have hTX : matrixAmplification (gkslChannel B L t) X = 0 := Subsingleton.elim _ _
      rw [hTX, norm_zero]
      exact norm_nonneg X
  | inr h =>
      exact two_positive_trace_preserving_contraction
        (amplificationLinearMap (gkslChannel B L t).toLinearMap)
        (fun {_} hY => gksl_block_amplification_pos hB L ht hY)
        (gksl_exponential_amplification_trace hB L t) X

/-- The unamplified all-matrix version, extracted from a one-dimensional
ancilla without assuming invariance of any trace norm under a reindexing. -/
theorem gksl_all_matrix_contraction {k : Type*} [Fintype k]
    {B : Matrix n n ℂ} (hB : B.IsHermitian) (L : k → Matrix n n ℂ)
    {t : ℝ} (ht : 0 ≤ t) (X : Matrix n n ℂ) :
    norm (gkslChannel B L t X) ≤ norm X := by
  cases isEmpty_or_nonempty n with
  | inl h =>
      have hTX : gkslChannel B L t X = 0 := Subsingleton.elim _ _
      rw [hTX, norm_zero]
      exact norm_nonneg X
  | inr h =>
    apply two_positive_trace_preserving_contraction (gkslChannel B L t).toLinearMap
      (htrace := gksl_exponential_trace_preserving hB L t)
    intro Y hY
    let e : n × (Unit ⊕ Unit) ≃ n ⊕ n :=
      (Equiv.prodSumDistrib n Unit Unit).trans
        (Equiv.sumCongr (Equiv.prodUnique n Unit) (Equiv.prodUnique n Unit))
    have hP := gksl_exponential_amplification_posSemidef hB L ht (hY.submatrix e)
    have hQ := hP.submatrix e.symm
    have he : (matrixAmplification (gkslChannel B L t) (Y.submatrix e e)).submatrix
        e.symm e.symm = blockLinearMap (gkslChannel B L t).toLinearMap Y := by
      ext a b
      rcases a with a | a <;> rcases b with b | b <;> rfl
    exact he ▸ hQ

end C113.SchattenOne
