/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149NoisyProfileIndexTransport
public import LeanPool.C149.C003B.FiniteSpectralCoupling

/-! Actual equal-weight direct sums of faithful physical pairs.  These
identities concern the literal CFC Umegaki divergence, helper marginal and
measure-prepare channel, rather than rank-count or scalar objective data. -/

@[expose] public section


noncomputable section
open Matrix Filter
open scoped MatrixOrder ComplexOrder Topology

namespace C149.RepeatedDirectSum
open C003B.QuantumEntropy C003B.PositiveTrace C003B.SpectralBlockTrace
open C003B.TracialBinaryCQ C003B.SupportedRegularization
open C149.DRE44.PhysicalProfileSupremum C149.DRE44.NoisyProfileIndexTransport
open C149.DRE41.NoisyOutputOrder
open C149.PhysicalHS

variable {I H m : Type*} [Fintype I] [DecidableEq I]
  [Fintype H] [DecidableEq H] [Fintype m] [DecidableEq m]

theorem quantumRelEntropy_blockDiagonal (A B : I → Matrix m m ℂ)
    (hA : ∀ i, (A i).IsHermitian) (hB : ∀ i, (B i).IsHermitian) :
    quantumRelEntropy (Matrix.blockDiagonal A) (Matrix.blockDiagonal B) =
      ∑ i, quantumRelEntropy (A i) (B i) := by
  unfold quantumRelEntropy matrixLog
  rw [cfc_blockDiagonal Real.log A hA, cfc_blockDiagonal Real.log B hB]
  rw [← Matrix.blockDiagonal_sub, ← Matrix.blockDiagonal_mul]
  simp only [rTr, Matrix.trace_blockDiagonal, Complex.re_sum, Pi.sub_apply]

/-- Form the block-diagonal matrix scaled by the reciprocal of the block count. -/
def averageMatrix (A : I → Matrix m m ℂ) : Matrix (m × I) (m × I) ℂ :=
  (Fintype.card I : ℝ)⁻¹ • Matrix.blockDiagonal A

omit [Fintype m] [DecidableEq m] in
theorem averageMatrix_posDef [Finite m] [Nonempty I] (A : I → Matrix m m ℂ)
    (hA : ∀ i, (A i).PosDef) : (averageMatrix A).PosDef :=
  posDef_real_smul (blockDiagonal_posDef A hA) _ normalization_pos

theorem quantumRelEntropy_averageMatrix [Nonempty I] (A B : I → Matrix m m ℂ)
    (hA : ∀ i, (A i).PosDef) (hB : ∀ i, (B i).PosDef) :
    quantumRelEntropy (averageMatrix A) (averageMatrix B) =
      (Fintype.card I : ℝ)⁻¹ * ∑ i, quantumRelEntropy (A i) (B i) := by
  rw [averageMatrix, averageMatrix, quantumRelEntropy_real_smul
    (blockDiagonal_posDef A hA) (blockDiagonal_posDef B hB) _ normalization_pos,
    quantumRelEntropy_blockDiagonal A B (fun i => (hA i).isHermitian)
      (fun i => (hB i).isHermitian)]

omit [Fintype m] [DecidableEq m] in
theorem averageMatrix_posSemidef [Finite m] (A : I → Matrix m m ℂ)
    (hA : ∀ i, (A i).PosSemidef) : (averageMatrix A).PosSemidef := by
  classical
  let _ : Fintype m := Fintype.ofFinite m
  have hd : (Matrix.blockDiagonal A).PosSemidef := by
    rw [blockDiagonal_spectral A (fun i => (hA i).isHermitian)]
    exact spectralState_posSemidef _ _ (fun x => (hA x.2).eigenvalues_nonneg x.1)
  exact hd.smul (by positivity)

/-- Reassociate the indices so the two-valued physical label is the outer product factor. -/
def inputEquiv : ((Fin 2 × H) × I) ≃ Fin 2 × (H × I) :=
  Equiv.prodAssoc (Fin 2) H I

/-- The physical input's label stays outside the helper direct sum. -/
def inputSum (A : I → Matrix (Fin 2 × H) (Fin 2 × H) ℂ) :
    Matrix (Fin 2 × (H × I)) (Fin 2 × (H × I)) ℂ :=
  Matrix.reindex inputEquiv inputEquiv (averageMatrix A)

omit [Fintype H] [DecidableEq H] in
theorem inputSum_posDef [Finite H] [Nonempty I]
    (A : I → Matrix (Fin 2 × H) (Fin 2 × H) ℂ)
    (hA : ∀ i, (A i).PosDef) : (inputSum A).PosDef :=
  (averageMatrix_posDef A hA).submatrix inputEquiv.symm.injective

omit [Fintype H] [DecidableEq H] in
theorem inputSum_posSemidef [Finite H]
    (A : I → Matrix (Fin 2 × H) (Fin 2 × H) ℂ)
    (hA : ∀ i, (A i).PosSemidef) : (inputSum A).PosSemidef :=
  (averageMatrix_posSemidef A hA).submatrix inputEquiv.symm

omit [Fintype H] [DecidableEq H] in
theorem helperMarginal_inputSum
    (A : I → Matrix (Fin 2 × H) (Fin 2 × H) ℂ) :
    helperMarginal (inputSum A) = averageMatrix (fun i => helperMarginal (A i)) := by
  ext ⟨a,i⟩ ⟨b,j⟩
  by_cases hij : i=j
  · subst j
    simp [helperMarginal, inputSum, inputEquiv, averageMatrix,
      Matrix.reindex_apply, Matrix.blockDiagonal_apply]
  · simp [helperMarginal, inputSum, inputEquiv, averageMatrix,
      Matrix.reindex_apply, Matrix.blockDiagonal_apply, hij]

theorem quantumRelEntropy_inputSum [Nonempty I]
    (A B : I → Matrix (Fin 2 × H) (Fin 2 × H) ℂ)
    (hA : ∀ i, (A i).PosDef) (hB : ∀ i, (B i).PosDef) :
    quantumRelEntropy (inputSum A) (inputSum B) =
      (Fintype.card I : ℝ)⁻¹ * ∑ i, quantumRelEntropy (A i) (B i) := by
  rw [inputSum, inputSum, C149.FiniteIndexTransport.quantumRelEntropy_reindex
    inputEquiv (averageMatrix_posDef A hA).isHermitian
      (averageMatrix_posDef B hB).isHermitian,
    quantumRelEntropy_averageMatrix A B hA hB]

/-- Take normalized direct sums of the comparison and reference matrices, keeping the physical
label as the outer index. -/
def pairSum (P : I → PSDPair H) :
    PSDPair (H × I) where
  comparison := inputSum (fun i => (P i).comparison)
  reference := inputSum (fun i => (P i).reference)
  comparison_psd := inputSum_posSemidef _ (fun i => (P i).comparison_psd)
  reference_psd := inputSum_posSemidef _ (fun i => (P i).reference_psd)

/-- Explicit output-coordinate regrouping: output label and block number are
regrouped together. The channel preparations are unchanged in every block. -/
def outputEquiv : ((H ⊕ H) × I) ≃ ((H × I) ⊕ (H × I)) where
  toFun | (.inl a,i) => .inl (a,i) | (.inr a,i) => .inr (a,i)
  invFun | .inl (a,i) => (.inl a,i) | .inr (a,i) => (.inr a,i)
  left_inv := by rintro ⟨a,i⟩; cases a <;> rfl
  right_inv := by intro a; cases a <;> rfl

omit [Fintype H] [DecidableEq H] in
theorem preparedOutput_inputSum
    (sigma0 sigma1 : Matrix (Fin 2) (Fin 2) ℂ)
    (A : I → Matrix (Fin 2 × H) (Fin 2 × H) ℂ) :
    preparedOutput sigma0 sigma1
      (physicalLabelBlock (inputSum A) 0) (physicalLabelBlock (inputSum A) 1) =
    Matrix.reindex outputEquiv outputEquiv
      (averageMatrix (fun i => preparedOutput sigma0 sigma1
        (physicalLabelBlock (A i) 0) (physicalLabelBlock (A i) 1))) := by
  ext a b
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      by_cases hij : a.2=b.2 <;>
        simp [preparedOutput, lift, coordinate, physicalLabelBlock,
          inputSum, inputEquiv, outputEquiv, averageMatrix,
          Matrix.reindex_apply, Matrix.blockDiagonal_apply, Matrix.kroneckerMap_apply,
          hij, smul_add]; ring
    | inr b =>
      by_cases hij : a.2=b.2 <;>
        simp [preparedOutput, lift, coordinate, physicalLabelBlock,
          inputSum, inputEquiv, outputEquiv, averageMatrix,
          Matrix.reindex_apply, Matrix.blockDiagonal_apply, Matrix.kroneckerMap_apply,
          hij, smul_add]; ring
  | inr a =>
    cases b with
    | inl b =>
      by_cases hij : a.2=b.2 <;>
        simp [preparedOutput, lift, coordinate, physicalLabelBlock,
          inputSum, inputEquiv, outputEquiv, averageMatrix,
          Matrix.reindex_apply, Matrix.blockDiagonal_apply, Matrix.kroneckerMap_apply,
          hij, smul_add]; ring
    | inr b =>
      by_cases hij : a.2=b.2 <;>
        simp [preparedOutput, lift, coordinate, physicalLabelBlock,
          inputSum, inputEquiv, outputEquiv, averageMatrix,
          Matrix.reindex_apply, Matrix.blockDiagonal_apply, Matrix.kroneckerMap_apply,
          hij, smul_add]; ring

theorem noisyOutputValue_pairSum [Nonempty I]
    (sigma0 sigma1 : Matrix (Fin 2) (Fin 2) ℂ)
    (P : I → PSDPair H)
    (hCO : ∀ i, (preparedOutput sigma0 sigma1
      (physicalLabelBlock (P i).comparison 0)
      (physicalLabelBlock (P i).comparison 1)).PosDef)
    (hRO : ∀ i, (preparedOutput sigma0 sigma1
      (physicalLabelBlock (P i).reference 0)
      (physicalLabelBlock (P i).reference 1)).PosDef) :
    noisyOutputValue sigma0 sigma1 (pairSum P) =
      (Fintype.card I : ℝ)⁻¹ * ∑ i, noisyOutputValue sigma0 sigma1 (P i) := by
  unfold noisyOutputValue
  change quantumRelEntropy
    (preparedOutput sigma0 sigma1 (physicalLabelBlock (inputSum _) 0)
      (physicalLabelBlock (inputSum _) 1))
    (preparedOutput sigma0 sigma1 (physicalLabelBlock (inputSum _) 0)
      (physicalLabelBlock (inputSum _) 1)) = _
  rw [preparedOutput_inputSum, preparedOutput_inputSum,
    C149.FiniteIndexTransport.quantumRelEntropy_reindex outputEquiv
      (averageMatrix_posDef _ hCO).isHermitian (averageMatrix_posDef _ hRO).isHermitian,
    quantumRelEntropy_averageMatrix _ _ hCO hRO]

end C149.RepeatedDirectSum
