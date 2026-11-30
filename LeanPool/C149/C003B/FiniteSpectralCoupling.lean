/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C003B.SpectralBlockTrace

/-! Exact block trace and entropy formulas for two independent helper eigenbases. -/

@[expose] public section

noncomputable section
open scoped MatrixOrder ComplexOrder Kronecker
open Matrix Unitary

namespace C003B.SpectralBlockTrace
open QuantumEntropy PositiveTrace
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

lemma blockDiagonal_mul_helper (W : Matrix n n ℂ) (M : n → Matrix m m ℂ)
    (a b : m) (i j : n) :
    (Matrix.blockDiagonal M * ((1 : Matrix m m ℂ) ⊗ₖ W)) (a,i) (b,j) =
      M i a b * W i j := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.blockDiagonal_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply]

/-- The cross trace in two helper bases, before using unitary normalization. -/
lemma trace_block_cross (W : Matrix n n ℂ) (M N : n → Matrix m m ℂ) :
    Matrix.trace (Matrix.blockDiagonal M * ((1 : Matrix m m ℂ) ⊗ₖ W) *
      Matrix.blockDiagonal N * ((1 : Matrix m m ℂ) ⊗ₖ W)ᴴ) =
      ∑ i, ∑ j, (Complex.normSq (W i j) : ℂ) * Matrix.trace (M i * N j) := by
  rw [Matrix.mul_assoc (Matrix.blockDiagonal M * _), Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one]
  change (∑ x, ∑ y,
    (Matrix.blockDiagonal M * ((1 : Matrix m m ℂ) ⊗ₖ W)) x y *
      (Matrix.blockDiagonal N * ((1 : Matrix m m ℂ) ⊗ₖ Wᴴ)) y x) = _
  simp only [Fintype.sum_prod_type, blockDiagonal_mul_helper, Matrix.conjTranspose_apply]
  change (∑ a, ∑ i, ∑ b, ∑ j, (M i a b * W i j) * (N j b a * star (W i j))) =
    ∑ i, ∑ j, (Complex.normSq (W i j) : ℂ) * (∑ a, ∑ b, M i a b * N j b a)
  simp_rw [Complex.normSq_eq_conj_mul_self, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have hc : (∑ a, ∑ b, ∑ j, (M i a b * W i j) * (N j b a * star (W i j))) =
      ∑ a, ∑ j, ∑ b, (M i a b * W i j) * (N j b a * star (W i j)) := by
    apply Finset.sum_congr rfl
    intro a _
    exact Finset.sum_comm
  rw [hc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  simp only [starRingEnd_apply]
  ring

lemma helperUnitary_mul (U V : unitary (Matrix n n ℂ)) :
    helperUnitary (m := m) (U * V) = helperUnitary U * helperUnitary V := by
  apply Subtype.ext
  change (1 : Matrix m m ℂ) ⊗ₖ ((U : Matrix n n ℂ) * (V : Matrix n n ℂ)) =
    ((1 : Matrix m m ℂ) ⊗ₖ (U : Matrix n n ℂ)) * ((1 : Matrix m m ℂ) ⊗ₖ (V : Matrix n n ℂ))
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]

lemma helperUnitary_star (U : unitary (Matrix n n ℂ)) :
    helperUnitary (m := m) (star U) = star (helperUnitary U) := by
  apply Subtype.ext
  change (1 : Matrix m m ℂ) ⊗ₖ (U : Matrix n n ℂ)ᴴ =
    ((1 : Matrix m m ℂ) ⊗ₖ (U : Matrix n n ℂ))ᴴ
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

/-- Exact finite eigenbasis-overlap formula for arbitrary physical blocks. -/
theorem trace_blockLift_mul (U V : unitary (Matrix n n ℂ))
    (M N : n → Matrix m m ℂ) :
    Matrix.trace (blockLift U M * blockLift V N) =
      ∑ i, ∑ j, (overlap U V i j : ℂ) * Matrix.trace (M i * N j) := by
  let K : Matrix (m × n) (m × n) ℂ := helperUnitary (m := m) U
  let L : Matrix (m × n) (m × n) ℂ := helperUnitary (m := m) V
  have hW : Kᴴ * L =
      (1 : Matrix m m ℂ) ⊗ₖ (((star U * V : unitary (Matrix n n ℂ))) : Matrix n n ℂ) := by
    change ((star (helperUnitary (m := m) U) * helperUnitary V :
      unitary (Matrix (m × n) (m × n) ℂ)) : Matrix (m × n) (m × n) ℂ) = _
    rw [← helperUnitary_star, ← helperUnitary_mul]
    rfl
  have hWs : Lᴴ * K =
      ((1 : Matrix m m ℂ) ⊗ₖ (((star U * V : unitary (Matrix n n ℂ))) : Matrix n n ℂ))ᴴ := by
    rw [← hW, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  change Matrix.trace ((K * Matrix.blockDiagonal M * Kᴴ) * (L * Matrix.blockDiagonal N * Lᴴ)) = _
  calc
    _ = Matrix.trace (Matrix.blockDiagonal M * (Kᴴ * L) * Matrix.blockDiagonal N * (Lᴴ * K)) := by
      calc
        _ = Matrix.trace (K * (Matrix.blockDiagonal M * Kᴴ * L * Matrix.blockDiagonal N * Lᴴ)) := by
          simp only [Matrix.mul_assoc]
        _ = Matrix.trace ((Matrix.blockDiagonal M * Kᴴ * L * Matrix.blockDiagonal N * Lᴴ) * K) :=
          Matrix.trace_mul_comm _ _
        _ = _ := by
          simp only [Matrix.mul_assoc]
    _ = _ := by rw [hW, hWs, trace_block_cross]; rfl

theorem rTr_blockLift_mul (U V : unitary (Matrix n n ℂ))
    (M N : n → Matrix m m ℂ) :
    rTr (blockLift U M * blockLift V N) =
      ∑ i, ∑ j, overlap U V i j * rTr (M i * N j) := by
  unfold rTr
  rw [trace_blockLift_mul]
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]

lemma blockLift_mul (U : unitary (Matrix n n ℂ)) (M N : n → Matrix m m ℂ) :
    blockLift U M * blockLift U N = blockLift U (fun i => M i * N i) := by
  rw [blockLift, blockLift, ← map_mul, ← Matrix.blockDiagonal_mul]
  rfl

lemma rTr_blockLift (U : unitary (Matrix n n ℂ)) (M : n → Matrix m m ℂ) :
    rTr (blockLift U M) = ∑ i, rTr (M i) := by
  simp only [rTr, trace_blockLift, Complex.re_sum]

/-- The genuine CFC-log Umegaki identity for independent helper eigenbases.
No simultaneous diagonalization of the two block families is used. -/
theorem quantumRelEntropy_blockLift (U V : unitary (Matrix n n ℂ))
    (M N : n → Matrix m m ℂ) (hM : ∀ i, (M i).IsHermitian)
    (hN : ∀ j, (N j).IsHermitian) :
    quantumRelEntropy (blockLift U M) (blockLift V N) =
      ∑ i, ∑ j, overlap U V i j * quantumRelEntropy (M i) (N j) := by
  unfold quantumRelEntropy
  rw [matrixLog_blockLift U M hM, matrixLog_blockLift V N hN, Matrix.mul_sub,
    rTr_sub, blockLift_mul, rTr_blockLift, rTr_blockLift_mul]
  simp_rw [Matrix.mul_sub, rTr_sub, mul_sub, Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_mul, overlap_rows, one_mul]

omit [Fintype n] [Fintype m] [DecidableEq m] in
lemma blockDiagonal_posDef [Finite n] [Finite m] (M : n → Matrix m m ℂ) (hM : ∀ i, (M i).PosDef) :
    (Matrix.blockDiagonal M).PosDef := by
  classical
  let : Fintype n := Fintype.ofFinite n
  let : Fintype m := Fintype.ofFinite m
  rw [blockDiagonal_spectral M (fun i => (hM i).isHermitian)]
  apply spectralState_posDef
  intro x
  exact (hM x.2).eigenvalues_pos x.1

lemma blockLift_posDef (U : unitary (Matrix n n ℂ))
    (M : n → Matrix m m ℂ) (hM : ∀ i, (M i).PosDef) :
    (blockLift U M).PosDef := by
  rw [blockLift, conjStarAlgAut_apply]
  apply isUnit_coe.posDef_star_right_conjugate_iff.mpr
  exact blockDiagonal_posDef M hM

omit [Fintype m] [DecidableEq m] in
lemma posDef_real_smul [Finite m] {A : Matrix m m ℂ} (hA : A.PosDef) (c : ℝ) (hc : 0 < c) :
    (c • A).PosDef := by
  classical
  let : Fintype m := Fintype.ofFinite m
  apply (hA.posSemidef.smul hc.le).posDef_iff_isUnit.mpr
  rw [Algebra.smul_def]
  exact ((isUnit_iff_ne_zero.mpr hc.ne').map (algebraMap ℝ (Matrix m m ℂ))).mul hA.isUnit

lemma matrixLog_real_smul {A : Matrix m m ℂ} (hA : A.PosDef) (c : ℝ) (hc : 0 < c) :
    matrixLog (c • A) = (Real.log c) • (1 : Matrix m m ℂ) + matrixLog A := by
  rw [matrixLog, ← cfc_comp_const_mul c Real.log A
    ((A.finite_real_spectrum.image _).continuousOn _) hA.isHermitian.isSelfAdjoint]
  have he : (spectrum ℝ A).EqOn (fun x => Real.log (c*x))
      (fun x => Real.log c + Real.log x) := by
    intro x hx
    rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    exact Real.log_mul hc.ne' (hA.eigenvalues_pos i).ne'
  rw [cfc_congr he, cfc_const_add _ _ _ (A.finite_real_spectrum.continuousOn _)
    hA.isHermitian.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]
  rfl

/-- The logarithmic normalization cancels exactly on both sides of a pair. -/
lemma quantumRelEntropy_real_smul {A B : Matrix m m ℂ} (hA : A.PosDef) (hB : B.PosDef)
    (c : ℝ) (hc : 0 < c) :
    quantumRelEntropy (c • A) (c • B) = c * quantumRelEntropy A B := by
  unfold quantumRelEntropy
  rw [matrixLog_real_smul hA c hc, matrixLog_real_smul hB c hc]
  have he : (Real.log c) • (1 : Matrix m m ℂ) + matrixLog A -
      ((Real.log c) • 1 + matrixLog B) = matrixLog A - matrixLog B := by abel
  rw [he, Matrix.smul_mul, rTr_real_smul]

/-- The lifted block state divided by the helper dimension. -/
def normalizedLift (U : unitary (Matrix n n ℂ)) (M : n → Matrix m m ℂ) :
    Matrix (m × n) (m × n) ℂ := (Fintype.card n : ℝ)⁻¹ • blockLift U M

omit [DecidableEq n] in
lemma normalization_pos [Nonempty n] : 0 < (Fintype.card n : ℝ)⁻¹ := by positivity

theorem quantumRelEntropy_normalizedLift [Nonempty n] (U V : unitary (Matrix n n ℂ))
    (M N : n → Matrix m m ℂ) (hM : ∀ i, (M i).PosDef) (hN : ∀ j, (N j).PosDef) :
    quantumRelEntropy (normalizedLift U M) (normalizedLift V N) =
      (Fintype.card n : ℝ)⁻¹ *
        ∑ i, ∑ j, overlap U V i j * quantumRelEntropy (M i) (N j) := by
  rw [normalizedLift, normalizedLift, quantumRelEntropy_real_smul
    (blockLift_posDef U M hM) (blockLift_posDef V N hN) _ normalization_pos,
    quantumRelEntropy_blockLift U V M N (fun i => (hM i).isHermitian)
      (fun j => (hN j).isHermitian)]

lemma normalizedLift_faithfulDensity [Nonempty n] (U : unitary (Matrix n n ℂ))
    (M : n → Matrix m m ℂ) (hM : ∀ i, IsFaithfulDensity (M i)) :
    IsFaithfulDensity (normalizedLift U M) := by
  refine ⟨posDef_real_smul (blockLift_posDef U M (fun i => (hM i).1)) _ normalization_pos, ?_⟩
  simp only [normalizedLift, Matrix.trace_smul, trace_blockLift, Complex.real_smul]
  simp only [show (∑ i, Matrix.trace (M i)) = (Fintype.card n : ℂ) by
    simp only [(hM _).2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul]
  norm_cast
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero))

end C003B.SpectralBlockTrace
