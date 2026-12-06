/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113GeneratorDiamond

/-! Explicit norm-one eigenmatrix test for a traceless Hermitian coherent
generator. All spectral and norm statements are derived here. -/

@[expose] public section

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder BigOperators Matrix.Norms.L2Operator
namespace C113.SchattenOne
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

theorem norm_unitary_conjugate (U : Matrix.unitaryGroup n ℂ) (X : Matrix n n ℂ) :
    norm (Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) U X) = norm X := by
  let f := Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) U
  have hp : (f (CFC.sqrt (Xᴴ * X))).PosSemidef := by
    simpa only [f, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using
      (CFC.sqrt_nonneg (Xᴴ * X)).posSemidef.mul_mul_conjTranspose_same
        (U : Matrix n n ℂ)
  have hs : CFC.sqrt ((f X)ᴴ * f X) = f (CFC.sqrt (Xᴴ * X)) := by
    apply CFC.sqrt_unique
    · rw [← map_mul, CFC.sqrt_mul_sqrt_self _ (Matrix.posSemidef_conjTranspose_mul_self X).nonneg]
      simpa only [star_eq_conjTranspose] using (map_mul f Xᴴ X).trans
        (congrArg (fun Y => Y * f X) (map_star f X))
    · exact hp.nonneg
  rw [norm_eq_sqrt_trace, hs, trace_conjugate, ← norm_eq_sqrt_trace]

theorem norm_submatrix_equiv (e : m ≃ n) (X : Matrix n n ℂ) :
    norm (X.submatrix e e) = norm X := by
  have hs : CFC.sqrt ((X.submatrix e e)ᴴ * X.submatrix e e) =
      (CFC.sqrt (Xᴴ * X)).submatrix e e := by
    apply CFC.sqrt_unique
    · rw [Matrix.submatrix_mul_equiv, CFC.sqrt_mul_sqrt_self _
        (Matrix.posSemidef_conjTranspose_mul_self X).nonneg]
      rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
    · exact ((CFC.sqrt_nonneg (Xᴴ * X)).posSemidef.submatrix e).nonneg
  rw [norm_eq_sqrt_trace, hs, norm_eq_sqrt_trace]
  congr 1
  exact Fintype.sum_equiv e _ _ (fun i => rfl)

lemma norm_single (i j : n) : norm (Matrix.single i j (1 : ℂ)) = 1 := by
  let P : Matrix n n ℂ := Matrix.single j j 1
  have hP : P.PosSemidef := by
    have he : P = Matrix.diagonal (Pi.single j 1) :=
      (Matrix.diagonal_single j (1 : ℂ)).symm
    rw [he]
    exact Matrix.PosSemidef.diagonal (fun a => by
      by_cases h : a = j <;> simp [h])
  have hs : CFC.sqrt ((Matrix.single i j (1 : ℂ))ᴴ * Matrix.single i j 1) = P := by
    apply CFC.sqrt_unique
    · simp [P, Matrix.conjTranspose_single]
    · exact hP.nonneg
  rw [norm_eq_sqrt_trace, hs]
  simp [P, Matrix.trace, Matrix.diag, Matrix.single]

theorem traceless_eigenvalue_width [Nonempty n] {B : Matrix n n ℂ}
    (hB : B.IsHermitian) (ht : Matrix.trace B = 0) :
    ∃ i j : n, ‖B‖ ≤ |hB.eigenvalues i - hB.eigenvalues j| := by
  have hsum : ∑ i, hB.eigenvalues i = 0 := by
    have he := hB.trace_eq_sum_eigenvalues
    rw [ht] at he
    have hre := congrArg Complex.re he.symm
    simpa using hre
  have hn : ∃ j, hB.eigenvalues j ≤ 0 := by
    by_contra! h
    have hh : 0 < ∑ j, hB.eigenvalues j := Finset.sum_pos (fun j _ => h j) Finset.univ_nonempty
    linarith
  have hp : ∃ j, 0 ≤ hB.eigenvalues j := by
    by_contra! h
    have hh : ∑ j, hB.eigenvalues j < 0 := Finset.sum_neg (fun j _ => h j) Finset.univ_nonempty
    linarith
  rcases CStarAlgebra.norm_or_neg_norm_mem_spectrum B hB.isSelfAdjoint with h | h
  · rw [hB.spectrum_real_eq_range_eigenvalues] at h
    obtain ⟨i, hi⟩ := h
    obtain ⟨j, hj⟩ := hn
    refine ⟨i,j,?_⟩
    exact (by linarith : ‖B‖ ≤ hB.eigenvalues i - hB.eigenvalues j).trans (le_abs_self _)
  · rw [hB.spectrum_real_eq_range_eigenvalues] at h
    obtain ⟨i, hi⟩ := h
    obtain ⟨j, hj⟩ := hp
    refine ⟨i,j,?_⟩
    exact (by linarith : ‖B‖ ≤ -(hB.eigenvalues i - hB.eigenvalues j)).trans (neg_le_abs _)

theorem coherent_norm_probe [Nonempty n] {B : Matrix n n ℂ}
    (hB : B.IsHermitian) (ht : Matrix.trace B = 0) :
    ∃ X : Matrix n n ℂ, norm X = 1 ∧ ‖B‖ ≤ norm (coherentMap B X) := by
  obtain ⟨i,j,hij⟩ := traceless_eigenvalue_width hB ht
  let U := hB.eigenvectorUnitary
  let f := Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) U
  let E : Matrix n n ℂ := Matrix.single i j 1
  let X := f E
  have hBX : B * X - X * B = ((hB.eigenvalues i - hB.eigenvalues j : ℝ) : ℂ) • X := by
    conv_lhs => rw [hB.spectral_theorem]
    change f (Matrix.diagonal (fun a => (hB.eigenvalues a : ℂ))) * f E -
      f E * f (Matrix.diagonal (fun a => (hB.eigenvalues a : ℂ))) = _
    rw [← map_mul, ← map_mul, ← map_sub, ← map_smul]
    congr 1
    ext a b
    simp [E, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.single]
    split_ifs <;> simp_all
  refine ⟨X, ?_, ?_⟩
  · rw [norm_unitary_conjugate]
    exact norm_single i j
  · change ‖B‖ ≤ norm (-Complex.I • (B * X - X * B))
    rw [hBX, norm_smul, norm_smul, _root_.norm_neg, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, norm_unitary_conjugate, norm_single, mul_one]
    exact hij

lemma unamplified_norm_mem_diamondValues (T : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    {X : Matrix n n ℂ} (hX : norm X ≤ 1) : norm (T X) ∈ diamondValues T := by
  let e : n × Fin 1 ≃ n := Equiv.prodUnique n (Fin 1)
  refine ⟨1, X.submatrix e e, ?_, ?_⟩
  · rwa [norm_submatrix_equiv]
  · have he : C113.matrixAmplification T (X.submatrix e e) = (T X).submatrix e e := by
      ext a b
      rfl
    rw [he, norm_submatrix_equiv]

theorem dissipator_norm_le {k : Type*} [Fintype k] (L : k → Matrix n n ℂ)
    (X : Matrix n n ℂ) : norm (dissipatorMap L X) ≤ 2 * ‖C113.jumpIntensity L‖ * norm X := by
  let e : n × Fin 1 ≃ n := Equiv.prodUnique n (Fin 1)
  have h := dissipator_amplification_norm_le L (X.submatrix e e)
  have he : C113.matrixAmplification (dissipatorMap L) (X.submatrix e e) =
      (dissipatorMap L X).submatrix e e := by ext a b; rfl
  rwa [he, norm_submatrix_equiv, norm_submatrix_equiv] at h

/-- Reverse triangle on an explicit trace-norm-one eigenmatrix, with the
non-CP generator's diamond-value set already proved bounded above. -/
theorem generator_diamondNorm_lower [Nonempty n] {k : Type*} [Fintype k]
    {B : Matrix n n ℂ} (hB : B.IsHermitian) (ht : Matrix.trace B = 0)
    (L : k → Matrix n n ℂ) :
    ‖B‖ - 2 * ‖C113.jumpIntensity L‖ ≤ diamondNorm (generatorMap B L) := by
  obtain ⟨X,hX,hcoh⟩ := coherent_norm_probe hB ht
  have hD := dissipator_norm_le L X
  rw [hX, mul_one] at hD
  have hrev : norm (coherentMap B X) ≤ norm (generatorMap B L X) + norm (dissipatorMap L X) := by
    have he : coherentMap B X = generatorMap B L X - dissipatorMap L X := by
      simp only [generatorMap, LinearMap.add_apply, add_sub_cancel_right]
    rw [he]
    exact norm_sub_le_all_matrices _ _
  have hsup : norm (generatorMap B L X) ≤ diamondNorm (generatorMap B L) :=
    le_csSup (generator_diamondValues_bddAbove B L)
      (unamplified_norm_mem_diamondValues _ hX.le)
  linarith


end C113.SchattenOne
