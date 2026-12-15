/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113CPDiamondIdentity

/-! Genuine Schatten-one ideal estimates, derived from the existing CFC
dilation and positive trace estimate. No ideal-norm hypothesis is assumed. -/

@[expose] public section

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder BigOperators Matrix.Norms.L2Operator Kronecker
namespace C113.SchattenOne
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

theorem norm_mul_left_le (A X : Matrix n n ℂ) : norm (A * X) ≤ ‖A‖ * norm X := by
  by_cases hz : A = 0
  · subst A; simp
  have hK : 0 < ‖A‖ := _root_.norm_pos_iff.mpr hz
  let K := ‖A‖
  let V : Matrix (n ⊕ n) (n ⊕ n) ℂ := Matrix.fromBlocks A 0 0 ((K : ℂ) • 1)
  have hQ : Vᴴ * V ≤ (K ^ 2) • (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ) := by
    apply sub_nonneg.mp
    apply Matrix.PosSemidef.nonneg
    have hA : ((K ^ 2) • (1 : Matrix n n ℂ) - Aᴴ * A).PosSemidef := by
      suffices hh : 0 ≤ (K ^ 2) • (1 : Matrix n n ℂ) - Aᴴ * A from hh.posSemidef
      apply sub_nonneg.mpr
      simpa only [K, star_eq_conjTranspose, Algebra.algebraMap_eq_smul_one] using
        CStarAlgebra.star_mul_le_algebraMap_norm_sq A
    have hzero : (0 : Matrix n n ℂ).PosSemidef := (le_refl 0).posSemidef
    convert posSemidef_blockDiagonal hA hzero using 1
    ext i j
    cases i <;> cases j <;>
      simp [V, Matrix.fromBlocks_multiply, Matrix.fromBlocks_conjTranspose,
        Matrix.one_apply, smul_smul, pow_two, K]
  let T := (C113.conjugationOperator V).toLinearMap
  have ht : ∀ {Y : Matrix (n ⊕ n) (n ⊕ n) ℂ}, Y.PosSemidef →
      (Matrix.trace (T Y)).re ≤ K ^ 2 * (Matrix.trace Y).re := by
    intro Y hY
    change (Matrix.trace (V * Y * Vᴴ)).re ≤ _
    rw [Matrix.trace_mul_cycle]
    exact trace_mul_le hY hQ
  have hp : ∀ {Y : Matrix (n ⊕ n) (n ⊕ n) ℂ}, Y.PosSemidef → (T Y).PosSemidef :=
    fun {_} hY => hY.mul_mul_conjTranspose_same V
  have he : T (dilation X) = dilation ((K : ℂ) • (A * X)) := by
    simp [T, V, dilation, Matrix.fromBlocks_multiply, Matrix.fromBlocks_conjTranspose,
      Matrix.conjTranspose_mul]
  have h := positive_trace_bounded_hermitian T hp ht (dilation_isHermitian X)
  rw [he, norm_dilation, norm_dilation, norm_smul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hK] at h
  dsimp only [K] at h
  nlinarith

theorem norm_mul_right_le (A X : Matrix n n ℂ) : norm (X * A) ≤ ‖A‖ * norm X := by
  rw [← norm_conjTranspose, Matrix.conjTranspose_mul]
  simpa [norm_conjTranspose, Matrix.l2_opNorm_conjTranspose] using norm_mul_left_le Aᴴ Xᴴ

omit [Fintype n] [DecidableEq n] [Fintype m] in
lemma posSemidef_kronecker_one {Q : Matrix n n ℂ} (hQ : Q.PosSemidef) :
    (Q ⊗ₖ (1 : Matrix m m ℂ)).PosSemidef :=
  hQ.kronecker Matrix.PosSemidef.one

theorem opNorm_kronecker_one_le (A : Matrix n n ℂ) :
    ‖A ⊗ₖ (1 : Matrix m m ℂ)‖ ≤ ‖A‖ := by
  cases isEmpty_or_nonempty (n × m) with
  | inl h =>
    have hz : A ⊗ₖ (1 : Matrix m m ℂ) = 0 := Subsingleton.elim _ _
    rw [hz, _root_.norm_zero]
    exact _root_.norm_nonneg _
  | inr h =>
    have hs : (‖A‖ ^ 2 • (1 : Matrix n n ℂ) - Aᴴ * A).PosSemidef := by
      apply Matrix.le_iff.mp
      simpa only [star_eq_conjTranspose, Algebra.algebraMap_eq_smul_one] using
        CStarAlgebra.star_mul_le_algebraMap_norm_sq A
    have ht := posSemidef_kronecker_one (m := m) hs
    have he : (‖A‖ ^ 2) • (1 : Matrix (n × m) (n × m) ℂ) -
        (A ⊗ₖ (1 : Matrix m m ℂ))ᴴ * (A ⊗ₖ (1 : Matrix m m ℂ)) =
        (‖A‖ ^ 2 • (1 : Matrix n n ℂ) - Aᴴ * A) ⊗ₖ (1 : Matrix m m ℂ) := by
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
        Matrix.one_mul]
      ext i j
      simp [Matrix.one_apply]
      split_ifs <;> simp_all [Prod.ext_iff]
    have hle : (A ⊗ₖ (1 : Matrix m m ℂ))ᴴ * (A ⊗ₖ (1 : Matrix m m ℂ)) ≤
        (‖A‖ ^ 2) • (1 : Matrix (n × m) (n × m) ℂ) :=
      sub_nonneg.mp (he.symm ▸ ht.nonneg)
    have hn := CStarAlgebra.norm_le_norm_of_le_of_nonneg hle
      (Matrix.posSemidef_conjTranspose_mul_self _).nonneg
    rw [Matrix.l2_opNorm_conjTranspose_mul_self, _root_.norm_smul, norm_one,
      mul_one, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at hn
    nlinarith [_root_.norm_nonneg (A ⊗ₖ (1 : Matrix m m ℂ)), _root_.norm_nonneg A]


end C113.SchattenOne
