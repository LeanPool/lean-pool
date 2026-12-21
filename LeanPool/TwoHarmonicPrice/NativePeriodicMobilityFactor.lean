/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativePeriodicLiftCoefficients
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! # A periodic smooth square factor of the actual positive-definite mobility -/

@[expose] public section

noncomputable section

open Matrix

namespace C201.AppendixB.Path

/-- The Schur complement obtained by eliminating coordinate zero. -/
def mobilityPivotComplement {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    Matrix (Fin n) (Fin n) ℝ := fun i j ↦ A i.succ j.succ - A i.succ 0 * A 0 j.succ / A 0 0

/-- Lift a column on the smaller coordinate space to the orthogonal
complement of coordinate zero in the inner product defined by A. -/
private def pivotLift {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    Matrix (Fin (n + 1)) (Fin n) ℝ :=
  Fin.cons (fun j ↦ -(A 0 j.succ / A 0 0)) (1 : Matrix (Fin n) (Fin n) ℝ)

private theorem pivotLift_zero {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (j : Fin n) : pivotLift A 0 j = -(A 0 j.succ / A 0 0) := by rfl

private theorem pivotLift_succ {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (i j : Fin n) : pivotLift A i.succ j = (1 : Matrix (Fin n) (Fin n) ℝ) i j := by rfl

private theorem pivotLift_injective {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    Function.Injective (pivotLift A).mulVec := by
  intro x y h
  funext i
  simpa [Matrix.mulVec, dotProduct, pivotLift_succ, Matrix.one_apply, ite_mul] using
    congrFun h i.succ

private theorem mobilityPivotComplement_posDef {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hA : A.PosDef) :
    (mobilityPivotComplement A).PosDef := by
  have ha : A 0 0 ≠ 0 := (hA.diag_pos (i := 0)).ne'
  have product (i j) : (A * pivotLift A) i j = A i 0 * -(A 0 j.succ / A 0 0) + A i j.succ := by
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    simp [pivotLift_zero, pivotLift_succ, Matrix.one_apply, mul_ite]
  have zeroRow (j) : (A * pivotLift A) 0 j = 0 := by
    rw [product]
    field_simp [ha]
    ring
  have matrix_eq :
    (pivotLift A).conjTranspose * A * pivotLift A = mobilityPivotComplement A := by
    rw [Matrix.mul_assoc]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_succ, zeroRow]
    simp only [Matrix.conjTranspose_apply, pivotLift_succ, star_trivial, mul_zero, zero_add]
    simp [Matrix.one_apply, ite_mul, product, mobilityPivotComplement]
    ring
  rw [← matrix_eq]
  exact hA.conjTranspose_mul_mul_same (pivotLift_injective A)

/-- Recursive lower triangular square factor. All pivots of a positive
definite input are positive, so this formula varies smoothly on that cone. -/
def nativeMobilityFactor : (n : ℕ) → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ
  | 0, _ => 0
  | n + 1, A =>
    Fin.cons (Fin.cons (Real.sqrt (A 0 0)) (fun _ ↦ 0))
      (fun i ↦
        Fin.cons (A i.succ 0 / Real.sqrt (A 0 0))
          (nativeMobilityFactor n (mobilityPivotComplement A) i))

private theorem factor_zero_zero {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    nativeMobilityFactor (n + 1) A 0 0 = Real.sqrt (A 0 0) :=
  rfl

private theorem factor_zero_succ {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (j : Fin n) : nativeMobilityFactor (n + 1) A 0 j.succ = 0 :=
  rfl

private theorem factor_succ_zero {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (i : Fin n) : nativeMobilityFactor (n + 1) A i.succ 0 = A i.succ 0 / Real.sqrt (A 0 0) :=
  rfl

private theorem factor_succ_succ {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (i j : Fin n) :
    nativeMobilityFactor (n + 1) A i.succ j.succ =
      nativeMobilityFactor n (mobilityPivotComplement A) i j :=
  rfl

/-- The factor has the covariance of the input matrix, including in dimension zero. -/
theorem nativeMobilityFactor_mul_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.PosDef) : nativeMobilityFactor n A * (nativeMobilityFactor n A).transpose = A := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    have a : 0 < A 0 0 := hA.diag_pos
    have s : Real.sqrt (A 0 0) ≠ 0 := (Real.sqrt_pos.2 a).ne'
    have square := Real.sq_sqrt a.le
    have symm (j : Fin n) : A j.succ 0 = A 0 j.succ := by
      simpa using hA.isHermitian.apply 0 j.succ
    have factorTail := ih (mobilityPivotComplement A) (mobilityPivotComplement_posDef hA)
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    simp only [Matrix.transpose_apply]
    refine Fin.cases ?_ (fun i ↦ ?_) i <;> refine Fin.cases ?_ (fun j ↦ ?_) j
    · simpa [factor_zero_zero, factor_zero_succ, pow_two] using square
    · simp [factor_zero_zero, factor_zero_succ, factor_succ_zero, symm]
      field_simp [s]
    · simp [factor_zero_zero, factor_zero_succ, factor_succ_zero, s]
    · have tail := congrFun (congrFun factorTail i) j
      change
        (∑ k,
            nativeMobilityFactor n (mobilityPivotComplement A) i k *
              nativeMobilityFactor n (mobilityPivotComplement A) j k) =
          _ at tail
      simp only [factor_succ_zero, factor_succ_succ, tail, mobilityPivotComplement]
      rw [div_mul_div_comm, ← pow_two, Real.sq_sqrt a.le, ← symm j]
      ring

/-- Componentwise regularity is inherited by every entry of the square factor. -/
theorem contDiff_nativeMobilityFactor {d n : ℕ} (M : (Fin d → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (hp : ∀ x, (M x).PosDef) (hc : ∀ i j, ContDiff ℝ 1 fun x ↦ M x i j) :
    ∀ i j, ContDiff ℝ 1 fun x ↦ nativeMobilityFactor n (M x) i j := by
  induction n with
  | zero => exact fun i ↦ Fin.elim0 i
  | succ n ih =>
    have pp (x) : 0 < M x 0 0 := (hp x).diag_pos
    have root := (hc 0 0).sqrt (fun x ↦ (pp x).ne')
    have rest :=
      ih (fun x ↦ mobilityPivotComplement (M x))
        (fun x ↦ mobilityPivotComplement_posDef (hp x))
        (fun i j ↦
          (hc i.succ j.succ).sub
            (((hc i.succ 0).mul (hc 0 j.succ)).div (hc 0 0) (fun x ↦ (pp x).ne')))
    intro i j
    refine Fin.cases ?_ (fun i ↦ ?_) i <;> refine Fin.cases ?_ (fun j ↦ ?_) j
    · simpa [nativeMobilityFactor] using root
    · simpa [nativeMobilityFactor] using
        (contDiff_const : ContDiff ℝ 1 fun _ : Fin d → ℝ ↦ (0 : ℝ))
    · simpa [nativeMobilityFactor] using
        (hc i.succ 0).fun_div root (fun x ↦ (Real.sqrt_pos.2 (pp x)).ne')
    · simpa [nativeMobilityFactor] using rest i j

private theorem contDiff_matrixDetEntries {d n : ℕ}
    (M : (Fin d → ℝ) → Matrix (Fin n) (Fin n) ℝ) (hc : ∀ i j, ContDiff ℝ 1 fun x ↦ M x i j) :
    ContDiff ℝ 1 fun x ↦ (M x).det := by
  simp_rw [Matrix.det_apply']
  exact ContDiff.sum fun π _ ↦ contDiff_const.mul <| contDiff_prod fun i _ ↦ hc (π i) i

/-- Smoothness of the inverse on a nonsingular real finite matrix field. -/
private theorem contDiff_invEntry {d n : ℕ} (M : (Fin d → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (hc : ∀ i j, ContDiff ℝ 1 fun x ↦ M x i j) (hdet : ∀ x, (M x).det ≠ 0) :
    ∀ i j, ContDiff ℝ 1 fun x ↦ (M x)⁻¹ i j := by
  cases n with
  | zero => exact fun i ↦ Fin.elim0 i
  | succ n =>
    intro i j
    simp_rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
      Matrix.adjugate_fin_succ_eq_det_submatrix]
    exact
      ((contDiff_matrixDetEntries M hc).inv hdet).mul <|
        contDiff_const.mul <|
          contDiff_matrixDetEntries (fun x ↦ (M x).submatrix j.succAbove i.succAbove)
            (fun a b ↦ hc (j.succAbove a) (i.succAbove b))

/-- Actual square covariance factor and its inverse for a periodic positive
definite mobility. Both have componentwise C¹ regularity and identical periods. -/
theorem native_periodic_mobility_square_factor {d n : ℕ} (period : Fin d → ℝ)
    (M : (Fin d → ℝ) → Matrix (Fin n) (Fin n) ℝ) (hp : ∀ x, (M x).PosDef)
    (hc : ∀ i j, ContDiff ℝ 1 fun x ↦ M x i j)
    (periodic : ∀ x z, M (x + nativeRectPeriod period z) = M x) :
    ∃ σ : (Fin d → ℝ) → Matrix (Fin n) (Fin n) ℝ,
      (∀ i j, ContDiff ℝ 1 fun x ↦ σ x i j) ∧
        (∀ x z, σ (x + nativeRectPeriod period z) = σ x) ∧
          (∀ x, σ x * (σ x).transpose = M x) ∧
            (∀ x, (σ x).det ≠ 0) ∧
              (∀ i j, ContDiff ℝ 1 fun x ↦ (σ x)⁻¹ i j) ∧
                (∀ x z, (σ (x + nativeRectPeriod period z))⁻¹ = (σ x)⁻¹) := by
  let σ (x) := nativeMobilityFactor n (M x)
  have cov (x) : σ x * (σ x).transpose = M x := nativeMobilityFactor_mul_transpose _ (hp x)
  have detNe (x) : (σ x).det ≠ 0 := by
    intro h
    have := congrArg Matrix.det (cov x)
    rw [Matrix.det_mul, Matrix.det_transpose, h, zero_mul] at this
    exact (hp x).det_pos.ne' this.symm
  have reg := contDiff_nativeMobilityFactor M hp hc
  have per (x z) : σ (x + nativeRectPeriod period z) = σ x :=
    congrArg (nativeMobilityFactor n) (periodic x z)
  exact
    ⟨σ, reg, per, cov, detNe, contDiff_invEntry σ reg detNe, fun x z ↦ congrArg _ (per x z)⟩

end C201.AppendixB.Path
