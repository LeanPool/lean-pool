/-
Copyright (c) 2026 Pedro Tradacete. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pedro Tradacete
-/
module

public import LeanPool.PositiveInvariantSubspace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.Matrix
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.Data.Matrix.Composition
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-! The finite-dimensional ingredients of §2. Coordinates start at zero. -/

@[expose] public section

noncomputable section
open Polynomial
open scoped ComplexOrder

namespace PositiveInvariantSubspace

/-- Euclidean space with complex coordinates indexed by the given type. -/
abbrev Vec (ι : Type*) := EuclideanSpace ℂ ι
/-- Complex Euclidean space of the given finite dimension. -/
abbrev K (d : ℕ) := Vec (Fin d)
/-- A bounded endomorphism of finite-dimensional complex Euclidean space. -/
abbrev MatrixOp (d : ℕ) := Op ℂ (K d)

variable {d D : ℕ}

/-- §2. The unit coordinate vectors. -/
def basisVector {ι : Type*} [DecidableEq ι] (i : ι) : Vec ι :=
  EuclideanSpace.single i 1

/-- §2. Entry in row i and column j, computed in the Euclidean coordinate basis. -/
def entry (t : MatrixOp d) (i j : Fin d) : ℂ := t (basisVector j) i

/-- §2. Entrywise positivity, strict lower triangularity and positive first subdiagonal. -/
structure Triangular (t : MatrixOp d) : Prop where
  nonnegative : ∀ i j, 0 ≤ entry t i j
  lower : ∀ i j, i ≤ j → entry t i j = 0
  subdiagonal : ∀ i j : Fin d, i.val = j.val + 1 → 0 < entry t i j

/-- §2. Turn matrix entries into a bounded map between Euclidean spaces. -/
def matrixOperator {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (a : Matrix κ ι ℂ) : Vec ι →L[ℂ] Vec κ :=
  (Matrix.toLpLin 2 2 a).toContinuousLinearMap

/-- Lemma 2.1. The number of companion blocks. -/
abbrev blocks (d : ℕ) := max 2 d
/-- The Euclidean space indexed by a block number and a coordinate within the block. -/
abbrev BlockSpace (d : ℕ) := Vec (Fin (blocks d) × Fin d)

/-- Lemma 2.1. The repeated diagonal operator X, with copy index first. -/
def blockDiagonal (t : MatrixOp d) : Op ℂ (BlockSpace d) :=
  matrixOperator fun a b => if a.1 = b.1 then entry t a.2 b.2 else 0

/-- Lemma 2.1. The first block row is (t,0,…,ηt) and the subdiagonal blocks are ηI. -/
def companion (t : MatrixOp d) (η : ℝ) : Op ℂ (BlockSpace d) :=
  matrixOperator fun a b =>
    (if a.1.val = 0 ∧ b.1.val = 0 then entry t a.2 b.2 else 0) +
    (if a.1.val = 0 ∧ b.1.val + 1 = blocks d then (η : ℂ) * entry t a.2 b.2 else 0) +
    (if a.1.val = b.1.val + 1 ∧ a.2 = b.2 then (η : ℂ) else 0)

/-- Lemma 2.1, proof. The scalar block matrix over the commutative coefficient algebra. -/
def scalarCompanion {R : Type*} [CommRing R] (m : ℕ) (u η : R) : Matrix (Fin m) (Fin m) R :=
  fun i j => (if i.val = 0 ∧ j.val = 0 then u else 0) +
    (if i.val = 0 ∧ j.val + 1 = m then η * u else 0) +
    (if i.val = j.val + 1 then η else 0)

/-- Lemma 2.1, proof. Characteristic polynomial before specializing u to t. -/
theorem scalarCompanion_charpoly {R : Type*} [CommRing R] {m : ℕ} (hm : 2 ≤ m) (u η : R) :
    (scalarCompanion m u η).charpoly = X ^ m - C u * X ^ (m - 1) - C (η ^ m * u) := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  let A := (scalarCompanion (k + 2) u η).charmatrix
  let last : Fin (k + 2) := Fin.last (k + 1)
  have diagonal (i : Fin (k + 1)) : A i.succ i.succ = X := by
    simp [A, Matrix.charmatrix_apply_eq, scalarCompanion]
  have subdiag (i : Fin (k + 1)) : A i.succ i.castSucc = -C η := by
    rw [show A i.succ i.castSucc = -C (scalarCompanion _ u η i.succ i.castSucc) from
      Matrix.charmatrix_apply_ne _ _ _ (by intro h; have := congrArg Fin.val h; simp at this)]
    simp [scalarCompanion]
  have h0 : (A.submatrix Fin.succ (0 : Fin (k + 2)).succAbove).det = X ^ (k + 1) := by
    rw [Matrix.det_of_isLowerTriangular]
    · simp [Matrix.submatrix_apply, diagonal]
    · intro i j hij
      change i < j at hij
      simp only [Matrix.submatrix_apply, Fin.zero_succAbove]
      rw [show A i.succ j.succ = -C (scalarCompanion _ u η i.succ j.succ) from
        Matrix.charmatrix_apply_ne _ _ _ (Fin.succ_injective _ |>.ne hij.ne)]
      simp [scalarCompanion, show i.val ≠ j.val + 1 by omega]
  have hlast : (A.submatrix Fin.succ last.succAbove).det = (-C η) ^ (k + 1) := by
    rw [Matrix.det_of_isUpperTriangular]
    · simp [Matrix.submatrix_apply, last, subdiag]
    · intro i j hij
      change j < i at hij
      simp only [Matrix.submatrix_apply, last, Fin.succAbove_last]
      rw [show A i.succ j.castSucc = -C (scalarCompanion _ u η i.succ j.castSucc) from
        Matrix.charmatrix_apply_ne _ _ _ (by
          intro equality
          have values := congrArg Fin.val equality
          simp at values
          omega)]
      simp [scalarCompanion, show i.val ≠ j.val by omega]
  have az : A 0 0 = X - C u := by simp [A, Matrix.charmatrix_apply_eq, scalarCompanion]
  have azl : A 0 last = -C (η * u) := by
    rw [show A 0 last = -C (scalarCompanion _ u η 0 last) from
      Matrix.charmatrix_apply_ne _ _ _ (by intro h;have := congrArg Fin.val h;simp [last] at this)]
    simp [scalarCompanion, last]
  have mid (j : Fin (k + 2)) (hj : j ≠ 0) (hl : j ≠ last) : A 0 j = 0 := by
    rw [show A 0 j = -C (scalarCompanion _ u η 0 j) from Matrix.charmatrix_apply_ne _ _ _ hj.symm]
    have hj₀ : j.val ≠ 0 := fun h => hj (Fin.ext h)
    have hjl : j.val + 1 ≠ k + 2 := fun h => hl (Fin.ext (by change j.val = k + 1; omega))
    simp [scalarCompanion, hj₀, show j.val ≠ k + 1 by omega]
  change A.det = _
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Finset.sum_eq_single (Fin.last k)]
  · rw [show (Fin.last k).succ = last from Fin.succ_last k]
    simp only [Fin.val_zero, pow_zero, one_mul, az, h0, azl, hlast,
      show last.val = k + 1 from rfl, show k + 2 - 1 = k + 1 by omega, map_mul, map_pow]
    have hs : (-1 : R[X]) ^ (k + 1) * (-C η) ^ (k + 1) = C η ^ (k + 1) := by
      rw [← mul_pow]; simp
    rw [show X ^ (k + 2) = X ^ (k + 1) * (X : R[X]) by rw [pow_succ],
        show (C η) ^ (k + 2) = (C η) ^ (k + 1) * C η by rw [pow_succ]]
    linear_combination -(C η * C u) * hs
  · intro j _ hj
    have ne : j.succ ≠ last := by simpa [last, ← Fin.succ_last] using hj
    rw [mid _ (Fin.succ_ne_zero _) ne]; simp
  · simp

private def matrixHom {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Matrix ι ι ℂ →+* Op ℂ (Vec ι) where
  toFun := matrixOperator
  map_zero' := by
    apply ContinuousLinearMap.ext
    intro v
    exact LinearMap.congr_fun (map_zero (Matrix.toLpLin (m := ι) 2 2)) v
  map_add' A B := by
    apply ContinuousLinearMap.ext
    intro v
    exact LinearMap.congr_fun (map_add (Matrix.toLpLin 2 2) A B) v
  map_one' := by
    apply ContinuousLinearMap.ext
    intro v
    exact LinearMap.congr_fun (Matrix.toLpLin_one 2) v
  map_mul' A B := by
    apply ContinuousLinearMap.ext
    intro v
    exact LinearMap.congr_fun (Matrix.toLpLin_mul 2 2 2 A B) v

private def entryMatrix {d : ℕ} (t : MatrixOp d) : Matrix (Fin d) (Fin d) ℂ := Matrix.of (entry t)

private def specialize {d : ℕ} (t : MatrixOp d) :
    Matrix (Fin (blocks d)) (Fin (blocks d)) ℂ[X] →+* Op ℂ (BlockSpace d) :=
  matrixHom.comp ((Matrix.compRingEquiv (Fin (blocks d)) (Fin d) ℂ).toRingHom.comp
    (aeval (entryMatrix t)).toRingHom.mapMatrix)

private abbrev PM (d : ℕ) := Matrix (Fin (blocks d)) (Fin (blocks d)) ℂ[X]

private theorem specialize_scalar (t : MatrixOp d) (z : ℂ[X]) :
    specialize t (algebraMap ℂ[X] (PM d) z) =
    matrixOperator (fun a b : Fin (blocks d) × Fin d =>
      if a.1 = b.1 then (aeval (entryMatrix t) z) a.2 b.2 else 0) := by
  apply congrArg matrixOperator
  ext a b
  change (aeval (entryMatrix t) ((algebraMap ℂ[X] (PM d) z) a.1 b.1)) a.2 b.2 = _
  rw [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply]
  split <;> simp_all

private theorem specialize_X (t : MatrixOp d) :
    specialize t (algebraMap ℂ[X] (PM d) X) = blockDiagonal t := by
  rw [specialize_scalar]; simp [blockDiagonal, entryMatrix]

private theorem specialize_C (t : MatrixOp d) (z : ℂ) :
    specialize t (algebraMap ℂ[X] (PM d) (C z)) = z • 1 := by
  rw [specialize_scalar]
  have h : (fun a b : Fin (blocks d) × Fin d =>
    if a.1 = b.1 then (aeval (entryMatrix t) (C z)) a.2 b.2 else 0) =
      (z • (1 : Matrix _ _ ℂ)) := by
    funext a b
    simp [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply, Matrix.one_apply, Matrix.smul_apply,
      Prod.ext_iff, smul_eq_mul, ite_and]
  rw [h]
  apply ContinuousLinearMap.ext
  intro v
  change Matrix.toLpLin 2 2 (z • (1 : Matrix _ _ ℂ)) v = _
  rw [map_smul, Matrix.toLpLin_one]
  rfl

private theorem specialize_comp (t : MatrixOp d) (η : ℝ) :
    specialize t (scalarCompanion (blocks d) X (C (η : ℂ))) = companion t η := by
  apply congrArg matrixOperator
  ext a b
  change (aeval (entryMatrix t) (scalarCompanion (blocks d) X (C (η : ℂ)) a.1 b.1)) a.2 b.2 = _
  dsimp only [scalarCompanion]
  split_ifs <;> simp_all [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply, Matrix.add_apply,
    Matrix.mul_apply, entryMatrix]


/-- Equation (2.1) and the commutation used when taking powers. -/
theorem companion_identity (t : MatrixOp d) (η : ℝ) :
    let B := companion t η
    let X₀ := blockDiagonal t
    Commute X₀ B ∧ B ^ blocks d = X₀ * (B ^ (blocks d - 1) + (η ^ blocks d : ℂ) • 1) := by
  let M := scalarCompanion (blocks d) X (C (η : ℂ))
  have ch := Matrix.aeval_self_charpoly M
  rw [show M.charpoly = _ from scalarCompanion_charpoly (le_max_left 2 d) X (C (η : ℂ))] at ch
  simp only [map_sub, map_pow, map_mul, aeval_X, aeval_C] at ch
  have hh := congrArg (specialize t) ch
  simp only [map_sub, map_pow, map_mul, map_zero, M, specialize_comp, specialize_X,
    specialize_C] at hh
  have hcomm := congrArg (specialize t) (Algebra.commutes (R := ℂ[X]) (A := PM d) (X : ℂ[X]) M)
  simp only [map_mul, M, specialize_X, specialize_comp] at hcomm
  refine ⟨hcomm, ?_⟩
  rw [mul_add]
  rw [sub_sub, sub_eq_zero] at hh
  convert hh using 1
  simp only [Algebra.smul_def, mul_one, ← map_pow]
  exact congrArg (blockDiagonal t * companion t η ^ (blocks d - 1) + ·)
    (Algebra.commutes ((η : ℂ) ^ blocks d) (blockDiagonal t)).symm


theorem apply_eq_sum_entry (t : MatrixOp d) (v : K d) (i : Fin d) :
    t v i = ∑ j, v j * entry t i j := by
  let L := (EuclideanSpace.proj i).comp t
  have he := congrArg L ((EuclideanSpace.basisFun (Fin d) ℂ).sum_repr v)
  simpa [L, map_sum, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply,
    basisVector, entry, smul_eq_mul] using he.symm

private def blockRow (a : Fin (blocks d)) (x : BlockSpace d) : K d :=
  WithLp.toLp 2 fun i => x (a, i)

private theorem blockDiagonal_row (t : MatrixOp d) (a : Fin (blocks d)) (x : BlockSpace d) :
    blockRow a (blockDiagonal t x) = t (blockRow a x) := by
  apply PiLp.ext
  intro i
  rw [apply_eq_sum_entry]
  change ((Matrix.toLpLin 2 2 _ x) (a, i)) = _
  change (∑ j : Fin (blocks d) × Fin d, (if a = j.1 then entry t i j.2 else 0) * x j) = _
  simp [Fintype.sum_prod_type, blockRow, ite_mul, Finset.sum_ite_irrel, mul_comm]

private theorem blockDiagonal_row_pow (t : MatrixOp d) (k : ℕ) (a : Fin (blocks d))
    (x : BlockSpace d) : blockRow a ((blockDiagonal t ^ k) x) = (t ^ k) (blockRow a x) := by
  induction k with
  | zero => simp
  | succ k ih => simp only [pow_succ', mul_apply_eq_comp, blockDiagonal_row, ih]

/-- Lemma 2.1, proof. The explicit nilpotence bound for the companion. -/
theorem companion_nilpotent {t : MatrixOp d} (ht : t ^ d = 0) (η : ℝ) :
    companion t η ^ (blocks d * d) = 0 := by
  have hx : blockDiagonal t ^ d = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    apply PiLp.ext
    rintro ⟨a, i⟩
    have h := congrArg (fun y : K d => y i) (blockDiagonal_row_pow t d a x)
    simpa [ht, blockRow] using h
  obtain ⟨hcomm, he⟩ := companion_identity t η
  rw [pow_mul, he, (hcomm.pow_right _ |>.add_right ((Commute.one_right _).smul_right _)).mul_pow,
    hx, zero_mul]

/-- Lemma 2.1, proof. The finite geometric series gη and the specified polynomial hη. -/
def geometricInverse (d : ℕ) (η : ℝ) : ℂ[X] :=
  let a := C (((η : ℂ) ^ blocks d)⁻¹)
  a * ∑ j ∈ Finset.range (blocks d * d), (-a * X ^ (blocks d - 1)) ^ j

/-- A polynomial whose evaluation selects the distinguished companion block. -/
def selectorPolynomial (d : ℕ) (η : ℝ) : ℂ[X] := X ^ blocks d * geometricInverse d η

private theorem geometricInverse_spec {t : MatrixOp d} (ht : t ^ d = 0)
    {η : ℝ} (hη : 0 < η) :
    let B := companion t η
    let P := B ^ (blocks d - 1) + ((η : ℂ) ^ blocks d) • 1
    P * aeval B (geometricInverse d η) = 1 ∧ aeval B (geometricInverse d η) * P = 1 := by
  let B := companion t η
  let c := (η : ℂ) ^ blocks d
  let m := blocks d - 1
  let N := blocks d * d
  let u : ℂ[X] := -C c⁻¹ * X ^ m
  let p : ℂ[X] := X ^ m + C c
  have hc : c ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hη.ne')
  have hp : p * C c⁻¹ = 1 - u := by
    dsimp [p, u]
    rw [add_mul, ← C_mul, mul_inv_cancel₀ hc, map_one]
    ring
  have hpoly : p * geometricInverse d η = 1 - u ^ N := by
    change p * (C c⁻¹ * ∑ j ∈ Finset.range N, u ^ j) = _
    rw [← mul_assoc, hp, mul_neg_geom_sum]
  have hBN : B ^ N = 0 := companion_nilpotent ht η
  have hu : aeval B (u ^ N) = 0 := by
    have hm : 1 ≤ m := by dsimp [m, blocks]; omega
    have hpow : B ^ (m * N) = 0 := pow_eq_zero_of_le (by simpa using Nat.mul_le_mul_right N hm) hBN
    rw [show u ^ N = (-C c⁻¹) ^ N * X ^ (m * N) by rw [pow_mul (X : ℂ[X])]; exact mul_pow ..]
    simp [hpow]
  have hprod : aeval B (p * geometricInverse d η) = 1 := by simp [hpoly, hu]
  have heval : aeval B p = B ^ m + c • 1 := by simp [p, Algebra.algebraMap_eq_smul_one]
  constructor
  · simpa only [map_mul, heval] using hprod
  · rw [mul_comm] at hprod
    simpa only [map_mul, heval] using hprod

/-- Lemma 2.1, proof. The inverse in the polynomial algebra. -/
theorem companion_polynomial_inverse {t : MatrixOp d} (ht : t ^ d = 0)
    {η : ℝ} (hη : 0 < η) :
    ∃ g : ℂ[X], let B := companion t η
               let C := B ^ (blocks d - 1) + (η ^ blocks d : ℂ) • 1
               C * aeval B g = 1 ∧ aeval B g * C = 1 := by
  exact ⟨geometricInverse d η, geometricInverse_spec ht hη⟩

/-- Lemma 2.1, proof. This explicit choice realizes the two required values. -/
theorem selectorPolynomial_spec {t : MatrixOp d} (ht : t ^ d = 0) {η : ℝ} (hη : 0 < η) :
    aeval t (selectorPolynomial d η) = 0 ∧
    aeval (companion t η) (selectorPolynomial d η) = blockDiagonal t := by
  obtain ⟨hi, _⟩ := geometricInverse_spec ht hη
  obtain ⟨_, hb⟩ := companion_identity t η
  have hm : t ^ blocks d = 0 := pow_eq_zero_of_le (le_max_right 2 d) ht
  constructor
  · simp [selectorPolynomial, hm]
  · simp only [selectorPolynomial, map_mul, map_pow, aeval_X]
    rw [hb, mul_assoc, hi, mul_one]

/-- Lemma 2.1. A single polynomial separates t from the repeated diagonal. -/
theorem companion_polynomial {t : MatrixOp d} (ht : t ^ d = 0) {η : ℝ} (hη : 0 < η) :
    ∃ h : ℂ[X], X ^ blocks d ∣ h ∧ aeval t h = 0 ∧
      aeval (companion t η) h = blockDiagonal t := by
  exact ⟨selectorPolynomial d η, dvd_mul_right _ _, selectorPolynomial_spec ht hη⟩

/-- §2. The first nonzero coordinate. -/
def FirstAt (v : K d) (r : Fin d) : Prop := v r ≠ 0 ∧ ∀ i < r, v i = 0

private theorem next_prefix_zero {t : MatrixOp d} (ht : Triangular t) {v : K d} {k : ℕ}
    (hv : ∀ j : Fin d, j.val < k → v j = 0) :
    ∀ i : Fin d, i.val < k + 1 → t v i = 0 := by
  intro i hi
  rw [apply_eq_sum_entry]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : j.val < k
  · rw [hv j hj, zero_mul]
  · rw [ht.lower i j (show i.val ≤ j.val by omega), mul_zero]

private theorem firstAt_next {t : MatrixOp d} (ht : Triangular t) {v : K d} {r : Fin d}
    (hv : FirstAt v r) (hr : r.val + 1 < d) :
    FirstAt (t v) ⟨r.val + 1, hr⟩ := by
  let i : Fin d := ⟨r.val + 1, hr⟩
  refine ⟨?_, next_prefix_zero ht hv.2⟩
  change t v i ≠ 0
  rw [apply_eq_sum_entry, Finset.sum_eq_single r]
  · exact mul_ne_zero hv.1 (ht.subdiagonal i r rfl).ne'
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with hj | hj
    · rw [hv.2 j hj, zero_mul]
    · rw [ht.lower i j (show r.val + 1 ≤ j.val from hj), mul_zero]
  · simp

/-- §2. Powers move the first nonzero coordinate forward by exactly their exponent. -/
theorem firstAt_pow {t : MatrixOp d} (ht : Triangular t) {v : K d} {r : Fin d}
    (hv : FirstAt v r) (j : ℕ) (hj : r.val + j < d) :
    FirstAt ((t ^ j) v) ⟨r.val + j, hj⟩ := by
  induction j with
  | zero => simpa [FirstAt] using hv
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact firstAt_next ht (ih (by omega)) hj

/-- §2. The linear subspace t²ℂ[t] of bounded operators. -/
def squareIdeal (t : MatrixOp d) : Submodule ℂ (MatrixOp d) :=
  LinearMap.range ((LinearMap.mulLeft ℂ (t ^ 2)).comp (aeval t).toLinearMap)

private def prefixSpace (d k : ℕ) : Submodule ℂ (K d) where
  carrier := {x | ∀ i : Fin d, i.val < k → x i = 0}
  zero_mem' := by simp
  add_mem' hx hy i hi := by simp [hx i hi, hy i hi]
  smul_mem' a x hx i hi := by simp [hx i hi]

private theorem prefix_eq_span (d k : ℕ) :
    prefixSpace d k = Submodule.span ℂ (basisVector '' {i : Fin d | k ≤ i.val}) := by
  apply le_antisymm
  · intro x hx
    rw [← (EuclideanSpace.basisFun (Fin d) ℂ).sum_repr x]
    apply Submodule.sum_mem
    intro i _
    by_cases hi : k ≤ i.val
    · apply Submodule.smul_mem
      rw [EuclideanSpace.basisFun_apply]
      exact Submodule.subset_span ⟨i, hi, rfl⟩
    · simp [EuclideanSpace.basisFun_repr, hx i (by omega)]
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩ i hi
    have hij : i ≠ j := by intro h; subst j; exact (not_le_of_gt hi) hj
    simp [basisVector, EuclideanSpace.single, hij]

private def squareImage (t : MatrixOp d) (v : K d) : Submodule ℂ (K d) :=
  (squareIdeal t).map ((ContinuousLinearMap.apply ℂ (K d)) v).toLinearMap

private theorem powers_prefix {t : MatrixOp d} (ht : Triangular t) {v : K d} {r : Fin d}
    (hv : FirstAt v r) (j : ℕ) : (t ^ j) v ∈ prefixSpace d (r.val + j) := by
  induction j with
  | zero => simpa [prefixSpace] using hv.2
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact next_prefix_zero ht ih

private theorem fill_tail {t : MatrixOp d} (ht : Triangular t) {v : K d} {r : Fin d}
    (hv : FirstAt v r) (k : ℕ) (hk : r.val + 2 ≤ k) (w : K d)
    (hw : w ∈ prefixSpace d k) : w ∈ squareImage t v := by
  by_cases hk' : k < d
  · let i : Fin d := ⟨k, hk'⟩
    let j := k - r.val
    have hj : r.val + j = k := by dsimp [j]; omega
    let u := (t ^ j) v
    have hu : FirstAt u i := by
      have hh := firstAt_pow ht hv j (by omega)
      simpa only [hj] using hh
    have hu_mem : u ∈ squareImage t v := by
      refine ⟨t ^ j, ⟨(X ^ (j - 2) : ℂ[X]), ?_⟩, rfl⟩
      change t ^ 2 * aeval t (X ^ (j - 2)) = _
      rw [map_pow, aeval_X, ← pow_add, show 2 + (j - 2) = j by omega]
    let a := w i / u i
    have hdiff : w - a • u ∈ prefixSpace d (k + 1) := by
      intro q hq
      by_cases he : q = i
      · subst q; change w i - a * u i = 0; simp [a, hu.1]
      · have hlt : q.val < k := by
          have hne : q.val ≠ k := fun heq => he (Fin.ext heq)
          omega
        change w q - a * u q = 0
        simp [hw q hlt, hu.2 q hlt]
    have hrec := fill_tail ht hv (k+1) (by omega) _ hdiff
    simpa using (squareImage t v).add_mem hrec ((squareImage t v).smul_mem a hu_mem)
  · have hh : w = 0 := PiLp.ext (fun i => hw i (by omega))
    rw [hh]; exact (squareImage t v).zero_mem
termination_by d - k

/-- Equation (2.2). The image of the square ideal on v is the indicated coordinate tail. -/
theorem tail_space {t : MatrixOp d} (ht : Triangular t) {v : K d} {r : Fin d}
    (hv : FirstAt v r) :
    (fun A : MatrixOp d => A v) '' squareIdeal t =
      (Submodule.span ℂ (basisVector '' {i : Fin d | r.val + 2 ≤ i.val}) : Set (K d)) := by
  rw [← prefix_eq_span]
  change ((squareImage t v : Submodule ℂ (K d)) : Set (K d)) = _
  apply congrArg SetLike.coe
  apply le_antisymm
  · rintro w ⟨A, ⟨p,hp⟩, rfl⟩
    change t ^ 2 * aeval t p = A at hp
    subst A
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simpa only [map_add, mul_add, add_apply] using (prefixSpace d (r.val + 2)).add_mem hp hq
    | monomial n a =>
      change (t ^ 2 * aeval t (monomial n a)) v ∈ _
      rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, mul_smul_comm,
        ← pow_add]
      apply Submodule.smul_mem
      exact fun i hi => powers_prefix ht hv (2+n) i (by omega)
  · exact fun w hw => fill_tail ht hv (r.val + 2) le_rfl w hw

/-- §2. Nilpotence and the minimal polynomial, including the one-dimensional zero matrix. -/
theorem triangular_minpoly {t : MatrixOp d} (ht : Triangular t) :
    t ^ d = 0 ∧ minpoly ℂ t = X ^ d := by
  have hv (k : ℕ) (v : K d) : ∀ i : Fin d, i.val < k → (t ^ k) v i = 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact next_prefix_zero ht ih
  have hn : t ^ d = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    exact PiLp.ext (fun i => hv d v i i.isLt)
  have he : aeval t (X ^ d : ℂ[X]) = 0 := by simpa using hn
  have hm := minpoly.monic (show IsIntegral ℂ t from ⟨X ^ d, monic_X_pow d, he⟩)
  obtain ⟨k, hk, hassoc⟩ := (dvd_prime_pow prime_X d).mp (minpoly.dvd ℂ t he)
  have hmk := eq_of_monic_of_associated hm (monic_X_pow k) hassoc
  refine ⟨hn, ?_⟩
  suffices d ≤ k by simpa [le_antisymm hk this] using hmk
  by_contra! hlt
  let z : Fin d := ⟨0, by omega⟩
  have hfirst : FirstAt (basisVector z) z := by
    refine ⟨by simp [basisVector, EuclideanSpace.single], fun i hi => ?_⟩
    exact (Nat.not_lt_zero i.val hi).elim
  have hnon := (firstAt_pow ht hfirst k (show z.val + k < d by simpa [z] using hlt)).1
  have hz : t ^ k = 0 := by simpa [hmk] using minpoly.aeval ℂ t
  exact hnon (by simp [hz])

/-- §2. The operator norm unit ball of t²ℂ[t]. -/
def idealBall (t : MatrixOp d) : Set (MatrixOp d) := {A | ‖A‖ ≤ 1 ∧ A ∈ squareIdeal t}

/-- §2. Reduce a polynomial representing A modulo zᵈ. -/
def qRep {t : MatrixOp d} (A : idealBall t) : ℂ[X] :=
  (X ^ 2 * A.property.2.choose) %ₘ (X ^ d)

/-- §2. The quotient p_A, also giving zero for the zero polynomial. -/
def pRep {t : MatrixOp d} (A : idealBall t) : ℂ[X] := (qRep A) /ₘ (X ^ 2)

/-- §2. The canonical representative and its uniqueness, including A = 0. -/
theorem representative_spec {t : MatrixOp d} (ht : Triangular t) (A : idealBall t) :
    (qRep A).degree < (d : WithBot ℕ) ∧ aeval t (qRep A) = A.val ∧
    qRep A = X ^ 2 * pRep A ∧ (A.val = 0 → pRep A = 0) ∧
    ∀ q : ℂ[X], q.degree < (d : WithBot ℕ) → X ^ 2 ∣ q → aeval t q = A.val → q = qRep A := by
  classical
  let f := X ^ 2 * A.property.2.choose
  have hmin := (triangular_minpoly ht).2
  have mon : (X ^ d : ℂ[X]).Monic := monic_X_pow d
  have deg : (qRep A).degree < (d : WithBot ℕ) := by
    simpa [qRep, f] using degree_modByMonic_lt f mon
  have ev : aeval t (qRep A) = A.val := by
    rw [qRep, ← hmin, minpoly.aeval_modByMonic_minpoly]
    simp only [map_mul, map_pow, aeval_X]
    exact A.property.2.choose_spec
  have div : X ^ 2 ∣ qRep A := by
    change X ^ 2 ∣ f %ₘ (X ^ d)
    rcases le_total d 2 with hd | hd
    · have hdiv : X ^ d ∣ f := (pow_dvd_pow X hd).trans (dvd_mul_right _ _)
      rw [(modByMonic_eq_zero_iff_dvd mon).2 hdiv]
      exact dvd_zero _
    · have heq := modByMonic_add_div f (X ^ d)
      apply (dvd_add_left ((pow_dvd_pow X hd).trans (dvd_mul_right _ (f /ₘ (X ^ d))))).mp
      rw [heq]
      exact dvd_mul_right _ _
  have factor : qRep A = X ^ 2 * pRep A := by
    have hh := modByMonic_add_div (qRep A) (X ^ 2)
    rwa [(modByMonic_eq_zero_iff_dvd (monic_X_pow 2)).2 div, zero_add, eq_comm] at hh
  have unique (q : ℂ[X]) (hq : q.degree < (d : WithBot ℕ)) (he : aeval t q = A.val) :
      q = qRep A := by
    have hdvd := minpoly.dvd ℂ t (show aeval t (q - qRep A) = 0 by rw [map_sub, he, ev, sub_self])
    rw [hmin] at hdvd
    have eq := modByMonic_eq_of_dvd_sub mon hdvd
    rwa [(modByMonic_eq_self_iff mon).2 (by simpa using hq),
      (modByMonic_eq_self_iff mon).2 (by simpa using deg)] at eq
  refine ⟨deg, ev, factor, ?_, fun q hq _ he => unique q hq he⟩
  intro hA
  have hz := unique 0 (by simp) (by simp [hA])
  simp [pRep, ← hz]

/-- §2. The finite-dimensional coefficient vectors come from a linear map on the ideal. -/
theorem coefficients_linear {t : MatrixOp d} (ht : Triangular t) :
    ∃ C : squareIdeal t →ₗ[ℂ] (Fin d → ℂ),
      ∀ (A : idealBall t) (j : Fin d), C ⟨A.val, A.property.2⟩ j = (pRep A).coeff j.val := by
  let F := (LinearMap.mulLeft ℂ (t ^ 2)).comp (aeval t).toLinearMap
  obtain ⟨G, hG⟩ := F.rangeRestrict.exists_rightInverse_of_surjective F.range_rangeRestrict
  let R := (divByMonicHom (X ^ 2 : ℂ[X])).comp ((modByMonicHom (X ^ d)).comp
    ((LinearMap.mulLeft ℂ (X ^ 2)).comp G))
  refine ⟨LinearMap.pi fun j => (lcoeff ℂ j.val).comp R, ?_⟩
  intro A j
  let a : F.range := ⟨A.val, A.property.2⟩
  have ha : F (G a) = A.val := congrArg Subtype.val (LinearMap.congr_fun hG a)
  have he (p : ℂ[X]) : aeval t (X ^ 2 * p) = F p := by simp [F]
  have hz : aeval t (X ^ 2 * G a - X ^ 2 * A.property.2.choose) = 0 := by
    rw [map_sub, he, he, ha]
    exact sub_eq_zero.mpr A.property.2.choose_spec.symm
  have hdvd := minpoly.dvd ℂ t hz
  rw [(triangular_minpoly ht).2] at hdvd
  have eq := modByMonic_eq_of_dvd_sub (monic_X_pow d) hdvd
  change (((X ^ 2 * G a) %ₘ (X ^ d)) /ₘ (X ^ 2)).coeff j.val = _
  rw [eq]
  rfl

/-- §2. Compactness of the coefficients and of the operator ball used in Proposition 2.2. -/
theorem ideal_compact {t : MatrixOp d} (ht : Triangular t) :
    IsCompact (idealBall t) ∧
      IsCompact (Set.range fun A : idealBall t => fun j : Fin d => (pRep A).coeff j.val) := by
  let : ProperSpace (MatrixOp d) := FiniteDimensional.proper ℂ _
  have hball : IsCompact (idealBall t) := by
    simpa [idealBall, Metric.closedBall, dist_zero_right, Set.inter_def] using
      (isCompact_closedBall (0 : MatrixOp d) 1).inter_right (squareIdeal
        t).isClosed_of_finiteDimensional
  obtain ⟨C, hC⟩ := coefficients_linear ht
  let : CompactSpace (idealBall t) := isCompact_iff_compactSpace.mp hball
  let incl : idealBall t → squareIdeal t := fun A => ⟨A.val, A.property.2⟩
  have hc : Continuous incl := continuous_subtype_val.subtype_mk _
  refine ⟨hball, ?_⟩
  simp_rw [← hC]
  exact isCompact_range (C.continuous_of_finiteDimensional.comp hc)

/-- §2. A coefficient majorant for the norm and the Lipschitz bound on contractions. -/
def coefficientCost (p : ℂ[X]) : ℝ := ∑ j ∈ p.support, (j + 1 : ℝ) * ‖p.coeff j‖

/-- §2. One admissible choice of the constant L(t). -/
def polyBound (t : MatrixOp d) : ℝ :=
  max 1 (sSup (Set.range fun A : idealBall t => coefficientCost (pRep A)
    + coefficientCost (qRep A)))

/-- §2. Telescoping powers of two contractions on the same Hilbert space. -/
theorem power_estimate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (U V : Op ℂ E) (hU : ‖U‖ ≤ 1) (hV : ‖V‖ ≤ 1) (j : ℕ) :
    ‖U ^ j - V ^ j‖ ≤ j * ‖U - V‖ := by
  have hpow (k : ℕ) : ‖V ^ k‖ ≤ 1 := by
    induction k with
    | zero => simpa only [pow_zero, ContinuousLinearMap.one_def]
      using ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := E)
    | succ k ih =>
      rw [pow_succ]
      exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hV).trans ih)
  induction j with
  | zero => simp
  | succ k ih =>
    have he : U ^ (k + 1) - V ^ (k + 1) = (U ^ k - V ^ k) * U + V ^ k * (U - V) := by
      rw [pow_succ, pow_succ, sub_mul, mul_sub]; abel
    rw [he]
    calc
      _ ≤ ‖(U ^ k - V ^ k) * U‖ + ‖V ^ k * (U - V)‖ := norm_add_le _ _
      _ ≤ ‖U ^ k - V ^ k‖ * ‖U‖ + ‖V ^ k‖ * ‖U - V‖ :=
        add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ ‖U ^ k - V ^ k‖ * 1 + 1 * ‖U - V‖ :=
        add_le_add (mul_le_mul_of_nonneg_left hU (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (hpow k) (norm_nonneg _))
      _ ≤ _ := by push_cast; linarith

private theorem cost_fin (p : ℂ[X]) (hp : p.degree < (d : WithBot ℕ)) :
    coefficientCost p = ∑ j : Fin d, (j.val + 1 : ℝ) * ‖p.coeff j.val‖ := by
  by_cases hz : p = 0
  · simp [hz, coefficientCost]
  rw [Fin.sum_univ_eq_sum_range (fun j => (j + 1 : ℝ) * ‖p.coeff j‖)]
  exact p.sum_over_range' (f := fun j c => (j + 1 : ℝ) * ‖c‖) (by simp)
    _ ((natDegree_lt_iff_degree_lt hz).2 hp)

private theorem costs_le_bound {t : MatrixOp d} (ht : Triangular t) (A : idealBall t) :
    coefficientCost (pRep A) + coefficientCost (qRep A) ≤ polyBound t := by
  classical
  let : CompactSpace (idealBall t) := isCompact_iff_compactSpace.mp (ideal_compact ht).1
  obtain ⟨C,hC⟩ := coefficients_linear ht
  let incl : idealBall t → squareIdeal t := fun B => ⟨B.val,B.property.2⟩
  have hc : Continuous incl := continuous_subtype_val.subtype_mk _
  have hp (j : Fin d) : Continuous (fun B : idealBall t => (pRep B).coeff j.val) := by
    simp_rw [← hC]
    exact (continuous_apply j).comp (C.continuous_of_finiteDimensional.comp hc)
  have hq (j : Fin d) : Continuous (fun B : idealBall t => (qRep B).coeff j.val) := by
    simp_rw [fun B => (representative_spec ht B).2.2.1, coeff_X_pow_mul']
    split_ifs
    · exact hp ⟨j.val - 2, by omega⟩
    · exact continuous_const
  have bound : BddAbove (Set.range fun B : idealBall t => coefficientCost (pRep B)
    + coefficientCost (qRep B)) := by
    apply IsCompact.bddAbove
    apply isCompact_range
    have dq (B : idealBall t) := (representative_spec ht B).1
    have dp (B : idealBall t) := (degree_divByMonic_le (qRep B) (X ^ 2)).trans_lt (dq B)
    simp_rw [fun B => cost_fin (pRep B) (dp B), fun B => cost_fin (qRep B) (dq B)]
    exact (continuous_finsetSum _ (fun j _ => continuous_const.mul (hp j).norm)).add
      (continuous_finsetSum _ (fun j _ => continuous_const.mul (hq j).norm))
  exact (le_csSup bound ⟨A,rfl⟩).trans (le_max_right _ _)

private theorem aeval_support {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : Op ℂ E) (p : ℂ[X]) :
    aeval T p = ∑ j ∈ p.support, p.coeff j • T ^ j := by
  calc
    _ = aeval T (∑ j ∈ p.support, C (p.coeff j) * X ^ j) := congrArg (aeval T)
      p.as_sum_support_C_mul_X_pow
    _ = _ := by simp [Algebra.algebraMap_eq_smul_one]

/-- Equation (2.3). The same L(t) works for every pair of contractions on every Hilbert space. -/
theorem polynomial_estimates {t : MatrixOp d} (ht : Triangular t) (A : idealBall t)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (U V : Op ℂ E) (hU : ‖U‖ ≤ 1) (hV : ‖V‖ ≤ 1) :
    1 ≤ polyBound t ∧ ‖aeval U (pRep A)‖ ≤ polyBound t ∧
    max ‖aeval U (pRep A) - aeval V (pRep A)‖ ‖aeval U (qRep A) - aeval V (qRep A)‖ ≤
      polyBound t * ‖U - V‖ := by
  have hboth := costs_le_bound ht A
  have nonneg (p : ℂ[X]) : 0 ≤ coefficientCost p := Finset.sum_nonneg fun j _ => by positivity
  have hp := (le_add_of_nonneg_right (nonneg (qRep A))).trans hboth
  have hq := (le_add_of_nonneg_left (nonneg (pRep A))).trans hboth
  have hnorm (p : ℂ[X]) : ‖aeval U p‖ ≤ coefficientCost p := by
    rw [aeval_support]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro j _
    rw [norm_smul, mul_comm]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    cases j with
    | zero => simpa [ContinuousLinearMap.one_def] using (ContinuousLinearMap.norm_id_le (𝕜 := ℂ)
      (E := E))
    | succ k =>
      have hh := (norm_pow_le' U (Nat.succ_pos k)).trans (pow_le_one₀ (norm_nonneg U) hU)
      exact hh.trans (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k])
  have hdiff (p : ℂ[X]) : ‖aeval U p - aeval V p‖ ≤ coefficientCost p * ‖U - V‖ := by
    rw [aeval_support, aeval_support, ← Finset.sum_sub_distrib, coefficientCost, Finset.sum_mul]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro j _
    rw [← smul_sub, norm_smul]
    calc
      _ ≤ ‖p.coeff j‖ * (j * ‖U - V‖) := mul_le_mul_of_nonneg_left (power_estimate U V hU hV j)
        (norm_nonneg _)
      _ ≤ _ := by nlinarith [mul_nonneg (norm_nonneg (p.coeff j)) (norm_nonneg (U - V))]
  exact ⟨le_max_left _ _, (hnorm _).trans hp, max_le
    ((hdiff _).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _)))
    ((hdiff _).trans (mul_le_mul_of_nonneg_right hq (norm_nonneg _)))⟩

end PositiveInvariantSubspace
