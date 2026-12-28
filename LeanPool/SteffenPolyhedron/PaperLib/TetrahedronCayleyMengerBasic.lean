/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
/- Copied from PaperLib, https://github.com/google-deepmind/formal-papers, tag v4.36.0,
commit 73c76b4ba5589d4214cc55baeacc7d3984d29c86:
  `PaperLib/Geometry/Euclidean/TetrahedronCayleyMenger/Basic.lean`.
Modified for Lean Pool: module paths. -/
module

public import LeanPool.SteffenPolyhedron.PaperLib.SimplexChart
public import LeanPool.SteffenPolyhedron.PaperLib.CofactorMinor
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Geometry.Euclidean.Volume.Def

import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Cayley–Menger Matrix, Determinants, and Tetrahedral Cofactors

Bordered Cayley–Menger matrix `Affine.Simplex.cayleyMengerMatrix`, determinant
`Affine.Simplex.cayleyMengerDet`, exact relation to the edge-vector Gram determinant and squared
simplex volume in general dimension `n` (with specializations `n = 1, 2, 3`), and for tetrahedra
the `4 × 4` face minors, cofactors, face-area identity, and Jacobi–Wirth–Dreiding cofactor identity.

## Main declarations

- `Affine.Simplex.cayleyMengerMatrix`, `Affine.Simplex.cayleyMengerDet`,
  `Affine.Simplex.cayleyMengerDet_eq_gram`,
  `Affine.Simplex.det_gram_eq_factorial_mul_volume_sq`,
  `Affine.Simplex.cayleyMengerDet_eq_volume_sq`, `Affine.Simplex.cayleyMengerDet_one`,
  `Affine.Simplex.cayleyMengerDet_two`, `Affine.Simplex.cayleyMengerDet_three`.
- `Affine.Simplex.cayleyMengerSubmatrix`, `Affine.Simplex.cayleyMengerFaceMinor`,
  `Affine.Simplex.cayleyMengerCofactor`,
  `Affine.Simplex.cayleyMengerFaceMinor_eq_neg_sixteen_mul_volume_sq`,
  `Affine.Simplex.cayleyMengerFaceMinor_mul_eq_cofactor_sq_add`.
-/

@[expose] public section

open scoped Matrix RealInnerProductSpace

namespace Affine.Simplex

/-! ### 1. Cayley–Menger matrix, determinant, and simplex volume formulas -/

section CayleyMengerBasic

variable {V P : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
variable {V₂ P₂ : Type*}
variable [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] [MetricSpace P₂] [NormedAddTorsor V₂ P₂]

/-- The bordered `(n + 2) × (n + 2)` Cayley–Menger matrix of an `n`-simplex `s`, with squared
inter-vertex distances `dist (s.points i) (s.points j) ^ 2` on the leading `(n + 1) × (n + 1)`
block, `1` along the bordering row and column, and `0` in the bottom-right corner. -/
noncomputable def cayleyMengerMatrix {n : ℕ} (s : Affine.Simplex ℝ P n) :
    Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
  Matrix.of fun i j ↦
    Fin.lastCases
      (Fin.lastCases 0 (fun _ ↦ 1) j)
      (fun i' ↦ Fin.lastCases 1 (fun j' ↦ dist (s.points i') (s.points j') ^ 2) j)
      i

/-- Definitional unfolding of `Affine.Simplex.cayleyMengerMatrix`. -/
theorem cayleyMengerMatrix_def {n : ℕ} (s : Affine.Simplex ℝ P n) :
    s.cayleyMengerMatrix =
      Matrix.of fun i j ↦
        Fin.lastCases
          (Fin.lastCases 0 (fun _ ↦ 1) j)
          (fun i' ↦ Fin.lastCases 1 (fun j' ↦ dist (s.points i') (s.points j') ^ 2) j)
          i := rfl

@[simp, grind =]
theorem cayleyMengerMatrix_castSucc_castSucc {n : ℕ} (s : Affine.Simplex ℝ P n)
    (i j : Fin (n + 1)) :
    s.cayleyMengerMatrix i.castSucc j.castSucc = dist (s.points i) (s.points j) ^ 2 := by
  simp [cayleyMengerMatrix]

@[simp, grind =]
theorem cayleyMengerMatrix_castSucc_last {n : ℕ} (s : Affine.Simplex ℝ P n) (i : Fin (n + 1)) :
    s.cayleyMengerMatrix i.castSucc (Fin.last (n + 1)) = 1 := by
  simp [cayleyMengerMatrix]

@[simp, grind =]
theorem cayleyMengerMatrix_last_castSucc {n : ℕ} (s : Affine.Simplex ℝ P n) (j : Fin (n + 1)) :
    s.cayleyMengerMatrix (Fin.last (n + 1)) j.castSucc = 1 := by
  simp [cayleyMengerMatrix]

@[simp, grind =]
theorem cayleyMengerMatrix_last_last {n : ℕ} (s : Affine.Simplex ℝ P n) :
    s.cayleyMengerMatrix (Fin.last (n + 1)) (Fin.last (n + 1)) = 0 := by
  simp [cayleyMengerMatrix]

/-- The diagonal vertex entries of the Cayley–Menger matrix vanish. -/
@[grind =]
theorem cayleyMengerMatrix_castSucc_self {n : ℕ} (s : Affine.Simplex ℝ P n) (i : Fin (n + 1)) :
    s.cayleyMengerMatrix i.castSucc i.castSucc = 0 := by
  simp

/-- The Cayley–Menger matrix of any simplex is symmetric. -/
theorem isSymm_cayleyMengerMatrix {n : ℕ} (s : Affine.Simplex ℝ P n) :
    s.cayleyMengerMatrix.IsSymm := by
  ext i j
  rw [Matrix.transpose_apply]
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · simp
  · simp
  · simp
  · simp [dist_comm]

/-- Affine isometries preserve the Cayley–Menger matrix. -/
@[simp]
theorem cayleyMengerMatrix_map {n : ℕ} (s : Affine.Simplex ℝ P n) (f : P →ᵃⁱ[ℝ] P₂) :
    (s.map f.toAffineMap f.injective).cayleyMengerMatrix = s.cayleyMengerMatrix := by
  ext i j
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · simp
  · simp
  · simp
  · simp [f.dist_map]

/-- Lift an equivalence on vertex indices `Fin (n + 1) ≃ Fin (m + 1)` to an equivalence on
Cayley–Menger matrix indices `Fin (n + 2) ≃ Fin (m + 2)` fixing the bordering last index. -/
def cayleyMengerReindexEquiv {m n : ℕ} (e : Fin (n + 1) ≃ Fin (m + 1)) :
    Fin (n + 2) ≃ Fin (m + 2) where
  toFun := Fin.lastCases (Fin.last (m + 1)) (fun i ↦ (e i).castSucc)
  invFun := Fin.lastCases (Fin.last (n + 1)) (fun i ↦ (e.symm i).castSucc)
  left_inv i := by
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> simp
  right_inv i := by
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> simp

/-- Definitional unfolding of `Affine.Simplex.cayleyMengerReindexEquiv`. -/
theorem cayleyMengerReindexEquiv_def {m n : ℕ} (e : Fin (n + 1) ≃ Fin (m + 1)) :
    (cayleyMengerReindexEquiv e : Fin (n + 2) → Fin (m + 2)) =
      Fin.lastCases (Fin.last (m + 1)) (fun i ↦ (e i).castSucc) := rfl

@[simp, grind =]
theorem cayleyMengerReindexEquiv_castSucc {m n : ℕ} (e : Fin (n + 1) ≃ Fin (m + 1))
    (i : Fin (n + 1)) :
    cayleyMengerReindexEquiv e i.castSucc = (e i).castSucc := by
  simp [cayleyMengerReindexEquiv]

@[simp, grind =]
theorem cayleyMengerReindexEquiv_last {m n : ℕ} (e : Fin (n + 1) ≃ Fin (m + 1)) :
    cayleyMengerReindexEquiv e (Fin.last (n + 1)) = Fin.last (m + 1) := by
  simp [cayleyMengerReindexEquiv]

/-- Reindexing the vertices of a simplex permutes the vertex rows and columns of its
Cayley–Menger matrix while fixing the bordering row and column. -/
theorem cayleyMengerMatrix_reindex {m n : ℕ} (s : Affine.Simplex ℝ P n)
    (e : Fin (n + 1) ≃ Fin (m + 1)) :
    (s.reindex e).cayleyMengerMatrix =
      s.cayleyMengerMatrix.submatrix (cayleyMengerReindexEquiv e.symm)
        (cayleyMengerReindexEquiv e.symm) := by
  ext i j
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;> simp

/-- The Cayley–Menger determinant of an `n`-simplex `s`. -/
noncomputable def cayleyMengerDet {n : ℕ} (s : Affine.Simplex ℝ P n) : ℝ :=
  s.cayleyMengerMatrix.det

/-- Definitional unfolding of `Affine.Simplex.cayleyMengerDet`. -/
theorem cayleyMengerDet_def {n : ℕ} (s : Affine.Simplex ℝ P n) :
    s.cayleyMengerDet = s.cayleyMengerMatrix.det := rfl

/-- Affine isometries preserve the Cayley–Menger determinant. -/
@[simp]
theorem cayleyMengerDet_map {n : ℕ} (s : Affine.Simplex ℝ P n) (f : P →ᵃⁱ[ℝ] P₂) :
    (s.map f.toAffineMap f.injective).cayleyMengerDet = s.cayleyMengerDet := by
  rw [cayleyMengerDet_def, cayleyMengerDet_def, cayleyMengerMatrix_map]

/-- Reindexing the vertices of a simplex preserves its Cayley–Menger determinant. -/
@[simp]
theorem cayleyMengerDet_reindex {m n : ℕ} (s : Affine.Simplex ℝ P n)
    (e : Fin (n + 1) ≃ Fin (m + 1)) :
    (s.reindex e).cayleyMengerDet = s.cayleyMengerDet := by
  rw [cayleyMengerDet_def, cayleyMengerDet_def, cayleyMengerMatrix_reindex,
    Matrix.det_submatrix_equiv_self]

/-- Equivalence splitting `Fin (n + 2)` into the two boundary indices `{0, last}` and the `n`
interior vertex indices `{1, ..., n}`. -/
private def splitBoundaryEquiv (n : ℕ) : Fin 2 ⊕ Fin n ≃ Fin (n + 2) where
  toFun
    | Sum.inl 0 => 0
    | Sum.inl 1 => Fin.last (n + 1)
    | Sum.inr i => i.succ.castSucc
  invFun :=
    Fin.lastCases (Sum.inl 1) (Fin.cases (Sum.inl 0) (fun i ↦ Sum.inr i))
  left_inv x := by
    rcases x with a | i
    · fin_cases a
      · change Fin.lastCases (Sum.inl 1) (Fin.cases (Sum.inl 0) Sum.inr)
          (Fin.castSucc (0 : Fin (n + 1))) = Sum.inl 0
        rw [Fin.lastCases_castSucc, Fin.cases_zero]
      · simp
    · dsimp only
      rw [Fin.lastCases_castSucc, Fin.cases_succ]
  right_inv x := by
    refine Fin.lastCases ?_ (fun i ↦ ?_) x
    · simp
    · refine Fin.cases ?_ (fun j ↦ ?_) i
      · dsimp only
        rw [Fin.lastCases_castSucc, Fin.cases_zero]
        exact Fin.castSucc_zero.symm
      · dsimp only
        rw [Fin.lastCases_castSucc, Fin.cases_succ]

private def cmCongruenceL1 (n : ℕ) : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
  Matrix.of fun i j ↦
    (if i = j then 1 else 0) -
      Fin.lastCases 0 (Fin.cases 0 (fun _ ↦ if j = 0 then 1 else 0)) i

private def cmCongruenceL2 (n : ℕ) (r : Fin n → ℝ) : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
  Matrix.of fun i j ↦
    (if i = j then 1 else 0) -
      Fin.lastCases 0
        (Fin.cases 0 (fun k ↦ if j = Fin.last (n + 1) then r k else 0)) i

private def cmCongruenceLeft (n : ℕ) (r : Fin n → ℝ) : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
  cmCongruenceL2 n r * cmCongruenceL1 n

private lemma det_cmCongruenceLeft (n : ℕ) (r : Fin n → ℝ) :
    (cmCongruenceLeft n r).det = 1 := by
  have hL₁_tri : (cmCongruenceL1 n).IsLowerTriangular := by
    intro i j hij
    have hlt : i < j := hij
    have hne : i ≠ j := ne_of_lt hlt
    have hj0 : j ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le i) hlt)
    simp only [cmCongruenceL1, Matrix.of_apply, hne, ↓reduceIte, zero_sub, neg_eq_zero, hj0]
    refine Fin.lastCases ?_ (fun i' ↦ Fin.cases ?_ (fun _ ↦ ?_) i') i <;>
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc, Fin.cases_zero, Fin.cases_succ]
  have hL₁_det : (cmCongruenceL1 n).det = 1 := by
    rw [Matrix.det_of_isLowerTriangular (cmCongruenceL1 n) hL₁_tri]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    simp only [cmCongruenceL1, Matrix.of_apply, ↓reduceIte]
    refine Fin.lastCases ?_ (fun i' ↦ Fin.cases ?_ (fun k ↦ ?_) i') i
    · simp only [Fin.lastCases_last, sub_zero]
    · simp only [Fin.lastCases_castSucc, Fin.cases_zero, sub_zero]
    · have hne : k.succ.castSucc ≠ (0 : Fin (n + 2)) := by simp [Fin.ext_iff]
      simp only [Fin.lastCases_castSucc, Fin.cases_succ, hne, ↓reduceIte, sub_zero]
  have hL₂_tri : (cmCongruenceL2 n r).IsUpperTriangular := by
    intro i j hij
    have hlt : j < i := hij
    have hne : i ≠ j := ne_of_gt hlt
    have hjlast : j ≠ Fin.last (n + 1) := ne_of_lt (lt_of_lt_of_le hlt (Fin.le_last i))
    simp only [cmCongruenceL2, Matrix.of_apply, hne, ↓reduceIte, zero_sub, neg_eq_zero, hjlast]
    refine Fin.lastCases ?_ (fun i' ↦ Fin.cases ?_ (fun _ ↦ ?_) i') i <;>
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc, Fin.cases_zero, Fin.cases_succ]
  have hL₂_det : (cmCongruenceL2 n r).det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hL₂_tri]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    simp only [cmCongruenceL2, Matrix.of_apply, ↓reduceIte]
    refine Fin.lastCases ?_ (fun i' ↦ Fin.cases ?_ (fun k ↦ ?_) i') i
    · simp only [Fin.lastCases_last, sub_zero]
    · simp only [Fin.lastCases_castSucc, Fin.cases_zero, sub_zero]
    · have hne : k.succ.castSucc ≠ Fin.last (n + 1) := by simp [Fin.ext_iff]; omega
      simp only [Fin.lastCases_castSucc, Fin.cases_succ, hne, ↓reduceIte, sub_zero]
  simp [cmCongruenceLeft, hL₂_det, hL₁_det]

private lemma cmCongruenceLeft_row_mul (n : ℕ) (r : Fin n → ℝ) (w : Fin (n + 2) → ℝ) :
    (∑ b, cmCongruenceLeft n r 0 b * w b = w 0) ∧
    (∑ b, cmCongruenceLeft n r (Fin.last (n + 1)) b * w b = w (Fin.last (n + 1))) ∧
    (∀ k : Fin n, ∑ b, cmCongruenceLeft n r k.succ.castSucc b * w b =
      w k.succ.castSucc - w 0 - r k * w (Fin.last (n + 1))) := by
  have hL₁_zero (j : Fin (n + 2)) : cmCongruenceL1 n 0 j = if j = 0 then 1 else 0 := by
    have h0 : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
    rw [h0]
    simp only [cmCongruenceL1, Matrix.of_apply, Fin.lastCases_castSucc, Fin.cases_zero, sub_zero]
    simp only [Fin.castSucc_zero, eq_comm (a := (0 : Fin (n + 2)))]
    rfl
  have hL₂_zero (j : Fin (n + 2)) : cmCongruenceL2 n r 0 j = if j = 0 then 1 else 0 := by
    have h0 : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
    rw [h0]
    simp only [cmCongruenceL2, Matrix.of_apply, Fin.lastCases_castSucc, Fin.cases_zero, sub_zero]
    simp only [Fin.castSucc_zero, eq_comm (a := (0 : Fin (n + 2)))]
    rfl
  have hL₁_last (j : Fin (n + 2)) :
      cmCongruenceL1 n (Fin.last (n + 1)) j = if j = Fin.last (n + 1) then 1 else 0 := by
    simp only [cmCongruenceL1, Matrix.of_apply, Fin.lastCases_last, sub_zero,
      eq_comm (a := Fin.last (n + 1))]
  have hL₂_last (j : Fin (n + 2)) :
      cmCongruenceL2 n r (Fin.last (n + 1)) j = if j = Fin.last (n + 1) then 1 else 0 := by
    simp only [cmCongruenceL2, Matrix.of_apply, Fin.lastCases_last, sub_zero,
      eq_comm (a := Fin.last (n + 1))]
  have hL_zero : ∀ j, cmCongruenceLeft n r 0 j = if j = 0 then 1 else 0 := by
    intro j
    rw [cmCongruenceLeft, Matrix.mul_apply, Finset.sum_eq_single (0 : Fin (n + 2))]
    · rw [hL₂_zero, hL₁_zero]; simp
    · intro b _ hb
      rw [hL₂_zero, ite_eq_right_iff.mpr (fun h ↦ absurd h hb), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hL_last : ∀ j,
      cmCongruenceLeft n r (Fin.last (n + 1)) j = if j = Fin.last (n + 1) then 1 else 0 := by
    intro j
    rw [cmCongruenceLeft, Matrix.mul_apply, Finset.sum_eq_single (Fin.last (n + 1))]
    · rw [hL₂_last, hL₁_last]; simp
    · intro b _ hb
      rw [hL₂_last, ite_eq_right_iff.mpr (fun h ↦ absurd h hb), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hL_succ (k : Fin n) (j : Fin (n + 2)) :
      cmCongruenceLeft n r k.succ.castSucc j =
        (if j = k.succ.castSucc then 1 else 0) -
          (if j = 0 then 1 else 0) -
          (if j = Fin.last (n + 1) then r k else 0) := by
    rw [cmCongruenceLeft, Matrix.mul_apply]
    have hL₂_k (b : Fin (n + 2)) :
        cmCongruenceL2 n r k.succ.castSucc b =
          (if k.succ.castSucc = b then 1 else 0) -
            (if b = Fin.last (n + 1) then r k else 0) := by
      simp only [cmCongruenceL2, Matrix.of_apply, Fin.lastCases_castSucc, Fin.cases_succ]
    simp_rw [hL₂_k, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq, Finset.sum_ite_eq', hL₁_last]
    have hL₁_k :
        cmCongruenceL1 n k.succ.castSucc j =
          (if j = k.succ.castSucc then 1 else 0) - (if j = 0 then 1 else 0) := by
      simp only [cmCongruenceL1, Matrix.of_apply, Fin.lastCases_castSucc, Fin.cases_succ,
        eq_comm (a := k.succ.castSucc)]
    rw [hL₁_k]
    simp only [Finset.mem_univ, ↓reduceIte]
    split_ifs <;> ring
  refine ⟨?_, ?_, fun k ↦ ?_⟩
  · simp [hL_zero]
  · simp [hL_last]
  · simp_rw [hL_succ, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
    simp [Finset.sum_ite_eq']

/-- **Cayley–Menger–Gram identity.** For any `n`-simplex `s`, the Cayley–Menger determinant
equals `(-1)^(n + 1) * 2^n` times the Gram determinant of the edge vectors
`s.points i.succ -ᵥ s.points 0`. -/
theorem cayleyMengerDet_eq_gram {n : ℕ} (s : Affine.Simplex ℝ P n) :
    s.cayleyMengerDet =
      (-1 : ℝ) ^ (n + 1) * 2 ^ n *
        (Matrix.gram ℝ (fun i : Fin n ↦ s.points i.succ -ᵥ s.points 0)).det := by
  let v : Fin n → V := fun i ↦ s.points i.succ -ᵥ s.points 0
  let r : Fin n → ℝ := fun i ↦ ‖v i‖ ^ 2
  let L : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ := cmCongruenceLeft n r
  have hL_det : L.det = 1 := det_cmCongruenceLeft n r
  have hL_row_mul := cmCongruenceLeft_row_mul n r
  let M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ := L * s.cayleyMengerMatrix * Lᵀ
  have hM_det : M.det = s.cayleyMengerDet := by
    rw [cayleyMengerDet_def]
    simp [M, Matrix.det_mul, Matrix.det_transpose, hL_det]
  have hLC_zero (j : Fin (n + 2)) :
      (L * s.cayleyMengerMatrix) 0 j = s.cayleyMengerMatrix 0 j := by
    simpa [Matrix.mul_apply] using (hL_row_mul (fun b ↦ s.cayleyMengerMatrix b j)).1
  have hLC_last (j : Fin (n + 2)) :
      (L * s.cayleyMengerMatrix) (Fin.last (n + 1)) j =
        s.cayleyMengerMatrix (Fin.last (n + 1)) j := by
    simpa [Matrix.mul_apply] using (hL_row_mul (fun b ↦ s.cayleyMengerMatrix b j)).2.1
  have hLC_succ (k : Fin n) (j : Fin (n + 2)) :
      (L * s.cayleyMengerMatrix) k.succ.castSucc j =
        s.cayleyMengerMatrix k.succ.castSucc j - s.cayleyMengerMatrix 0 j -
          r k * s.cayleyMengerMatrix (Fin.last (n + 1)) j := by
    simpa [Matrix.mul_apply] using (hL_row_mul (fun b ↦ s.cayleyMengerMatrix b j)).2.2 k
  have hM_apply (a b : Fin (n + 2)) :
      M a b = ∑ p, L b p * (L * s.cayleyMengerMatrix) a p := by
    simp only [M, Matrix.mul_apply, Matrix.transpose_apply, mul_comm]
  have hdist0 (i : Fin n) :
      s.cayleyMengerMatrix (0 : Fin (n + 1)).castSucc i.succ.castSucc = r i := by
    rw [cayleyMengerMatrix_castSucc_castSucc, dist_comm, dist_eq_norm_vsub V]
  have hdist0' (i : Fin n) :
      s.cayleyMengerMatrix i.succ.castSucc (0 : Fin (n + 1)).castSucc = r i := by
    rw [cayleyMengerMatrix_castSucc_castSucc, dist_eq_norm_vsub V]
  have hdist_ij (i j : Fin n) :
      s.cayleyMengerMatrix i.succ.castSucc j.succ.castSucc =
        r i + r j - 2 * ⟪v i, v j⟫ := by
    rw [cayleyMengerMatrix_castSucc_castSucc, dist_eq_norm_vsub V]
    have hsub : s.points i.succ -ᵥ s.points j.succ = v i - v j := by simp [v]
    rw [hsub, norm_sub_sq_real]
    dsimp [r]
    ring
  have hsub :
      M.submatrix (splitBoundaryEquiv n) (splitBoundaryEquiv n) =
        Matrix.fromBlocks (Matrix.of ![![0, 1], ![1, 0]]) 0 0
          ((-2 : ℝ) • Matrix.gram ℝ v) := by
    ext x y
    rcases x with a | i <;> rcases y with b | j
    · fin_cases a <;> fin_cases b
      · change M 0 0 = 0
        rw [hM_apply, (hL_row_mul _).1, hLC_zero]
        exact s.cayleyMengerMatrix_castSucc_self 0
      · change M 0 (Fin.last (n + 1)) = 1
        rw [hM_apply, (hL_row_mul _).2.1, hLC_zero]
        exact s.cayleyMengerMatrix_castSucc_last 0
      · change M (Fin.last (n + 1)) 0 = 1
        rw [hM_apply, (hL_row_mul _).1, hLC_last]
        exact s.cayleyMengerMatrix_last_castSucc 0
      · change M (Fin.last (n + 1)) (Fin.last (n + 1)) = 0
        rw [hM_apply, (hL_row_mul _).2.1, hLC_last]
        exact s.cayleyMengerMatrix_last_last
    · fin_cases a
      · change M 0 j.succ.castSucc = 0
        rw [hM_apply, (hL_row_mul _).2.2, hLC_zero, hLC_zero, hLC_zero]
        change s.cayleyMengerMatrix (0 : Fin (n + 1)).castSucc j.succ.castSucc -
          s.cayleyMengerMatrix (0 : Fin (n + 1)).castSucc (0 : Fin (n + 1)).castSucc -
          r j * s.cayleyMengerMatrix (0 : Fin (n + 1)).castSucc (Fin.last (n + 1)) = 0
        rw [hdist0, cayleyMengerMatrix_castSucc_self, cayleyMengerMatrix_castSucc_last]
        ring
      · change M (Fin.last (n + 1)) j.succ.castSucc = 0
        rw [hM_apply, (hL_row_mul _).2.2, hLC_last, hLC_last, hLC_last]
        change s.cayleyMengerMatrix (Fin.last (n + 1)) j.succ.castSucc -
          s.cayleyMengerMatrix (Fin.last (n + 1)) (0 : Fin (n + 1)).castSucc -
          r j * s.cayleyMengerMatrix (Fin.last (n + 1)) (Fin.last (n + 1)) = 0
        rw [cayleyMengerMatrix_last_castSucc, cayleyMengerMatrix_last_castSucc,
          cayleyMengerMatrix_last_last]
        ring
    · fin_cases b
      · change M i.succ.castSucc 0 = 0
        rw [hM_apply, (hL_row_mul _).1, hLC_succ]
        change s.cayleyMengerMatrix i.succ.castSucc (0 : Fin (n + 1)).castSucc -
          s.cayleyMengerMatrix (0 : Fin (n + 1)).castSucc (0 : Fin (n + 1)).castSucc -
          r i * s.cayleyMengerMatrix (Fin.last (n + 1)) (0 : Fin (n + 1)).castSucc = 0
        rw [hdist0', cayleyMengerMatrix_castSucc_self, cayleyMengerMatrix_last_castSucc]
        ring
      · change M i.succ.castSucc (Fin.last (n + 1)) = 0
        rw [hM_apply, (hL_row_mul _).2.1, hLC_succ]
        change s.cayleyMengerMatrix i.succ.castSucc (Fin.last (n + 1)) -
          s.cayleyMengerMatrix (0 : Fin (n + 1)).castSucc (Fin.last (n + 1)) -
          r i * s.cayleyMengerMatrix (Fin.last (n + 1)) (Fin.last (n + 1)) = 0
        rw [cayleyMengerMatrix_castSucc_last, cayleyMengerMatrix_castSucc_last,
          cayleyMengerMatrix_last_last]
        ring
    · change M i.succ.castSucc j.succ.castSucc = (-2 : ℝ) * ⟪v i, v j⟫
      rw [hM_apply, (hL_row_mul _).2.2, hLC_succ, hLC_succ, hLC_succ]
      change (s.cayleyMengerMatrix i.succ.castSucc j.succ.castSucc -
          s.cayleyMengerMatrix (0 : Fin (n + 1)).castSucc j.succ.castSucc -
          r i * s.cayleyMengerMatrix (Fin.last (n + 1)) j.succ.castSucc) -
        (s.cayleyMengerMatrix i.succ.castSucc (0 : Fin (n + 1)).castSucc -
          s.cayleyMengerMatrix (0 : Fin (n + 1)).castSucc (0 : Fin (n + 1)).castSucc -
          r i * s.cayleyMengerMatrix (Fin.last (n + 1)) (0 : Fin (n + 1)).castSucc) -
        r j * (s.cayleyMengerMatrix i.succ.castSucc (Fin.last (n + 1)) -
          s.cayleyMengerMatrix (0 : Fin (n + 1)).castSucc (Fin.last (n + 1)) -
          r i * s.cayleyMengerMatrix (Fin.last (n + 1)) (Fin.last (n + 1))) =
        (-2 : ℝ) * ⟪v i, v j⟫
      rw [hdist_ij, hdist0, hdist0', cayleyMengerMatrix_castSucc_self,
        cayleyMengerMatrix_castSucc_last, cayleyMengerMatrix_castSucc_last,
        cayleyMengerMatrix_last_castSucc, cayleyMengerMatrix_last_castSucc,
        cayleyMengerMatrix_last_last]
      ring
  have hdet_sub : M.det = (M.submatrix (splitBoundaryEquiv n) (splitBoundaryEquiv n)).det :=
    (Matrix.det_submatrix_equiv_self (splitBoundaryEquiv n) M).symm
  rw [← hM_det, hdet_sub, hsub, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fin_two,
    Matrix.det_smul, Fintype.card_fin]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    zero_mul, one_mul, zero_sub]
  have hpow : (-1 : ℝ) * (-2 : ℝ) ^ n = (-1 : ℝ) ^ (n + 1) * 2 ^ n := by
    rw [show (-2 : ℝ) = (-1 : ℝ) * 2 by ring, mul_pow, pow_succ']
    ring
  rw [← mul_assoc, hpow]

/-- The edge vectors `s.points i.succ -ᵥ s.points 0` of a simplex span
`vectorSpan ℝ (Set.range s.points)`. -/
theorem span_edgeVecs_eq_vectorSpan {n : ℕ} (s : Affine.Simplex ℝ P n) :
    Submodule.span ℝ (Set.range (fun i : Fin n ↦ s.points i.succ -ᵥ s.points 0)) =
      vectorSpan ℝ (Set.range s.points) := by
  rw [vectorSpan_range_eq_span_range_vsub_right ℝ s.points 0]
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨i.succ, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    refine Fin.cases ?_ (fun i ↦ Submodule.subset_span ⟨i, rfl⟩) j
    simp

/-- **Gram–volume identity.** For any `n`-simplex `s`, the Gram determinant of the edge vectors
`s.points i.succ -ᵥ s.points 0` equals `(n! * s.volume) ^ 2`. -/
theorem det_gram_eq_factorial_mul_volume_sq {n : ℕ} (s : Affine.Simplex ℝ P n) :
    (Matrix.gram ℝ (fun i : Fin n ↦ s.points i.succ -ᵥ s.points 0)).det =
      ((n.factorial : ℝ) * s.volume) ^ 2 := by
  induction n with
  | zero =>
    simp [Matrix.det_isEmpty]
  | succ n ih =>
    let f : Affine.Simplex ℝ P n := s.faceOpposite (Fin.last (n + 1))
    let v : Fin (n + 1) → V := fun i ↦ s.points i.succ -ᵥ s.points 0
    have hf_pts (k : Fin (n + 1)) : f.points k = s.points k.castSucc := by
      simp [f, Affine.Simplex.faceOpposite_point_eq_point_succAbove, Fin.succAbove_last]
    have hv_cast (i : Fin n) : v i.castSucc = f.points i.succ -ᵥ f.points 0 := by
      simp [v, hf_pts]
    let p_foot : P := s.altitudeFoot (Fin.last (n + 1))
    let hvec : V := s.points (Fin.last (n + 1)) -ᵥ p_foot
    let w : V := p_foot -ᵥ f.points 0
    have hw_mem : w ∈ Submodule.span ℝ (Set.range (fun i : Fin n ↦ v i.castSucc)) := by
      have hspan : Submodule.span ℝ (Set.range (fun i : Fin n ↦ v i.castSucc)) =
          vectorSpan ℝ (Set.range f.points) := by
        simpa [hv_cast] using span_edgeVecs_eq_vectorSpan f
      rw [hspan, ← direction_affineSpan]
      exact AffineSubspace.vsub_mem_direction
        (s.altitudeFoot_mem_affineSpan_faceOpposite (Fin.last (n + 1)))
        (subset_affineSpan ℝ _ ⟨0, rfl⟩)
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hw_mem
    have hv_last : v (Fin.last n) = ∑ i : Fin n, c i • v i.castSucc + hvec := by
      rw [hc]
      simp [v, w, hvec, hf_pts, add_comm]
    have hh_orth (i : Fin n) : ⟪hvec, v i.castSucc⟫ = 0 := by
      have horth : hvec ∈ (affineSpan ℝ (Set.range f.points)).directionᗮ :=
        EuclideanGeometry.vsub_orthogonalProjection_mem_direction_orthogonal _ _
      have hvi_mem : v i.castSucc ∈ (affineSpan ℝ (Set.range f.points)).direction := by
        rw [direction_affineSpan, hv_cast]
        exact vsub_mem_vectorSpan ℝ ⟨i.succ, rfl⟩ ⟨0, rfl⟩
      exact Submodule.inner_left_of_mem_orthogonal hvi_mem horth
    let U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
      Matrix.of fun i j ↦
        (if i = j then 1 else 0) -
          Fin.lastCases (Fin.lastCases 0 c j) (fun _ ↦ 0) i
    have hU_tri : U.IsLowerTriangular := by
      intro i j hij
      have hlt : i < j := hij
      have hne : i ≠ j := ne_of_lt hlt
      simp only [U, Matrix.of_apply, hne, ↓reduceIte, zero_sub, neg_eq_zero]
      revert hlt
      refine Fin.lastCases ?_ (fun _ _ ↦ by simp only [Fin.lastCases_castSucc]) i
      intro hlt
      exact absurd hlt (not_lt.mpr (Fin.le_last j))
    have hU_det : U.det = 1 := by
      rw [Matrix.det_of_isLowerTriangular U hU_tri]
      refine Finset.prod_eq_one fun i _ ↦ ?_
      simp only [U, Matrix.of_apply, ↓reduceIte]
      refine Fin.lastCases (by simp only [Fin.lastCases_last, sub_zero])
        (fun _ ↦ by simp only [Fin.lastCases_castSucc, sub_zero]) i
    have hU_mul (u : Fin (n + 1) → ℝ) :
        (∀ i : Fin n, ∑ k, U i.castSucc k * u k = u i.castSucc) ∧
        (∑ k, U (Fin.last n) k * u k = u (Fin.last n) - ∑ i : Fin n, c i * u i.castSucc) := by
      refine ⟨fun i ↦ ?_, ?_⟩
      · simp [U]
      · rw [Fin.sum_univ_castSucc]
        simp only [U, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc, ↓reduceIte,
          sub_zero, one_mul, (Fin.castSucc_ne_last _).symm, zero_sub, neg_mul,
          Finset.sum_neg_distrib]
        ring
    let G := Matrix.gram ℝ v
    let M := U * G * Uᵀ
    have hM_det : M.det = G.det := by
      simp [M, Matrix.det_mul, Matrix.det_transpose, hU_det]
    have hUG_cast (i : Fin n) (k : Fin (n + 1)) : (U * G) i.castSucc k = G i.castSucc k := by
      simpa [Matrix.mul_apply] using (hU_mul (fun r ↦ G r k)).1 i
    have hUG_last (k : Fin (n + 1)) :
        (U * G) (Fin.last n) k = ⟪hvec, v k⟫ := by
      have h1 : (U * G) (Fin.last n) k =
          G (Fin.last n) k - ∑ i : Fin n, c i * G i.castSucc k := by
        simpa [Matrix.mul_apply] using (hU_mul (fun r ↦ G r k)).2
      rw [h1]
      simp only [G, Matrix.gram_apply, hv_last, inner_add_left, sum_inner, real_inner_smul_left]
      ring
    have hM_apply (a b : Fin (n + 1)) : M a b = ∑ k, U b k * (U * G) a k := by
      simp only [M, Matrix.mul_apply, Matrix.transpose_apply, mul_comm]
    let e : Fin n ⊕ Fin 1 ≃ Fin (n + 1) :=
      { toFun := Sum.elim Fin.castSucc (fun _ ↦ Fin.last n)
        invFun := Fin.lastCases (Sum.inr 0) Sum.inl
        left_inv := fun x ↦ by
          rcases x with i | a
          · simp
          · fin_cases a; simp
        right_inv := fun x ↦ by
          refine Fin.lastCases ?_ (fun i ↦ ?_) x <;> simp }
    have hM_sub :
        M.submatrix e e =
          Matrix.fromBlocks (Matrix.gram ℝ (fun i : Fin n ↦ f.points i.succ -ᵥ f.points 0))
            0 0 (Matrix.of fun _ _ ↦ ‖hvec‖ ^ 2) := by
      ext x y
      rcases x with i | a <;> rcases y with j | b
      · change M i.castSucc j.castSucc =
          ⟪f.points i.succ -ᵥ f.points 0, f.points j.succ -ᵥ f.points 0⟫
        rw [hM_apply, (hU_mul _).1, hUG_cast]
        simp only [G, Matrix.gram_apply, hv_cast]
      · fin_cases b
        change M i.castSucc (Fin.last n) = 0
        rw [hM_apply, (hU_mul _).2]
        simp_rw [hUG_cast, G, Matrix.gram_apply, hv_last, inner_add_right, inner_sum,
          real_inner_smul_right]
        rw [real_inner_comm hvec (v i.castSucc), hh_orth]
        ring
      · fin_cases a
        change M (Fin.last n) j.castSucc = 0
        rw [hM_apply, (hU_mul _).1, hUG_last, hh_orth]
      · fin_cases a; fin_cases b
        change M (Fin.last n) (Fin.last n) = ‖hvec‖ ^ 2
        rw [hM_apply, (hU_mul _).2]
        simp_rw [hUG_last, hh_orth, mul_zero, Finset.sum_const_zero, sub_zero, hv_last,
          inner_add_right, inner_sum, real_inner_smul_right, hh_orth, mul_zero,
          Finset.sum_const_zero, zero_add, real_inner_self_eq_norm_sq]
    have hG_det : G.det =
        (Matrix.gram ℝ (fun i : Fin n ↦ f.points i.succ -ᵥ f.points 0)).det * ‖hvec‖ ^ 2 := by
      rw [← hM_det, ← Matrix.det_submatrix_equiv_self e M, hM_sub, Matrix.det_fromBlocks_zero₁₂,
        Matrix.det_unique (Matrix.of fun (_ _ : Fin 1) ↦ ‖hvec‖ ^ 2)]
      simp
    have hh_norm : ‖hvec‖ = s.height (Fin.last (n + 1)) := by
      rw [Affine.Simplex.height, dist_eq_norm_vsub V]
    have hvol : ((n + 1 : ℕ) : ℝ) * s.volume = s.height (Fin.last (n + 1)) * f.volume := by
      have hv := s.volume_eq (Fin.last (n + 1))
      have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      calc
        ((n + 1 : ℕ) : ℝ) * s.volume
            = ((n + 1 : ℕ) : ℝ) *
                (((n + 1 : ℕ) : ℝ)⁻¹ * s.height (Fin.last (n + 1)) * f.volume) := by
              rw [hv]
        _ = s.height (Fin.last (n + 1)) * f.volume := by
              rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]
    rw [hG_det, ih, hh_norm, Nat.factorial_succ, Nat.cast_mul]
    calc
      ((n.factorial : ℝ) * f.volume) ^ 2 * s.height (Fin.last (n + 1)) ^ 2
          = ((n.factorial : ℝ) * (s.height (Fin.last (n + 1)) * f.volume)) ^ 2 := by ring
      _ = ((n.factorial : ℝ) * (((n + 1 : ℕ) : ℝ) * s.volume)) ^ 2 := by rw [← hvol]
      _ = (((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) * s.volume) ^ 2 := by ring

/-- **General Cayley–Menger volume theorem.** For any `n`-simplex `s`,
`s.cayleyMengerDet = (-1)^(n + 1) * 2^n * (n! * s.volume)^2`. -/
theorem cayleyMengerDet_eq_volume_sq {n : ℕ} (s : Affine.Simplex ℝ P n) :
    s.cayleyMengerDet = (-1 : ℝ) ^ (n + 1) * 2 ^ n * ((n.factorial : ℝ) * s.volume) ^ 2 := by
  rw [cayleyMengerDet_eq_gram, det_gram_eq_factorial_mul_volume_sq]

/-- The Cayley–Menger determinant of any nondegenerate simplex is nonzero. -/
theorem cayleyMengerDet_ne_zero {n : ℕ} (s : Affine.Simplex ℝ P n) : s.cayleyMengerDet ≠ 0 := by
  rw [cayleyMengerDet_eq_volume_sq]
  have h1 : (-1 : ℝ) ^ (n + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h2 : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero _ two_ne_zero
  have h3 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h4 : s.volume ≠ 0 := s.volume_pos.ne'
  positivity [h1, h2, h3, h4]

/-- One-dimensional Cayley–Menger formula: for a `1`-simplex `e`,
`e.cayleyMengerDet = 2 * dist (e.points 0) (e.points 1) ^ 2`. -/
theorem cayleyMengerDet_one (e : Affine.Simplex ℝ P 1) :
    e.cayleyMengerDet = 2 * dist (e.points 0) (e.points 1) ^ 2 := by
  rw [cayleyMengerDet_eq_volume_sq, volume_eq_dist]
  norm_num

/-- Two-dimensional Cayley–Menger formula (Heron's identity): for a triangle `t`,
`t.cayleyMengerDet = -16 * t.volume ^ 2`. -/
theorem cayleyMengerDet_two (t : Affine.Simplex ℝ P 2) :
    t.cayleyMengerDet = -16 * t.volume ^ 2 := by
  rw [cayleyMengerDet_eq_volume_sq]
  norm_num [Nat.factorial]
  ring

/-- Three-dimensional Cayley–Menger volume formula: for a tetrahedron `T`,
`T.cayleyMengerDet = 288 * T.volume ^ 2`. -/
theorem cayleyMengerDet_three (T : Affine.Simplex ℝ P 3) :
    T.cayleyMengerDet = 288 * T.volume ^ 2 := by
  rw [cayleyMengerDet_eq_volume_sq]
  norm_num [Nat.factorial]
  ring

/-- The Cayley–Menger determinant of a nondegenerate tetrahedron is strictly positive. -/
theorem cayleyMengerDet_three_pos (T : Affine.Simplex ℝ P 3) : 0 < T.cayleyMengerDet := by
  rw [cayleyMengerDet_three]
  positivity

end CayleyMengerBasic

/-! ### 2. Tetrahedral Cayley–Menger minors, cofactors, and Jacobi's identity -/

section CayleyMengerTetrahedron

variable {V P : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
variable {V₂ P₂ : Type*}
variable [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] [MetricSpace P₂] [NormedAddTorsor V₂ P₂]

/-- The `4 × 4` submatrix of the Cayley–Menger matrix of a tetrahedron `T` obtained by deleting
vertex row `k` and vertex column `l`. -/
noncomputable def cayleyMengerSubmatrix (T : Affine.Simplex ℝ P 3) (k l : Fin 4) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  T.cayleyMengerMatrix.submatrix k.castSucc.succAbove l.castSucc.succAbove

/-- Definitional unfolding of `Affine.Simplex.cayleyMengerSubmatrix`. -/
theorem cayleyMengerSubmatrix_def (T : Affine.Simplex ℝ P 3) (k l : Fin 4) :
    T.cayleyMengerSubmatrix k l =
      T.cayleyMengerMatrix.submatrix k.castSucc.succAbove l.castSucc.succAbove := rfl

@[simp, grind =]
theorem cayleyMengerSubmatrix_apply (T : Affine.Simplex ℝ P 3) (k l a b : Fin 4) :
    T.cayleyMengerSubmatrix k l a b =
      T.cayleyMengerMatrix (k.castSucc.succAbove a) (l.castSucc.succAbove b) := rfl

private lemma castSucc_succAbove_castSucc {n : ℕ} (l : Fin (n + 1)) (i : Fin n) :
    l.castSucc.succAbove i.castSucc = (l.succAbove i).castSucc := by
  by_cases h : i.castSucc < l
  · rw [Fin.succAbove_of_castSucc_lt l i h,
      Fin.succAbove_of_castSucc_lt l.castSucc i.castSucc (by simpa [Fin.lt_def] using h)]
  · have hle : l ≤ i.castSucc := not_lt.mp h
    rw [Fin.succAbove_of_le_castSucc l i hle,
      Fin.succAbove_of_le_castSucc l.castSucc i.castSucc (by simpa [Fin.le_def] using hle)]
    rfl

private lemma castSucc_succAbove_last {n : ℕ} (l : Fin (n + 1)) :
    l.castSucc.succAbove (Fin.last n) = Fin.last (n + 1) := by
  rw [Fin.succAbove_of_le_castSucc]
  · ext; simp
  · simp [Fin.le_def]
    omega

/-- Deleting vertex row and column `l` from the Cayley–Menger matrix of a tetrahedron produces
the Cayley–Menger matrix of the triangular face opposite vertex `l`. -/
theorem cayleyMengerSubmatrix_self_eq_faceOpposite (T : Affine.Simplex ℝ P 3) (l : Fin 4) :
    T.cayleyMengerSubmatrix l l = (T.faceOpposite l).cayleyMengerMatrix := by
  ext a b
  refine Fin.lastCases ?_ (fun a' ↦ ?_) a <;> refine Fin.lastCases ?_ (fun b' ↦ ?_) b
  · simp only [cayleyMengerSubmatrix_apply, castSucc_succAbove_last, cayleyMengerMatrix_last_last]
  · simp only [cayleyMengerSubmatrix_apply, castSucc_succAbove_last, castSucc_succAbove_castSucc,
      cayleyMengerMatrix_last_castSucc]
  · simp only [cayleyMengerSubmatrix_apply, castSucc_succAbove_last, castSucc_succAbove_castSucc,
      cayleyMengerMatrix_castSucc_last]
  · simp only [cayleyMengerSubmatrix_apply, castSucc_succAbove_castSucc,
      cayleyMengerMatrix_castSucc_castSucc, Affine.Simplex.faceOpposite_point_eq_point_succAbove,
      Fin.cast_refl, id_eq]

/-- The `4 × 4` principal Cayley–Menger face minor `D_l = det C_{[l]}(T)` associated with the
face opposite vertex `l` of a tetrahedron `T`. -/
noncomputable def cayleyMengerFaceMinor (T : Affine.Simplex ℝ P 3) (l : Fin 4) : ℝ :=
  (T.cayleyMengerSubmatrix l l).det

/-- Definitional unfolding of `Affine.Simplex.cayleyMengerFaceMinor`. -/
theorem cayleyMengerFaceMinor_def (T : Affine.Simplex ℝ P 3) (l : Fin 4) :
    T.cayleyMengerFaceMinor l = (T.cayleyMengerSubmatrix l l).det := rfl

/-- The face minor `T.cayleyMengerFaceMinor l` equals the Cayley–Menger determinant of the
opposite triangular face `T.faceOpposite l`. -/
theorem cayleyMengerFaceMinor_eq_faceOpposite_det (T : Affine.Simplex ℝ P 3) (l : Fin 4) :
    T.cayleyMengerFaceMinor l = (T.faceOpposite l).cayleyMengerDet := by
  rw [cayleyMengerFaceMinor_def, cayleyMengerSubmatrix_self_eq_faceOpposite, cayleyMengerDet_def]

/-- **Face-area minor identity.** For each vertex `l` of a tetrahedron `T`,
`T.cayleyMengerFaceMinor l = -16 * (T.faceOpposite l).volume ^ 2`. -/
theorem cayleyMengerFaceMinor_eq_neg_sixteen_mul_volume_sq (T : Affine.Simplex ℝ P 3)
    (l : Fin 4) :
    T.cayleyMengerFaceMinor l = -16 * (T.faceOpposite l).volume ^ 2 := by
  rw [cayleyMengerFaceMinor_eq_faceOpposite_det, cayleyMengerDet_two]

/-- Every face minor of a nondegenerate tetrahedron is strictly negative. -/
theorem cayleyMengerFaceMinor_neg (T : Affine.Simplex ℝ P 3) (l : Fin 4) :
    T.cayleyMengerFaceMinor l < 0 := by
  rw [cayleyMengerFaceMinor_eq_neg_sixteen_mul_volume_sq]
  have hv : 0 < (T.faceOpposite l).volume ^ 2 := sq_pos_of_pos (T.faceOpposite l).volume_pos
  linarith

/-- Affine isometries preserve tetrahedral Cayley–Menger face minors. -/
@[simp]
theorem cayleyMengerFaceMinor_map (T : Affine.Simplex ℝ P 3) (f : P →ᵃⁱ[ℝ] P₂) (l : Fin 4) :
    (T.map f.toAffineMap f.injective).cayleyMengerFaceMinor l = T.cayleyMengerFaceMinor l := by
  rw [cayleyMengerFaceMinor_def, cayleyMengerFaceMinor_def, cayleyMengerSubmatrix_def,
    cayleyMengerSubmatrix_def, cayleyMengerMatrix_map]

/-- The `(k, l)` Cayley–Menger cofactor `(-1)^(k + l) det C_{[k, l]}(T)` of a tetrahedron `T`. -/
noncomputable def cayleyMengerCofactor (T : Affine.Simplex ℝ P 3) (k l : Fin 4) : ℝ :=
  (-1 : ℝ) ^ ((k : ℕ) + (l : ℕ)) * (T.cayleyMengerSubmatrix k l).det

/-- Definitional unfolding of `Affine.Simplex.cayleyMengerCofactor`. -/
theorem cayleyMengerCofactor_def (T : Affine.Simplex ℝ P 3) (k l : Fin 4) :
    T.cayleyMengerCofactor k l =
      (-1 : ℝ) ^ ((k : ℕ) + (l : ℕ)) * (T.cayleyMengerSubmatrix k l).det := rfl

/-- `T.cayleyMengerCofactor k l` coincides with the `(k.castSucc, l.castSucc)` entry of
`Matrix.cofactor T.cayleyMengerMatrix`. -/
theorem cayleyMengerCofactor_eq_cofactor (T : Affine.Simplex ℝ P 3) (k l : Fin 4) :
    T.cayleyMengerCofactor k l = T.cayleyMengerMatrix.cofactor k.castSucc l.castSucc := by
  rw [Matrix.cofactor_eq_sign_mul_minor_det, cayleyMengerCofactor_def, cayleyMengerSubmatrix_def]
  simp

/-- The diagonal Cayley–Menger cofactor equals the corresponding face minor. -/
@[simp]
theorem cayleyMengerCofactor_self (T : Affine.Simplex ℝ P 3) (k : Fin 4) :
    T.cayleyMengerCofactor k k = T.cayleyMengerFaceMinor k := by
  rw [cayleyMengerCofactor_def, cayleyMengerFaceMinor_def, ← two_mul, pow_mul]
  norm_num

/-- The Cayley–Menger cofactor is symmetric in its vertex indices. -/
theorem cayleyMengerCofactor_comm (T : Affine.Simplex ℝ P 3) (k l : Fin 4) :
    T.cayleyMengerCofactor k l = T.cayleyMengerCofactor l k := by
  rw [cayleyMengerCofactor_eq_cofactor, cayleyMengerCofactor_eq_cofactor]
  exact T.isSymm_cayleyMengerMatrix.cofactor_apply l.castSucc k.castSucc

/-- Affine isometries preserve tetrahedral Cayley–Menger cofactors. -/
@[simp]
theorem cayleyMengerCofactor_map (T : Affine.Simplex ℝ P 3) (f : P →ᵃⁱ[ℝ] P₂) (k l : Fin 4) :
    (T.map f.toAffineMap f.injective).cayleyMengerCofactor k l = T.cayleyMengerCofactor k l := by
  rw [cayleyMengerCofactor_eq_cofactor, cayleyMengerCofactor_eq_cofactor, cayleyMengerMatrix_map]

/-- **Jacobi–Wirth–Dreiding cofactor identity.** For pairwise distinct vertices `i, j, k, l` of a
tetrahedron `T`,
`D_l * D_k = D_{kl}^2 + 2 * dist (T.points i) (T.points j)^2 * T.cayleyMengerDet`. -/
theorem cayleyMengerFaceMinor_mul_eq_cofactor_sq_add (T : Affine.Simplex ℝ P 3)
    {i j k l : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    T.cayleyMengerFaceMinor l * T.cayleyMengerFaceMinor k =
      T.cayleyMengerCofactor k l ^ 2 +
        2 * dist (T.points i) (T.points j) ^ 2 * T.cayleyMengerDet := by
  let g : Fin 4 → Fin 4 := ![k, l, i, j]
  have hg_inj : Function.Injective g := by
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      simp [g, hij, hik, hil, hjk, hjl, hkl, hij.symm, hik.symm, hil.symm,
        hjk.symm, hjl.symm, hkl.symm] at hab ⊢
  let eg : Fin 4 ≃ Fin 4 := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
  let e : Fin 5 ≃ Fin 5 := cayleyMengerReindexEquiv eg
  let A : Matrix (Fin 5) (Fin 5) ℝ := T.cayleyMengerMatrix.submatrix e e
  have hjac := Matrix.det_leadingCofactorSubmatrix_of_pos A (by decide : 1 ≤ 2) (by decide : 2 ≤ 5)
  have hA_det : A.det = T.cayleyMengerDet := by
    rw [cayleyMengerDet_def]
    exact Matrix.det_submatrix_equiv_self e T.cayleyMengerMatrix
  have hA_cof (a b : Fin 5) : A.cofactor a b = T.cayleyMengerMatrix.cofactor (e a) (e b) := by
    rw [show A = T.cayleyMengerMatrix.submatrix e e from rfl,
      Matrix.cofactor_submatrix_equiv_self, Matrix.submatrix_apply]
  have he0 : e (Fin.castLE (by decide : 2 ≤ 5) 0) = k.castSucc := by
    change cayleyMengerReindexEquiv eg (0 : Fin 4).castSucc = k.castSucc
    rw [cayleyMengerReindexEquiv_castSucc]
    rfl
  have he1 : e (Fin.castLE (by decide : 2 ≤ 5) 1) = l.castSucc := by
    change cayleyMengerReindexEquiv eg (1 : Fin 4).castSucc = l.castSucc
    rw [cayleyMengerReindexEquiv_castSucc]
    rfl
  have hlead :
      (Matrix.leadingCofactorSubmatrix A (by decide : 2 ≤ 5)).det =
        T.cayleyMengerFaceMinor k * T.cayleyMengerFaceMinor l -
          T.cayleyMengerCofactor k l ^ 2 := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.leadingCofactorSubmatrix_apply, hA_cof]
    rw [he0, he1, ← cayleyMengerCofactor_eq_cofactor, ← cayleyMengerCofactor_eq_cofactor,
      ← cayleyMengerCofactor_eq_cofactor, ← cayleyMengerCofactor_eq_cofactor,
      cayleyMengerCofactor_self, cayleyMengerCofactor_self,
      cayleyMengerCofactor_comm T l k, sq]
  have htrail :
      (Matrix.trailingSubmatrix A (by decide : 2 ≤ 5)).det =
        2 * dist (T.points i) (T.points j) ^ 2 := by
    rw [Matrix.det_fin_three]
    have h0 : e ⟨2 + (0 : Fin 3).1, by omega⟩ = i.castSucc := by
      change cayleyMengerReindexEquiv eg (2 : Fin 4).castSucc = i.castSucc
      rw [cayleyMengerReindexEquiv_castSucc]
      rfl
    have h1 : e ⟨2 + (1 : Fin 3).1, by omega⟩ = j.castSucc := by
      change cayleyMengerReindexEquiv eg (3 : Fin 4).castSucc = j.castSucc
      rw [cayleyMengerReindexEquiv_castSucc]
      rfl
    have h2 : e ⟨2 + (2 : Fin 3).1, by omega⟩ = Fin.last 4 := by
      change cayleyMengerReindexEquiv eg (Fin.last 4) = Fin.last 4
      rw [cayleyMengerReindexEquiv_last]
    simp only [Matrix.trailingSubmatrix_apply, A, Matrix.submatrix_apply, h0, h1, h2,
      cayleyMengerMatrix_castSucc_self, cayleyMengerMatrix_castSucc_castSucc,
      cayleyMengerMatrix_castSucc_last, cayleyMengerMatrix_last_castSucc,
      cayleyMengerMatrix_last_last, dist_comm (T.points j) (T.points i)]
    ring
  rw [hlead, hA_det, htrail] at hjac
  norm_num at hjac
  linarith

end CayleyMengerTetrahedron

end Affine.Simplex
