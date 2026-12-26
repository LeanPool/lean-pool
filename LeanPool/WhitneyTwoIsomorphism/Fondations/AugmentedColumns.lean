/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import LeanPool.WhitneyTwoIsomorphism.Fondations.SignedComplementaryMinors

/-! # Augmented columns and determinant transformations -/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

open scoped BigOperators Matrix

namespace Theorie.Reseaux
/-- A block shear has determinant one over any commutative ring. -/
theorem det_blockShear_eq_one {I J R : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [CommRing R]
    (X : Matrix I J R) :
    (Matrix.fromBlocks (1 : Matrix I I R) X 0 (1 : Matrix J J R)).det = 1 := by
  rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, mul_one]

/-- Right multiplication by a block shear preserves the determinant. -/
theorem det_mul_blockShear {I J R : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [CommRing R]
    (A : Matrix (I ⊕ J) (I ⊕ J) R) (X : Matrix I J R) :
    (A * Matrix.fromBlocks (1 : Matrix I I R) X 0 (1 : Matrix J J R)).det =
      A.det := by
  rw [Matrix.det_mul, det_blockShear_eq_one, mul_one]

/-- Augment a matrix by a second family of columns. -/
def augmentedColumns {W I J R : Type*}
    (D : Matrix W I R) (U : Matrix W J R) : Matrix W (I ⊕ J) R :=
  fun w j => Sum.elim (D w) (U w) j

/-- A block shear adds combinations of the first family to the second. -/
theorem augmentedColumns_mul_blockShear {W I J R : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [CommRing R]
    (D : Matrix W I R) (U : Matrix W J R) (X : Matrix I J R) :
    augmentedColumns D U *
      Matrix.fromBlocks (1 : Matrix I I R) X 0 (1 : Matrix J J R) =
        augmentedColumns D (U + D * X) := by
  ext w j
  cases j with
  | inl i =>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, augmentedColumns, Matrix.one_apply]
  | inr j =>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, augmentedColumns, Matrix.one_apply, add_comm]

/-- Adding combinations of incidence columns to root columns preserves the augmented determinant. -/
theorem det_augmentedColumns_add_mul {I J R : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [CommRing R]
    (D : Matrix (I ⊕ J) I R) (U : Matrix (I ⊕ J) J R)
    (X : Matrix I J R) :
    (augmentedColumns D (U + D * X)).det = (augmentedColumns D U).det := by
  rw [← augmentedColumns_mul_blockShear, det_mul_blockShear]

/-- A family of vertex unit columns. -/
def vertexUnitColumns {W J R : Type*} [DecidableEq W] [Zero R] [One R]
    (r : J → W) : Matrix W J R :=
  fun w j => if r j = w then 1 else 0

/-- The leading-column enumeration agrees with the canonical finite sum equivalence. -/
theorem finSumFinEquiv_leadingColumnIndex {m k : ℕ} (i : Fin m) :
    (finSumFinEquiv (Sum.inl i) : Fin (m + k)) = leadingColumnIndex m k i := by
  rw [finSumFinEquiv_apply_left]
  apply Fin.ext
  rfl

/-- The trailing-column enumeration agrees with the canonical finite sum equivalence. -/
theorem finSumFinEquiv_trailingColumnIndex {m k : ℕ} (j : Fin k) :
    (finSumFinEquiv (Sum.inr j) : Fin (m + k)) = trailingColumnIndex m k j := by
  rw [finSumFinEquiv_apply_right]
  apply Fin.ext
  rfl

/-- Reindex augmented columns by a single finite ordinal. -/
def finAugmentedColumns {W R : Type*} {m k : ℕ}
    (D : Matrix W (Fin m) R) (U : Matrix W (Fin k) R) :
    Matrix W (Fin (m + k)) R :=
  (augmentedColumns D U).submatrix id finSumFinEquiv.symm

theorem finAugmentedColumns_leading {W R : Type*} {m k : ℕ}
    (D : Matrix W (Fin m) R) (U : Matrix W (Fin k) R)
    (w : W) (i : Fin m) :
    finAugmentedColumns D U w (leadingColumnIndex m k i) = D w i := by
  rw [← finSumFinEquiv_leadingColumnIndex (k := k) i]
  simp [finAugmentedColumns, augmentedColumns]

theorem finAugmentedColumns_trailing {W R : Type*} {m k : ℕ}
    (D : Matrix W (Fin m) R) (U : Matrix W (Fin k) R)
    (w : W) (j : Fin k) :
    finAugmentedColumns D U w (trailingColumnIndex m k j) = U w j := by
  rw [← finSumFinEquiv_trailingColumnIndex (m := m) j]
  simp [finAugmentedColumns, augmentedColumns]

/-- The leading block of an augmented matrix restricts to the corresponding rows of D. -/
theorem finAugmentedColumns_submatrix_leading {W R : Type*} {m k : ℕ}
    (D : Matrix W (Fin m) R) (U : Matrix W (Fin k) R)
    (s : Fin m → W) :
    (finAugmentedColumns D U).submatrix s (leadingColumnIndex m k) =
      D.submatrix s id := by
  ext i j
  exact finAugmentedColumns_leading D U (s i) j

/-- Expansion of a finite augmented determinant along its ordered vertex unit columns. -/
theorem det_finAugmentedColumns_vertexUnitColumns
    {R : Type*} [CommRing R] {m k : ℕ}
    (D : Matrix (Fin (m + k)) (Fin m) R)
    (P : Finset (Fin (m + k))) (hp : P.card = k) (hc : Pᶜ.card = m) :
    (finAugmentedColumns D (vertexUnitColumns (P.orderEmbOfFin hp))).det =
      (-1 : R) ^ augmentedMinorExponent (P.orderEmbOfFin hp) *
        (D.submatrix (Pᶜ.orderEmbOfFin hc) id).det := by
  have hu : ∀ i j, (finAugmentedColumns D
      (vertexUnitColumns (R := R) (P.orderEmbOfFin hp)))
        i (trailingColumnIndex m k j) =
          if i = P.orderEmbOfFin hp j then 1 else 0 := by
    intro i j
    rw [finAugmentedColumns_trailing]
    simp only [vertexUnitColumns, eq_comm]
  rw [det_eq_signedComplement_of_orderedUnitColumns _ P hp hc hu,
    finAugmentedColumns_submatrix_leading]

/-- Simultaneous finite reindexing of an augmented matrix preserves its determinant. -/
theorem det_finAugmentedColumns_eq_det_augmentedColumns
    {R : Type*} [CommRing R] {m k : ℕ}
    (D : Matrix (Fin (m + k)) (Fin m) R)
    (U : Matrix (Fin (m + k)) (Fin k) R) :
    (finAugmentedColumns D U).det =
      (augmentedColumns (D.submatrix finSumFinEquiv id)
        (U.submatrix finSumFinEquiv id)).det := by
  rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv (finAugmentedColumns D U)]
  congr 1
  ext i j
  cases j with
  | inl j =>
    change finAugmentedColumns D U (finSumFinEquiv i)
      (finSumFinEquiv (Sum.inl j)) = D (finSumFinEquiv i) j
    rw [finSumFinEquiv_leadingColumnIndex, finAugmentedColumns_leading]
  | inr j =>
    change finAugmentedColumns D U (finSumFinEquiv i)
      (finSumFinEquiv (Sum.inr j)) = U (finSumFinEquiv i) j
    rw [finSumFinEquiv_trailingColumnIndex, finAugmentedColumns_trailing]

/-- Block shear invariance in the finite ordinal representation. -/
theorem det_finAugmentedColumns_add_mul
    {R : Type*} [CommRing R] {m k : ℕ}
    (D : Matrix (Fin (m + k)) (Fin m) R)
    (U : Matrix (Fin (m + k)) (Fin k) R)
    (X : Matrix (Fin m) (Fin k) R) :
    (finAugmentedColumns D (U + D * X)).det =
      (finAugmentedColumns D U).det := by
  rw [det_finAugmentedColumns_eq_det_augmentedColumns,
    det_finAugmentedColumns_eq_det_augmentedColumns]
  have he : (U + D * X).submatrix finSumFinEquiv id =
      U.submatrix finSumFinEquiv id + D.submatrix finSumFinEquiv id * X := by
    ext i j
    rfl
  rw [he, det_augmentedColumns_add_mul]

/-- Extend a permutation of trailing columns by the identity on leading columns. -/
def trailingColumnPerm {m k : ℕ} (π : Equiv.Perm (Fin k)) :
    Equiv.Perm (Fin (m + k)) :=
  finSumFinEquiv.permCongr (Equiv.sumCongr (Equiv.refl (Fin m)) π)

/-- Extending a permutation by fixed leading columns preserves its sign. -/
theorem trailingColumnPerm_sign {m k : ℕ} (π : Equiv.Perm (Fin k)) :
    Equiv.Perm.sign (trailingColumnPerm (m := m) π) = Equiv.Perm.sign π := by
  unfold trailingColumnPerm
  rw [Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]
  simp

/-- The extended permutation fixes every leading column. -/
theorem trailingColumnPerm_leading {m k : ℕ} (π : Equiv.Perm (Fin k))
    (i : Fin m) :
    trailingColumnPerm π (leadingColumnIndex m k i) =
      leadingColumnIndex m k i := by
  rw [← finSumFinEquiv_leadingColumnIndex (k := k) i]
  simp [trailingColumnPerm, Equiv.permCongr]

/-- The extended permutation acts on trailing columns by the original permutation. -/
theorem trailingColumnPerm_trailing {m k : ℕ} (π : Equiv.Perm (Fin k))
    (j : Fin k) :
    trailingColumnPerm π (trailingColumnIndex m k j) =
      trailingColumnIndex m k (π j) := by
  rw [← finSumFinEquiv_trailingColumnIndex (m := m) j,
    ← finSumFinEquiv_trailingColumnIndex (m := m) (π j)]
  simp [trailingColumnPerm, Equiv.permCongr]

/-- Permuting trailing columns agrees with permuting the second augmented block. -/
theorem finAugmentedColumns_submatrix_trailingColumnPerm
    {W R : Type*} {m k : ℕ}
    (D : Matrix W (Fin m) R) (U : Matrix W (Fin k) R)
    (π : Equiv.Perm (Fin k)) :
    (finAugmentedColumns D U).submatrix id (trailingColumnPerm (m := m) π) =
      finAugmentedColumns D (U.submatrix id π) := by
  ext w j
  obtain ⟨x, rfl⟩ := (finSumFinEquiv : Fin m ⊕ Fin k ≃ Fin (m + k)).surjective j
  cases x with
  | inl i =>
    rw [finSumFinEquiv_leadingColumnIndex]
    change finAugmentedColumns D U w (trailingColumnPerm π (leadingColumnIndex m k i)) = _
    rw [trailingColumnPerm_leading, finAugmentedColumns_leading, finAugmentedColumns_leading]
  | inr i =>
    rw [finSumFinEquiv_trailingColumnIndex]
    change finAugmentedColumns D U w (trailingColumnPerm π (trailingColumnIndex m k i)) = _
    rw [trailingColumnPerm_trailing, finAugmentedColumns_trailing, finAugmentedColumns_trailing]
    rfl

/-- Permuting the trailing augmented block multiplies the determinant by its sign. -/
theorem det_finAugmentedColumns_permute_trailing
    {R : Type*} [CommRing R] {m k : ℕ}
    (D : Matrix (Fin (m + k)) (Fin m) R)
    (U : Matrix (Fin (m + k)) (Fin k) R)
    (π : Equiv.Perm (Fin k)) :
    (finAugmentedColumns D (U.submatrix id π)).det =
      (Equiv.Perm.sign π : R) * (finAugmentedColumns D U).det := by
  rw [← finAugmentedColumns_submatrix_trailingColumnPerm D U π]
  calc
    ((finAugmentedColumns D U).submatrix id (trailingColumnPerm (m := m) π)).det =
        (Equiv.Perm.sign (trailingColumnPerm (m := m) π) : R) * (finAugmentedColumns D U).det :=
      Matrix.det_permute' (trailingColumnPerm (m := m) π) (finAugmentedColumns D U)
    _ = _ := by rw [trailingColumnPerm_sign]

/-- Permuting vertex unit columns amounts to composing their vertex enumeration. -/
theorem vertexUnitColumns_submatrix_perm
    {W R : Type*} [DecidableEq W] [Zero R] [One R] {k : ℕ}
    (q : Fin k → W) (π : Equiv.Perm (Fin k)) :
    (vertexUnitColumns (R := R) q).submatrix id π =
      vertexUnitColumns (R := R) (q ∘ π) := by
  rfl

end Theorie.Reseaux
