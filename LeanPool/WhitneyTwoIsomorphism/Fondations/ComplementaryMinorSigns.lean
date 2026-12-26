/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import LeanPool.WhitneyTwoIsomorphism.Fondations.SignedComplementaryMinors

/-! # Complementary minor signs and reindexing -/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

open scoped BigOperators Matrix

namespace Theorie.Reseaux
/-- Algebraic cancellation of augmented determinant signs using unimodularity. -/
theorem signedComplementProduct_of_augmentedRelation
    {R : Type*} [CommRing R]
    (a b x y s : R)
    (ha : a ^ 2 = 1) (hy : y ^ 2 = 1)
    (h : a * x = s * (b * y)) :
    x * y = (a * b) * s := by
  calc
    x * y = a * (a * x) * y := by
      calc
        x * y = a ^ 2 * (x * y) := by rw [ha, one_mul]
        _ = _ := by ring
    _ = a * (s * (b * y)) * y := by rw [h]
    _ = (a * b) * s * y ^ 2 := by ring
    _ = (a * b) * s := by rw [hy, mul_one]

/-- The two complementary expansion signs reduce to the deleted-position sign. -/
theorem signedComplementProduct_eq_deletedPositionSign
    {m k : ℕ} (P Q : Finset (Fin (m + k)))
    (hp : P.card = k) (hq : Q.card = k)
    (x y s : ℤ) (hy : y ^ 2 = 1)
    (h : (-1 : ℤ) ^ augmentedMinorExponent (P.orderEmbOfFin hp) * x =
      s * ((-1 : ℤ) ^ augmentedMinorExponent (Q.orderEmbOfFin hq) * y)) :
    x * y = deletedPositionSign P Q * s := by
  calc
    x * y = ((-1 : ℤ) ^ augmentedMinorExponent (P.orderEmbOfFin hp) *
        (-1 : ℤ) ^ augmentedMinorExponent (Q.orderEmbOfFin hq)) * s :=
      signedComplementProduct_of_augmentedRelation _ _ x y s
        (negOne_pow_sq_eq_one _) hy h
    _ = deletedPositionSign P Q * s := by
      rw [augmentedMinorSign_product P Q hp hq]

/-- The complement subtype is canonically indexed by its increasing enumeration. -/
noncomputable def orderedComplementEquiv
    {W : Type*} [Fintype W] [LinearOrder W]
    (P : Finset W) {m : ℕ} (hc : Pᶜ.card = m) :
    Fin m ≃ {v : W // v ∉ P} :=
  (Pᶜ.orderIsoOfFin hc).toEquiv.trans
    { toFun := fun v => ⟨v.val, Finset.mem_compl.mp v.property⟩
      invFun := fun v => ⟨v.val, Finset.mem_compl.mpr v.property⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }

/-- The complement equivalence has exactly the prescribed increasing enumeration. -/
theorem orderedComplementEquiv_val
    {W : Type*} [Fintype W] [LinearOrder W]
    (P : Finset W) {m : ℕ} (hc : Pᶜ.card = m) (i : Fin m) :
    (orderedComplementEquiv P hc i).val = Pᶜ.orderEmbOfFin hc i := by
  rfl

/-- Independent equivalent reindexings preserve the square of an integer determinant. -/
theorem det_submatrix_equiv_sq
    {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J]
    (M : Matrix J J ℤ) (a b : I ≃ J) :
    (M.submatrix a b).det ^ 2 = M.det ^ 2 := by
  let π : Equiv.Perm I := b.trans a.symm
  have he : M.submatrix a b = (M.submatrix a a).submatrix id π := by
    ext i j
    change M (a i) (b j) = M (a i) (a (π j))
    simp [π]
  have hd : (M.submatrix a b).det =
      (Equiv.Perm.sign π : ℤ) * M.det := by
    rw [he]
    calc
      ((M.submatrix a a).submatrix id π).det =
          (Equiv.Perm.sign π : ℤ) * (M.submatrix a a).det := by
        simpa using (Matrix.det_permute' π (M.submatrix a a))
      _ = _ := by rw [Matrix.det_submatrix_equiv_self]
  have hs : (Equiv.Perm.sign π : ℤ) ^ 2 = 1 := by
    have hu := Int.units_eq_one_or (Equiv.Perm.sign π)
    rcases hu with hu | hu <;> rw [hu] <;> norm_num
  rw [hd, mul_pow, hs, one_mul]

end Theorie.Reseaux
