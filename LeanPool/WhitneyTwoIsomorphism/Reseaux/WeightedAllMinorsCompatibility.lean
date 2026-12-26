/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import LeanPool.WhitneyTwoIsomorphism.Reseaux.WeightedAllMinorsMatrixTree

/-! # Compatibility and invariance of weighted all-minors formulas -/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

open scoped BigOperators Matrix

namespace Theorie.Reseaux

variable {V E R : Type*}
/-- The ordered principal deleted minor is a reindexing of the historical reduced Laplacian. -/
theorem Network.orderedDeletedMinor_self_eq_reducedLaplacian_submatrix
    [Fintype V] [LinearOrder V] [Fintype E] [CommRing R]
    (G : Network V E) (P : Finset V) {m : ℕ}
    (hp : Pᶜ.card = m) (c : E → R) :
    orderedDeletedMinor (G.weightedLaplacian c) P P hp hp =
      (G.weightedReducedLaplacian P c).submatrix
        (orderedComplementEquiv P hp) (orderedComplementEquiv P hp) := by
  ext i j
  rfl

/-- The ordered principal determinant equals the historical reduced determinant. -/
theorem Network.orderedDeletedMinor_self_det_eq_reducedLaplacian_det
    [Fintype V] [LinearOrder V] [Fintype E] [CommRing R]
    (G : Network V E) (P : Finset V) {m : ℕ}
    (hp : Pᶜ.card = m) (c : E → R) :
    (orderedDeletedMinor (G.weightedLaplacian c) P P hp hp).det =
      (G.weightedReducedLaplacian P c).det := by
  rw [G.orderedDeletedMinor_self_eq_reducedLaplacian_submatrix P hp c]
  exact Matrix.det_submatrix_equiv_self (orderedComplementEquiv P hp) _

/-- The principal weighted matrix-tree theorem recovered from the all-minors theorem. -/
theorem Network.weightedReducedLaplacian_det_eq_rootedForestSum_of_allMinors
    [Fintype E] [DecidableEq E] [CommRing R] {n : ℕ}
    (G : Network (Fin n) E) (P : Finset (Fin n)) (c : E → R) :
    (G.weightedReducedLaplacian P c).det = G.weightedRootedForestSum P c := by
  have ha := G.orderedDeletedMinor_weightedLaplacian_det_eq_signedForestSum_of_card
    P P (rootComplement_card_add P) rfl rfl rfl rfl c
  rw [G.orderedDeletedMinor_self_det_eq_reducedLaplacian_det P rfl c,
    deletedPositionSign_self_ring, one_mul,
    G.signedDoubleRootedForestSum_self P rfl c] at ha
  exact ha

/-- D6. Unit weights recover the signed unweighted all-minors matrix-tree theorem. -/
theorem Network.allMinorsMatrixTree_unitWeights
    [Fintype E] [DecidableEq E] [CommRing R] {n : ℕ}
    (G : Network (Fin n) E) (P Q : Finset (Fin n))
    (hc : Q.card = P.card) :
    (orderedDeletedMinor (G.laplacian R) P Q
      (rfl : Pᶜ.card = Pᶜ.card) (rootComplement_card_eq P Q hc)).det =
      (deletedPositionSign P Q : R) *
        ∑ S : ↥(G.doubleRootedSpanningForests P Q),
          ((Equiv.Perm.sign ((G.restrictEdges S.val).rootCorrespondencePerm P Q
            ((G.mem_doubleRootedSpanningForests P Q S.val).mp S.property)
            hc) : ℤ) : R) := by
  have h := G.weightedAllMinorsMatrixTree_fin P Q hc (fun _ : E => (1 : R))
  rw [G.weightedLaplacian_one R] at h
  simpa [edgeSetWeight] using h

/-- D6. Integral signed enumeration of double-rooted spanning forests. -/
theorem Network.allMinorsMatrixTree_int
    [Fintype E] [DecidableEq E] {n : ℕ}
    (G : Network (Fin n) E) (P Q : Finset (Fin n))
    (hc : Q.card = P.card) :
    (orderedDeletedMinor (G.laplacian ℤ) P Q
      (rfl : Pᶜ.card = Pᶜ.card) (rootComplement_card_eq P Q hc)).det =
      deletedPositionSign P Q *
        ∑ S : ↥(G.doubleRootedSpanningForests P Q),
          (Equiv.Perm.sign ((G.restrictEdges S.val).rootCorrespondencePerm P Q
            ((G.mem_doubleRootedSpanningForests P Q S.val).mp S.property)
            hc) : ℤ) := by
  simpa using (G.allMinorsMatrixTree_unitWeights (R := ℤ) P Q hc)

/-- D7. Every weighted deleted minor is invariant under edge reorientation. -/
theorem Network.orderedDeletedMinor_weightedLaplacian_reorient
    [Fintype V] [LinearOrder V] [Fintype E] [CommRing R] {m : ℕ}
    (G : Network V E) (P Q : Finset V)
    (hp : Pᶜ.card = m) (hq : Qᶜ.card = m)
    (c : E → R) (b : E → Bool) :
    orderedDeletedMinor ((G.reorient b).weightedLaplacian c) P Q hp hq =
      orderedDeletedMinor (G.weightedLaplacian c) P Q hp hq := by
  rw [G.weightedLaplacian_reorient c b]

/-- D7. Every weighted deleted determinant is invariant under edge reorientation. -/
theorem Network.orderedDeletedMinor_weightedLaplacian_det_reorient
    [Fintype V] [LinearOrder V] [Fintype E] [CommRing R] {m : ℕ}
    (G : Network V E) (P Q : Finset V)
    (hp : Pᶜ.card = m) (hq : Qᶜ.card = m)
    (c : E → R) (b : E → Bool) :
    (orderedDeletedMinor ((G.reorient b).weightedLaplacian c) P Q hp hq).det =
      (orderedDeletedMinor (G.weightedLaplacian c) P Q hp hq).det := by
  rw [G.orderedDeletedMinor_weightedLaplacian_reorient P Q hp hq c b]

/-- D7. Exchanging the two deleted root sets transposes the weighted minor. -/
theorem Network.orderedDeletedMinor_weightedLaplacian_transpose
    [Fintype V] [LinearOrder V] [Fintype E] [CommRing R] {m : ℕ}
    (G : Network V E) (P Q : Finset V)
    (hp : Pᶜ.card = m) (hq : Qᶜ.card = m) (c : E → R) :
    (orderedDeletedMinor (G.weightedLaplacian c) P Q hp hq)ᵀ =
      orderedDeletedMinor (G.weightedLaplacian c) Q P hq hp := by
  rw [orderedDeletedMinor_transpose, G.weightedLaplacian_transpose c]

/-- D7. Weighted deleted determinants are symmetric in their two root sets. -/
theorem Network.orderedDeletedMinor_weightedLaplacian_det_swap
    [Fintype V] [LinearOrder V] [Fintype E] [CommRing R] {m : ℕ}
    (G : Network V E) (P Q : Finset V)
    (hp : Pᶜ.card = m) (hq : Qᶜ.card = m) (c : E → R) :
    (orderedDeletedMinor (G.weightedLaplacian c) P Q hp hq).det =
      (orderedDeletedMinor (G.weightedLaplacian c) Q P hq hp).det := by
  calc
    _ = ((orderedDeletedMinor (G.weightedLaplacian c) P Q hp hq)ᵀ).det :=
      (Matrix.det_transpose _).symm
    _ = _ := by rw [G.orderedDeletedMinor_weightedLaplacian_transpose P Q hp hq c]

/-- The signed forest sum is recovered from the deleted determinant. -/
theorem Network.signedDoubleRootedForestSum_eq_signedMinor
    [Fintype E] [DecidableEq E] [CommRing R] {n m : ℕ}
    (G : Network (Fin n) E) (P Q : Finset (Fin n))
    (hc : Q.card = P.card)
    (hp : Pᶜ.card = m) (hq : Qᶜ.card = m) (c : E → R) :
    G.signedDoubleRootedForestSum P Q hc m c =
      (deletedPositionSign P Q : R) *
        (orderedDeletedMinor (G.weightedLaplacian c) P Q hp hq).det := by
  have hn : m + P.card = n := by
    rw [← hp]
    exact rootComplement_card_add P
  rw [G.orderedDeletedMinor_weightedLaplacian_det_eq_signedForestSum_of_card
    P Q hn rfl hc hp hq c, ← mul_assoc, ← pow_two,
    deletedPositionSign_sq_ring, one_mul]

/-- D7. The signed forest sum is invariant under edge reorientation. -/
theorem Network.signedDoubleRootedForestSum_reorient
    [Fintype E] [DecidableEq E] [CommRing R] {n m : ℕ}
    (G : Network (Fin n) E) (P Q : Finset (Fin n))
    (hc : Q.card = P.card)
    (hp : Pᶜ.card = m) (hq : Qᶜ.card = m)
    (c : E → R) (b : E → Bool) :
    (G.reorient b).signedDoubleRootedForestSum P Q hc m c =
      G.signedDoubleRootedForestSum P Q hc m c := by
  rw [(G.reorient b).signedDoubleRootedForestSum_eq_signedMinor P Q hc hp hq c,
    G.signedDoubleRootedForestSum_eq_signedMinor P Q hc hp hq c,
    G.orderedDeletedMinor_weightedLaplacian_det_reorient P Q hp hq c b]

/-- D7. The signed forest sum is symmetric in the two root sets. -/
theorem Network.signedDoubleRootedForestSum_swap
    [Fintype E] [DecidableEq E] [CommRing R] {n m : ℕ}
    (G : Network (Fin n) E) (P Q : Finset (Fin n))
    (hc : Q.card = P.card)
    (hp : Pᶜ.card = m) (hq : Qᶜ.card = m) (c : E → R) :
    G.signedDoubleRootedForestSum P Q hc m c =
      G.signedDoubleRootedForestSum Q P hc.symm m c := by
  rw [G.signedDoubleRootedForestSum_eq_signedMinor P Q hc hp hq c,
    G.signedDoubleRootedForestSum_eq_signedMinor Q P hc.symm hq hp c,
    G.orderedDeletedMinor_weightedLaplacian_det_swap P Q hp hq c,
    deletedPositionSign_symm P Q]

end Theorie.Reseaux
