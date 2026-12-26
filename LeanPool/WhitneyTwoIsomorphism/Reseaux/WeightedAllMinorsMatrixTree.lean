/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import LeanPool.WhitneyTwoIsomorphism.Fondations.WeightedMixedCauchyBinet
public import LeanPool.WhitneyTwoIsomorphism.Fondations.RootComplementSigns
public import LeanPool.WhitneyTwoIsomorphism.Reseaux.DoubleRootedForestEnumeration

/-! # Weighted all-minors matrix-tree theorem -/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

open scoped BigOperators Matrix

namespace Theorie.Reseaux

variable {V E R : Type*}
/-- A nonprincipal weighted Laplacian minor factors through two ordered incidence matrices. -/
theorem Network.orderedDeletedMinor_weightedLaplacian_eq_mixedGram
    [Fintype V] [LinearOrder V] [Fintype E] [DecidableEq E]
    [CommRing R] {m : ℕ}
    (G : Network V E) (P Q : Finset V)
    (hp : Pᶜ.card = m) (hq : Qᶜ.card = m) (c : E → R) :
    orderedDeletedMinor (G.weightedLaplacian c) P Q hp hq =
      (G.incidence R).submatrix (Pᶜ.orderEmbOfFin hp) id *
        Matrix.diagonal c *
        ((G.incidence R).submatrix (Qᶜ.orderEmbOfFin hq) id)ᵀ := by
  ext i j
  change G.weightedLaplacian c (Pᶜ.orderEmbOfFin hp i)
    (Qᶜ.orderEmbOfFin hq j) = _
  rw [Network.weightedLaplacian_apply, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply,
    Matrix.submatrix_apply, id_eq]

/-- Mixed weighted Cauchy-Binet expansion of a nonprincipal Laplacian minor. -/
theorem Network.orderedDeletedMinor_weightedLaplacian_det_eq_sum
    [Fintype V] [LinearOrder V] [Fintype E] [CommRing R] {m : ℕ}
    (G : Network V E) (P Q : Finset V)
    (hp : Pᶜ.card = m) (hq : Qᶜ.card = m) (c : E → R) :
    (orderedDeletedMinor (G.weightedLaplacian c) P Q hp hq).det =
      ∑ s : {s : Finset E // s.card = Fintype.card (Fin m)},
        ((G.incidence R).submatrix (Pᶜ.orderEmbOfFin hp) (subsetIndexMap s)).det *
        ((G.incidence R).submatrix (Qᶜ.orderEmbOfFin hq) (subsetIndexMap s)).det *
        edgeSetWeight c s.val := by
  classical
  rw [G.orderedDeletedMinor_weightedLaplacian_eq_mixedGram P Q hp hq c,
    det_mul_diagonal_mul_transpose_eq_sum_mixedIndexSubsets]
  rfl

/-- Each selected edge set contributes its signed double-rooted forest coefficient. -/
theorem Network.orderedIncidenceMinor_product_eq_forestCoefficient
    [Finite E] [DecidableEq E] [CommRing R] {m k : ℕ}
    (G : Network (Fin (m + k)) E)
    (P Q : Finset (Fin (m + k)))
    (hp : P.card = k) (hq : Q.card = k)
    (hpc : Pᶜ.card = m) (hqc : Qᶜ.card = m)
    (S : Finset E) (e : Fin m ≃ ↥S) :
    ((G.incidence R).submatrix (Pᶜ.orderEmbOfFin hpc)
      (fun i => (e i).val)).det *
    ((G.incidence R).submatrix (Qᶜ.orderEmbOfFin hqc)
      (fun i => (e i).val)).det =
    (deletedPositionSign P Q : R) *
      (G.doubleRootedForestCoefficient P Q (hq.trans hp.symm) S : R) := by
  classical
  let := Fintype.ofFinite E
  by_cases h : (G.restrictEdges S).IsDoubleRootedForest P Q
  · rw [G.doubleRootedForestCoefficient_eq_sign P Q (hq.trans hp.symm) S h]
    have hi := (G.restrictEdges S).orderedIncidenceMinor_product_eq_matchingSign_ring
      (R := R) P Q hp hq hpc hqc h e
    rw [Network.incidence_restrictEdges] at hi
    exact hi
  · rw [G.doubleRootedForestCoefficient_eq_zero P Q (hq.trans hp.symm) S h,
      Int.cast_zero, mul_zero]
    by_cases hP : (G.restrictEdges S).IsRootedForest P
    · have hQ : ¬ (G.restrictEdges S).IsRootedForest Q := by
        intro hQ
        exact h ⟨hP, hQ⟩
      rw [G.orderedIncidenceMinor_eq_zero_of_not_rootedForest_ring
        Q hqc S e hQ, mul_zero]
    · rw [G.orderedIncidenceMinor_eq_zero_of_not_rootedForest_ring
        P hpc S e hP, zero_mul]

/-- The determinant of a weighted Laplacian minor is the deleted-position sign times the signed
forest sum. -/
theorem Network.orderedDeletedMinor_weightedLaplacian_det_eq_signedForestSum
    [Fintype E] [DecidableEq E] [CommRing R] {m k : ℕ}
    (G : Network (Fin (m + k)) E)
    (P Q : Finset (Fin (m + k)))
    (hp : P.card = k) (hq : Q.card = k)
    (hpc : Pᶜ.card = m) (hqc : Qᶜ.card = m)
    (c : E → R) :
    (orderedDeletedMinor (G.weightedLaplacian c) P Q hpc hqc).det =
      (deletedPositionSign P Q : R) *
        G.signedDoubleRootedForestSum P Q (hq.trans hp.symm) m c := by
  classical
  rw [G.orderedDeletedMinor_weightedLaplacian_det_eq_sum P Q hpc hqc c,
    Network.signedDoubleRootedForestSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  have hi := G.orderedIncidenceMinor_product_eq_forestCoefficient
    (R := R) P Q hp hq hpc hqc s.val (subsetIndexEquiv s)
  change ((G.incidence R).submatrix (Pᶜ.orderEmbOfFin hpc)
      (subsetIndexMap s)).det *
    ((G.incidence R).submatrix (Qᶜ.orderEmbOfFin hqc)
      (subsetIndexMap s)).det = _ at hi
  rw [hi, mul_assoc]

/-- Weighted all-minors matrix-tree theorem (Chaiken), over an arbitrary commutative ring. -/
theorem Network.weightedAllMinorsMatrixTree
    [Fintype E] [DecidableEq E] [CommRing R] {m k : ℕ}
    (G : Network (Fin (m + k)) E)
    (P Q : Finset (Fin (m + k)))
    (hp : P.card = k) (hq : Q.card = k)
    (hpc : Pᶜ.card = m) (hqc : Qᶜ.card = m)
    (c : E → R) :
    (orderedDeletedMinor (G.weightedLaplacian c) P Q hpc hqc).det =
      (deletedPositionSign P Q : R) *
        ∑ S : ↥(G.doubleRootedSpanningForests P Q),
          ((Equiv.Perm.sign ((G.restrictEdges S.val).rootCorrespondencePerm P Q
            ((G.mem_doubleRootedSpanningForests P Q S.val).mp S.property)
            (hq.trans hp.symm)) : ℤ) : R) * edgeSetWeight c S.val := by
  rw [G.orderedDeletedMinor_weightedLaplacian_det_eq_signedForestSum
    P Q hp hq hpc hqc c,
    G.signedDoubleRootedForestSum_eq_sum_matchingSigns P Q (hq.trans hp.symm) hpc c]

/-- Dimension-independent formulation of the weighted all-minors matrix-tree theorem. -/
theorem Network.weightedAllMinorsMatrixTree_of_card
    [Fintype E] [DecidableEq E] [CommRing R] {n m k : ℕ}
    (G : Network (Fin n) E) (P Q : Finset (Fin n))
    (hn : m + k = n)
    (hp : P.card = k) (hq : Q.card = k)
    (hpc : Pᶜ.card = m) (hqc : Qᶜ.card = m)
    (c : E → R) :
    (orderedDeletedMinor (G.weightedLaplacian c) P Q hpc hqc).det =
      (deletedPositionSign P Q : R) *
        ∑ S : ↥(G.doubleRootedSpanningForests P Q),
          ((Equiv.Perm.sign ((G.restrictEdges S.val).rootCorrespondencePerm P Q
            ((G.mem_doubleRootedSpanningForests P Q S.val).mp S.property)
            (hq.trans hp.symm)) : ℤ) : R) * edgeSetWeight c S.val := by
  subst n
  exact G.weightedAllMinorsMatrixTree P Q hp hq hpc hqc c

/-- Chaiken theorem on Fin n with only equality of the two root cardinalities. -/
theorem Network.weightedAllMinorsMatrixTree_fin
    [Fintype E] [DecidableEq E] [CommRing R] {n : ℕ}
    (G : Network (Fin n) E) (P Q : Finset (Fin n))
    (hc : Q.card = P.card) (c : E → R) :
    (orderedDeletedMinor (G.weightedLaplacian c) P Q
      (rfl : Pᶜ.card = Pᶜ.card) (rootComplement_card_eq P Q hc)).det =
      (deletedPositionSign P Q : R) *
        ∑ S : ↥(G.doubleRootedSpanningForests P Q),
          ((Equiv.Perm.sign ((G.restrictEdges S.val).rootCorrespondencePerm P Q
            ((G.mem_doubleRootedSpanningForests P Q S.val).mp S.property)
            hc) : ℤ) : R) * edgeSetWeight c S.val := by
  exact G.weightedAllMinorsMatrixTree_of_card P Q
    (rootComplement_card_add P) rfl hc rfl
    (rootComplement_card_eq P Q hc) c

/-- Dimension-independent signed forest formulation of the all-minors theorem. -/
theorem Network.orderedDeletedMinor_weightedLaplacian_det_eq_signedForestSum_of_card
    [Fintype E] [DecidableEq E] [CommRing R] {n m k : ℕ}
    (G : Network (Fin n) E) (P Q : Finset (Fin n))
    (hn : m + k = n)
    (hp : P.card = k) (hq : Q.card = k)
    (hpc : Pᶜ.card = m) (hqc : Qᶜ.card = m)
    (c : E → R) :
    (orderedDeletedMinor (G.weightedLaplacian c) P Q hpc hqc).det =
      (deletedPositionSign P Q : R) *
        G.signedDoubleRootedForestSum P Q (hq.trans hp.symm) m c := by
  subst n
  exact G.orderedDeletedMinor_weightedLaplacian_det_eq_signedForestSum
    P Q hp hq hpc hqc c

end Theorie.Reseaux
