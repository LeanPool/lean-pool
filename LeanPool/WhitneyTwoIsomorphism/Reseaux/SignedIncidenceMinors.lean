/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import LeanPool.WhitneyTwoIsomorphism.Reseaux.IntegerIncidenceMinors
public import LeanPool.WhitneyTwoIsomorphism.Reseaux.AugmentedIncidence

/-! # Signed incidence minors -/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

open scoped BigOperators Matrix

namespace Theorie.Reseaux

variable {V E : Type*}
/-- The ordered complementary incidence determinants satisfy the canonical signed matching relation.
-/
theorem Network.orderedIncidenceMinor_signedRelation
    {m k : ℕ} [Fintype E] [DecidableEq E]
    (G : Network (Fin (m + k)) E)
    (P Q : Finset (Fin (m + k)))
    (hp : P.card = k) (hq : Q.card = k)
    (hpc : Pᶜ.card = m) (hqc : Qᶜ.card = m)
    (h : G.IsDoubleRootedForest P Q) (e : Fin m ≃ E) :
    (-1 : ℤ) ^ augmentedMinorExponent (P.orderEmbOfFin hp) *
      ((G.incidence ℤ).submatrix (Pᶜ.orderEmbOfFin hpc) e).det =
    (Equiv.Perm.sign (G.rootCorrespondencePerm P Q h (hq.trans hp.symm)) : ℤ) *
      ((-1 : ℤ) ^ augmentedMinorExponent (Q.orderEmbOfFin hq) *
        ((G.incidence ℤ).submatrix (Qᶜ.orderEmbOfFin hqc) e).det) := by
  have hd := G.det_finAugmentedIncidence_eq_sign_of_reaches_perm
    (Equiv.refl (Fin (m + k))) e
    (P.orderEmbOfFin hp) (Q.orderEmbOfFin hq)
    (G.rootCorrespondencePermOfCard P Q h hp hq)
    (G.reaches_rootCorrespondencePermOfCard P Q h hp hq)
  change (finAugmentedColumns ((G.incidence ℤ).submatrix id e)
    (vertexUnitColumns (R := ℤ) (P.orderEmbOfFin hp))).det =
    (Equiv.Perm.sign (G.rootCorrespondencePermOfCard P Q h hp hq) : ℤ) *
      (finAugmentedColumns ((G.incidence ℤ).submatrix id e)
        (vertexUnitColumns (R := ℤ) (Q.orderEmbOfFin hq))).det at hd
  rw [det_finAugmentedColumns_vertexUnitColumns _ P hp hpc,
    det_finAugmentedColumns_vertexUnitColumns _ Q hq hqc,
    G.rootCorrespondencePermOfCard_sign P Q h hp hq] at hd
  exact hd

/-- The fundamental signed product of the two incidence minors of a double-rooted forest. -/
theorem Network.orderedIncidenceMinor_product_eq_matchingSign
    {m k : ℕ} [Fintype E] [DecidableEq E]
    (G : Network (Fin (m + k)) E)
    (P Q : Finset (Fin (m + k)))
    (hp : P.card = k) (hq : Q.card = k)
    (hpc : Pᶜ.card = m) (hqc : Qᶜ.card = m)
    (h : G.IsDoubleRootedForest P Q) (e : Fin m ≃ E) :
    ((G.incidence ℤ).submatrix (Pᶜ.orderEmbOfFin hpc) e).det *
      ((G.incidence ℤ).submatrix (Qᶜ.orderEmbOfFin hqc) e).det =
    deletedPositionSign P Q *
      (Equiv.Perm.sign (G.rootCorrespondencePerm P Q h (hq.trans hp.symm)) : ℤ) := by
  apply signedComplementProduct_eq_deletedPositionSign P Q hp hq
  · exact G.orderedIncidenceMinor_sq_eq_one Q hqc e h.2
  · exact G.orderedIncidenceMinor_signedRelation P Q hp hq hpc hqc h e

/-- Signed incidence matrices commute with the canonical integer ring homomorphism. -/
theorem Network.incidence_map_intCast
    {R : Type*} [CommRing R]
    (G : Network V E) :
    (G.incidence ℤ).map (Int.castRingHom R) = G.incidence R := by
  classical
  ext v e
  by_cases ht : G.tail e = v <;> by_cases hh : G.head e = v <;>
    simp [Network.incidence, ht, hh]

/-- Ordered incidence minors commute with the canonical integer ring homomorphism. -/
theorem Network.orderedIncidenceMinor_map_intCast
    {R : Type*} [CommRing R] [Fintype V] [LinearOrder V]
    {m : ℕ} (G : Network V E) (P : Finset V)
    (hc : Pᶜ.card = m) (e : Fin m → E) :
    ((G.incidence ℤ).submatrix (Pᶜ.orderEmbOfFin hc) e).map
      (Int.castRingHom R) =
    (G.incidence R).submatrix (Pᶜ.orderEmbOfFin hc) e := by
  ext i j
  change (Int.castRingHom R)
      (G.incidence ℤ (Pᶜ.orderEmbOfFin hc i) (e j)) =
    G.incidence R (Pᶜ.orderEmbOfFin hc i) (e j)
  exact congrArg (fun M : Matrix V E R => M (Pᶜ.orderEmbOfFin hc i) (e j))
    (G.incidence_map_intCast (R := R))

/-- The determinant of an ordered incidence minor is the image of its integer determinant. -/
theorem Network.orderedIncidenceMinor_det_intCast
    {R : Type*} [CommRing R] [Fintype V] [LinearOrder V]
    {m : ℕ} (G : Network V E) (P : Finset V)
    (hc : Pᶜ.card = m) (e : Fin m → E) :
    (((G.incidence ℤ).submatrix (Pᶜ.orderEmbOfFin hc) e).det : R) =
      ((G.incidence R).submatrix (Pᶜ.orderEmbOfFin hc) e).det := by
  calc
    _ = (((G.incidence ℤ).submatrix (Pᶜ.orderEmbOfFin hc) e).map
        (Int.castRingHom R)).det :=
      (Int.castRingHom R).map_det _
    _ = _ := by rw [G.orderedIncidenceMinor_map_intCast]

/-- The signed incidence product over an arbitrary commutative ring. -/
theorem Network.orderedIncidenceMinor_product_eq_matchingSign_ring
    {R : Type*} [CommRing R] {m k : ℕ}
    [Fintype E] [DecidableEq E]
    (G : Network (Fin (m + k)) E)
    (P Q : Finset (Fin (m + k)))
    (hp : P.card = k) (hq : Q.card = k)
    (hpc : Pᶜ.card = m) (hqc : Qᶜ.card = m)
    (h : G.IsDoubleRootedForest P Q) (e : Fin m ≃ E) :
    ((G.incidence R).submatrix (Pᶜ.orderEmbOfFin hpc) e).det *
      ((G.incidence R).submatrix (Qᶜ.orderEmbOfFin hqc) e).det =
    (deletedPositionSign P Q : R) *
      ((Equiv.Perm.sign (G.rootCorrespondencePerm P Q h (hq.trans hp.symm)) : ℤ) : R) := by
  have hi := G.orderedIncidenceMinor_product_eq_matchingSign
    P Q hp hq hpc hqc h e
  rw [← G.orderedIncidenceMinor_det_intCast P hpc e,
    ← G.orderedIncidenceMinor_det_intCast Q hqc e,
    ← Int.cast_mul, ← Int.cast_mul, hi]

/-- Nonforest ordered incidence minors vanish over the integers. -/
theorem Network.orderedIncidenceMinor_eq_zero_of_not_rootedForest
    [Fintype V] [LinearOrder V] [Finite E] [DecidableEq E]
    {m : ℕ} (G : Network V E) (P : Finset V)
    (hc : Pᶜ.card = m) (S : Finset E) (e : Fin m ≃ ↥S)
    (h : ¬ (G.restrictEdges S).IsRootedForest P) :
    ((G.incidence ℤ).submatrix (Pᶜ.orderEmbOfFin hc)
      (fun i => (e i).val)).det = 0 := by
  let := Fintype.ofFinite E
  have hs := G.orderedIncidenceMinor_sq_eq_rootedForestIndicator P hc S e
  rw [ite_eq_right h] at hs
  rw [pow_two] at hs
  exact (mul_eq_zero.mp hs).elim id id

/-- Nonforest ordered incidence minors vanish over every commutative ring. -/
theorem Network.orderedIncidenceMinor_eq_zero_of_not_rootedForest_ring
    {R : Type*} [CommRing R]
    [Fintype V] [LinearOrder V] [Finite E] [DecidableEq E]
    {m : ℕ} (G : Network V E) (P : Finset V)
    (hc : Pᶜ.card = m) (S : Finset E) (e : Fin m ≃ ↥S)
    (h : ¬ (G.restrictEdges S).IsRootedForest P) :
    ((G.incidence R).submatrix (Pᶜ.orderEmbOfFin hc)
      (fun i => (e i).val)).det = 0 := by
  let := Fintype.ofFinite E
  rw [← G.orderedIncidenceMinor_det_intCast P hc (fun i => (e i).val),
    G.orderedIncidenceMinor_eq_zero_of_not_rootedForest P hc S e h,
    Int.cast_zero]

end Theorie.Reseaux
