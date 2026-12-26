/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import LeanPool.WhitneyTwoIsomorphism.Fondations.AugmentedColumns
public import LeanPool.WhitneyTwoIsomorphism.Graphes.DoubleRootedForests
public import LeanPool.WhitneyTwoIsomorphism.Graphes.GroundedIncidenceLattices

/-! # Augmented incidence determinants -/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

open scoped BigOperators Matrix

namespace Theorie.Reseaux

variable {V E : Type*}
/-- Connected replacements of root columns differ by integral incidence combinations. -/
theorem Network.vertexUnitColumns_eq_add_incidence_mul
    {J : Type*} [Fintype E] [DecidableEq V]
    (G : Network V E) (p q : J → V)
    (h : ∀ j, G.Reaches (p j) (q j)) :
    ∃ X : Matrix E J ℤ,
      vertexUnitColumns p = vertexUnitColumns q + G.incidence ℤ * X := by
  classical
  choose x hx using fun j => G.incidence_image_source_difference (h j)
  let X : Matrix E J ℤ := fun e j => x j e
  refine ⟨X, ?_⟩
  ext v j
  have hj := congrFun (hx j) v
  change (∑ e : E, G.incidence ℤ v e * x j e) =
    (if p j = v then (1 : ℤ) else 0) - (if q j = v then 1 else 0) at hj
  change (if p j = v then (1 : ℤ) else 0) =
    (if q j = v then 1 else 0) + ∑ e : E, G.incidence ℤ v e * x j e
  rw [hj]
  ring

/-- C4: replacing root columns by connected vertex columns preserves the augmented determinant. -/
theorem Network.det_augmentedIncidence_eq_of_reaches
    {J : Type*} [Fintype E] [DecidableEq E] [Fintype J] [DecidableEq J] [DecidableEq V]
    (G : Network V E) (a : E ⊕ J ≃ V) (p q : J → V)
    (h : ∀ j, G.Reaches (p j) (q j)) :
    (augmentedColumns ((G.incidence ℤ).submatrix a id)
      ((vertexUnitColumns (R := ℤ) p).submatrix a id)).det =
    (augmentedColumns ((G.incidence ℤ).submatrix a id)
      ((vertexUnitColumns (R := ℤ) q).submatrix a id)).det := by
  obtain ⟨X, hX⟩ := G.vertexUnitColumns_eq_add_incidence_mul p q h
  have he : (vertexUnitColumns (R := ℤ) p).submatrix a id =
      (vertexUnitColumns (R := ℤ) q).submatrix a id +
        (G.incidence ℤ).submatrix a id * X := by
    ext i j
    have hh := congrArg (fun M : Matrix V J ℤ => M (a i) j) hX
    simpa only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.mul_apply, id_eq] using hh
  rw [he, det_augmentedColumns_add_mul]

/-- Connected root replacements preserve the augmented incidence determinant in finite ordinal
coordinates. -/
theorem Network.det_finAugmentedIncidence_eq_of_reaches
    {m k : ℕ} [Finite E] [DecidableEq V]
    (G : Network V E) (a : Fin (m + k) ≃ V) (e : Fin m ≃ E)
    (p q : Fin k → V) (h : ∀ j, G.Reaches (p j) (q j)) :
    (finAugmentedColumns ((G.incidence ℤ).submatrix a e)
      ((vertexUnitColumns (R := ℤ) p).submatrix a id)).det =
    (finAugmentedColumns ((G.incidence ℤ).submatrix a e)
      ((vertexUnitColumns (R := ℤ) q).submatrix a id)).det := by
  classical
  let := Fintype.ofFinite E
  obtain ⟨X, hX⟩ := G.vertexUnitColumns_eq_add_incidence_mul p q h
  have he : (vertexUnitColumns (R := ℤ) p).submatrix a id =
      (vertexUnitColumns (R := ℤ) q).submatrix a id +
        (G.incidence ℤ).submatrix a e * X.submatrix e id := by
    ext i j
    have hh := congrArg (fun M : Matrix V (Fin k) ℤ => M (a i) j) hX
    change (vertexUnitColumns (R := ℤ) p) (a i) j =
      (vertexUnitColumns (R := ℤ) q) (a i) j +
        ∑ l : Fin m, G.incidence ℤ (a i) (e l) * X (e l) j
    change (vertexUnitColumns (R := ℤ) p) (a i) j =
      (vertexUnitColumns (R := ℤ) q) (a i) j +
        ∑ l : E, G.incidence ℤ (a i) l * X l j at hh
    rw [Fintype.sum_equiv e (fun l : Fin m => G.incidence ℤ (a i) (e l) * X (e l) j)
      (fun l : E => G.incidence ℤ (a i) l * X l j) (fun _ => rfl)]
    exact hh
  rw [he, det_finAugmentedColumns_add_mul]

/-- Connected root replacements followed by a permutation contribute exactly its sign. -/
theorem Network.det_finAugmentedIncidence_eq_sign_of_reaches_perm
    {m k : ℕ} [Finite E] [DecidableEq V]
    (G : Network V E) (a : Fin (m + k) ≃ V) (e : Fin m ≃ E)
    (p q : Fin k → V) (π : Equiv.Perm (Fin k))
    (h : ∀ j, G.Reaches (p j) (q (π j))) :
    (finAugmentedColumns ((G.incidence ℤ).submatrix a e)
      ((vertexUnitColumns (R := ℤ) p).submatrix a id)).det =
      (Equiv.Perm.sign π : ℤ) *
        (finAugmentedColumns ((G.incidence ℤ).submatrix a e)
          ((vertexUnitColumns (R := ℤ) q).submatrix a id)).det := by
  let := Fintype.ofFinite E
  rw [G.det_finAugmentedIncidence_eq_of_reaches a e p (q ∘ π) h]
  have hu : (vertexUnitColumns (R := ℤ) (q ∘ π)).submatrix a id =
      ((vertexUnitColumns (R := ℤ) q).submatrix a id).submatrix id π := by
    ext i j
    rfl
  rw [hu, det_finAugmentedColumns_permute_trailing]
  simp

/-- The canonical ordered root correspondence pairs connected vertices. -/
theorem Network.reaches_orderedRootCorrespondence
    [Fintype E] [DecidableEq E] [LinearOrder V]
    (G : Network V E) (P Q : Finset V)
    (h : G.IsDoubleRootedForest P Q) (hc : Q.card = P.card)
    (i : Fin P.card) :
    G.Reaches (P.orderEmbOfFin rfl i)
      (Q.orderEmbOfFin hc (G.rootCorrespondencePerm P Q h hc i)) := by
  have he := G.rootCorrespondencePerm_spec P Q h hc i
  have hr := G.reaches_rootCorrespondence P Q h ((P.orderIsoOfFin rfl) i)
  change G.Reaches (P.orderEmbOfFin rfl i)
    (G.rootCorrespondence P Q h ((P.orderIsoOfFin rfl) i)).val at hr
  rw [← he] at hr
  exact hr

/-- The augmented determinants of a double-rooted forest differ by its canonical matching sign. -/
theorem Network.det_finAugmentedIncidence_eq_rootCorrespondenceSign
    {m : ℕ} [Fintype E] [DecidableEq E] [LinearOrder V]
    (G : Network V E) (P Q : Finset V)
    (h : G.IsDoubleRootedForest P Q) (hc : Q.card = P.card)
    (a : Fin (m + P.card) ≃ V) (e : Fin m ≃ E) :
    (finAugmentedColumns ((G.incidence ℤ).submatrix a e)
      ((vertexUnitColumns (R := ℤ) (P.orderEmbOfFin rfl)).submatrix a id)).det =
      (Equiv.Perm.sign (G.rootCorrespondencePerm P Q h hc) : ℤ) *
        (finAugmentedColumns ((G.incidence ℤ).submatrix a e)
          ((vertexUnitColumns (R := ℤ) (Q.orderEmbOfFin hc)).submatrix a id)).det := by
  exact G.det_finAugmentedIncidence_eq_sign_of_reaches_perm a e
    (P.orderEmbOfFin rfl) (Q.orderEmbOfFin hc)
    (G.rootCorrespondencePerm P Q h hc)
    (G.reaches_orderedRootCorrespondence P Q h hc)

/-- Transport the canonical root matching to an arbitrary common root cardinality. -/
noncomputable def Network.rootCorrespondencePermOfCard
    [Fintype E] [DecidableEq E] [LinearOrder V]
    (G : Network V E) (P Q : Finset V)
    (h : G.IsDoubleRootedForest P Q) {k : ℕ}
    (hp : P.card = k) (hq : Q.card = k) : Equiv.Perm (Fin k) :=
  ((P.orderIsoOfFin hp).toEquiv.trans (G.rootCorrespondence P Q h)).trans
    (Q.orderIsoOfFin hq).toEquiv.symm

/-- The transported root matching pairs vertices in the same component. -/
theorem Network.reaches_rootCorrespondencePermOfCard
    [Fintype E] [DecidableEq E] [LinearOrder V]
    (G : Network V E) (P Q : Finset V)
    (h : G.IsDoubleRootedForest P Q) {k : ℕ}
    (hp : P.card = k) (hq : Q.card = k) (i : Fin k) :
    G.Reaches (P.orderEmbOfFin hp i)
      (Q.orderEmbOfFin hq (G.rootCorrespondencePermOfCard P Q h hp hq i)) := by
  have hr := G.reaches_rootCorrespondence P Q h ((P.orderIsoOfFin hp) i)
  have he : (Q.orderIsoOfFin hq) (G.rootCorrespondencePermOfCard P Q h hp hq i) =
      G.rootCorrespondence P Q h ((P.orderIsoOfFin hp) i) := by
    simp [Network.rootCorrespondencePermOfCard]
  rw [← he] at hr
  exact hr

/-- Transport to a common cardinality preserves the canonical matching sign. -/
theorem Network.rootCorrespondencePermOfCard_sign
    [Fintype E] [DecidableEq E] [LinearOrder V]
    (G : Network V E) (P Q : Finset V)
    (h : G.IsDoubleRootedForest P Q) {k : ℕ}
    (hp : P.card = k) (hq : Q.card = k) :
    Equiv.Perm.sign (G.rootCorrespondencePermOfCard P Q h hp hq) =
      Equiv.Perm.sign (G.rootCorrespondencePerm P Q h (hq.trans hp.symm)) := by
  subst k
  rfl

end Theorie.Reseaux
