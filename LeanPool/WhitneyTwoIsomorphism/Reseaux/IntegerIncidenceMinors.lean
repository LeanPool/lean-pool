/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import LeanPool.WhitneyTwoIsomorphism.Fondations.ComplementaryMinorSigns
public import LeanPool.WhitneyTwoIsomorphism.Reseaux.NetworkRelabelling
public import LeanPool.WhitneyTwoIsomorphism.Reseaux.WeightedMatrixTree
public import LeanPool.WhitneyTwoIsomorphism.Graphes.GroundedIncidenceLattices

/-! # Integer incidence minors -/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

open scoped BigOperators Matrix

namespace Theorie.Reseaux

variable {V E : Type*}

section IntegerMinors

variable [Fintype V] [DecidableEq V] [DecidableEq E]

/-- The square of an integer incidence minor is the rooted-forest indicator. -/
theorem Network.incidenceMinor_sq_eq_rootedForestIndicator
    (G : Network V E) (P : Finset V)
    (s : {s : Finset E // s.card = Fintype.card {v : V // v ∉ P}}) :
    ((G.reducedIncidence P ℤ).submatrix id (subsetIndexMap s)).det ^ 2 =
      (by classical exact if (G.restrictEdges s.val).IsRootedForest P then (1 : ℤ) else 0) := by
  classical
  rw [← G.reducedLaplacian_restrictEdges_det_eq_minor_sq P ℤ s,
    G.reducedLaplacian_restrictEdges_det_eq_indicator P s]
  have hf : (G.restrictEdges s.val).IsRootedForest P ↔
      (G.restrictEdges s.val).ReachesBoundary P := by
    rw [(G.restrictEdges s.val).isRootedForest_iff_reachesBoundary_card P]
    have hc : Fintype.card ↥s.val = Fintype.card {v : V // v ∉ P} := by
      rw [Fintype.card_coe]
      exact s.property
    simp [hc]
  rw [hf]

/-- C1: a non-forest selection has zero integer incidence minor. -/
theorem Network.incidenceMinor_eq_zero_of_not_rootedForest
    (G : Network V E) (P : Finset V)
    (s : {s : Finset E // s.card = Fintype.card {v : V // v ∉ P}})
    (h : ¬ (G.restrictEdges s.val).IsRootedForest P) :
    ((G.reducedIncidence P ℤ).submatrix id (subsetIndexMap s)).det = 0 := by
  classical
  have hs := G.incidenceMinor_sq_eq_rootedForestIndicator P s
  rw [ite_eq_right h] at hs
  rw [pow_two] at hs
  exact (mul_eq_zero.mp hs).elim id id

/-- C2: a rooted-forest incidence minor has sign plus or minus one. -/
theorem Network.incidenceMinor_eq_one_or_neg_one_of_rootedForest
    (G : Network V E) (P : Finset V)
    (s : {s : Finset E // s.card = Fintype.card {v : V // v ∉ P}})
    (h : (G.restrictEdges s.val).IsRootedForest P) :
    ((G.reducedIncidence P ℤ).submatrix id (subsetIndexMap s)).det = 1 ∨
    ((G.reducedIncidence P ℤ).submatrix id (subsetIndexMap s)).det = -1 := by
  classical
  have hs := G.incidenceMinor_sq_eq_rootedForestIndicator P s
  rw [ite_eq_left h] at hs
  have hp : (((G.reducedIncidence P ℤ).submatrix id (subsetIndexMap s)).det - 1) *
      (((G.reducedIncidence P ℤ).submatrix id (subsetIndexMap s)).det + 1) = 0 := by
    nlinarith only [hs]
  rcases mul_eq_zero.mp hp with h1 | h2
  · left; omega
  · right; omega

end IntegerMinors

/-- Ordered incidence minors are reindexed reduced incidence matrices. -/
theorem Network.orderedIncidenceMinor_eq_reducedIncidence_submatrix
    {R : Type*} [Ring R] [Fintype V] [LinearOrder V]
    {m : ℕ} (G : Network V E) (P : Finset V)
    (hc : Pᶜ.card = m) (e : Fin m ≃ E) :
    (G.incidence R).submatrix (Pᶜ.orderEmbOfFin hc) e =
      (G.reducedIncidence P R).submatrix (orderedComplementEquiv P hc) e := by
  ext i j
  rfl

/-- The ordered incidence minor has the same squared determinant as the subtype-indexed minor. -/
theorem Network.orderedIncidenceMinor_sq_eq_rootedForestIndicator [Finite E]
    [Fintype V] [LinearOrder V] [DecidableEq E]
    {m : ℕ} (G : Network V E) (P : Finset V)
    (hc : Pᶜ.card = m) (S : Finset E) (e : Fin m ≃ ↥S) :
    ((G.incidence ℤ).submatrix (Pᶜ.orderEmbOfFin hc)
      (fun i => (e i).val)).det ^ 2 =
      (by classical exact if (G.restrictEdges S).IsRootedForest P then (1 : ℤ) else 0) := by
  classical
  let := Fintype.ofFinite E
  let a := orderedComplementEquiv P hc
  have hs : S.card = Fintype.card {v : V // v ∉ P} := by
    calc
      S.card = Fintype.card ↥S := by simp
      _ = Fintype.card (Fin m) := (Fintype.card_congr e).symm
      _ = Fintype.card {v : V // v ∉ P} := Fintype.card_congr a
  let s : {s : Finset E // s.card = Fintype.card {v : V // v ∉ P}} := ⟨S, hs⟩
  let b := e.trans (subsetIndexEquiv s).symm
  let M := (G.reducedIncidence P ℤ).submatrix id (subsetIndexMap s)
  have he : (G.incidence ℤ).submatrix (Pᶜ.orderEmbOfFin hc)
      (fun i => (e i).val) = M.submatrix a b := by
    ext i j
    change G.incidence ℤ (Pᶜ.orderEmbOfFin hc i) (e j).val =
      G.incidence ℤ (a i).val (subsetIndexMap s (b j))
    rw [orderedComplementEquiv_val]
    have hb : subsetIndexMap s (b j) = (e j).val := by
      simp [subsetIndexMap, b]
    rw [hb]
  rw [he, det_submatrix_equiv_sq]
  exact G.incidenceMinor_sq_eq_rootedForestIndicator P s

/-- The ordered incidence determinant of a rooted forest is unimodular. -/
theorem Network.orderedIncidenceMinor_sq_eq_one
    [Fintype V] [LinearOrder V] [Fintype E] [DecidableEq E]
    {m : ℕ} (G : Network V E) (P : Finset V)
    (hc : Pᶜ.card = m) (e : Fin m ≃ E)
    (h : G.IsRootedForest P) :
    ((G.incidence ℤ).submatrix (Pᶜ.orderEmbOfFin hc) e).det ^ 2 = 1 := by
  classical
  let u : Fin m ≃ ↥(Finset.univ : Finset E) :=
    e.trans { toFun := fun x => ⟨x, Finset.mem_univ x⟩
              invFun := Subtype.val
              left_inv := fun _ => rfl
              right_inv := fun _ => Subtype.ext rfl }
  have hr : (G.restrictEdges (Finset.univ : Finset E)).IsRootedForest P := by
    let b : ↥(Finset.univ : Finset E) ≃ E :=
      { toFun := Subtype.val
        invFun := fun x => ⟨x, Finset.mem_univ x⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => rfl }
    change (G.reindexEdges b).IsRootedForest P
    exact (G.isRootedForest_reindexEdges_iff b P).mpr h
  have hi := G.orderedIncidenceMinor_sq_eq_rootedForestIndicator P hc Finset.univ u
  rw [ite_eq_left hr] at hi
  exact hi

end Theorie.Reseaux
