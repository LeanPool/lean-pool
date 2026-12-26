/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import LeanPool.WhitneyTwoIsomorphism.Fondations.RootPairSigns
public import LeanPool.WhitneyTwoIsomorphism.Reseaux.WeightedAllMinorsCompatibility

/-! # Root-pair correspondence and forest signs -/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

open scoped BigOperators Matrix

namespace Theorie.Reseaux

variable {E R : Type*}
/-- E1. The two non-common roots must correspond to one another. -/
theorem Network.rootCorrespondence_pair_other
    {V : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Network V E) (g i j : V) (hi : i ≠ g)
    (h : G.IsDoubleRootedForest {g, i} {g, j}) :
    G.rootCorrespondence {g, i} {g, j} h ⟨i, by simp⟩ =
      ⟨j, by simp⟩ := by
  let q := G.rootCorrespondence {g, i} {g, j} h ⟨i, by simp⟩
  have hq : q.val = g ∨ q.val = j := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using q.property
  have hng : q.val ≠ g := by
    intro he
    have heq : q = (⟨g, by simp⟩ : ↥({g, j} : Finset V)) := Subtype.ext he
    have heq2 : G.rootCorrespondence {g, i} {g, j} h ⟨i, by simp⟩ =
        G.rootCorrespondence {g, i} {g, j} h ⟨g, by simp⟩ := by
      rw [G.rootCorrespondence_common {g, i} {g, j} h ⟨g, by simp⟩ (by simp)]
      exact heq
    exact hi (congrArg Subtype.val ((G.rootCorrespondence {g, i} {g, j} h).injective heq2))
  exact Subtype.ext (hq.resolve_left hng)

/-- E1. The non-common roots lie in the same forest component. -/
theorem Network.reaches_pair_other
    {V : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Network V E) (g i j : V) (hi : i ≠ g)
    (h : G.IsDoubleRootedForest {g, i} {g, j}) :
    G.Reaches i j := by
  have hr := G.reaches_rootCorrespondence {g, i} {g, j} h ⟨i, by simp⟩
  rw [G.rootCorrespondence_pair_other g i j hi h] at hr
  exact hr

/-- The canonical matching transports the rank of the common root. -/
theorem Network.rootCorrespondencePermOfCard_pair_common
    {V : Type*} [LinearOrder V] [Fintype E] [DecidableEq E]
    (G : Network V E) (g i j : V) (hi : i ≠ g) (hj : j ≠ g)
    (h : G.IsDoubleRootedForest {g, i} {g, j}) :
    G.rootCorrespondencePermOfCard {g, i} {g, j} h
      (rootPair_card g i hi) (rootPair_card g j hj)
      (if g < i then 0 else 1) = (if g < j then 0 else 1) := by
  apply (({g, j} : Finset V).orderEmbOfFin (rootPair_card g j hj)).injective
  rw [rootPair_orderEmb_common g j hj]
  have hr := G.reaches_rootCorrespondencePermOfCard {g, i} {g, j} h
    (rootPair_card g i hi) (rootPair_card g j hj)
    (if g < i then 0 else 1)
  rw [rootPair_orderEmb_common g i hi] at hr
  have hm := Finset.orderEmbOfFin_mem ({g, j} : Finset V)
    (rootPair_card g j hj)
    (G.rootCorrespondencePermOfCard {g, i} {g, j} h
      (rootPair_card g i hi) (rootPair_card g j hj)
      (if g < i then 0 else 1))
  exact (h.2.2.1 g (by simp) _ hm hr).symm

/-- E1. The matching sign for two root pairs sharing a common root depends only on their order. -/
theorem Network.rootCorrespondencePerm_pair_sign
    {V : Type*} [LinearOrder V] [Fintype E] [DecidableEq E]
    (G : Network V E) (g i j : V) (hi : i ≠ g) (hj : j ≠ g)
    (h : G.IsDoubleRootedForest {g, i} {g, j}) :
    (Equiv.Perm.sign (G.rootCorrespondencePerm {g, i} {g, j} h
      ((rootPair_card g j hj).trans (rootPair_card g i hi).symm)) : ℤ) =
      if (g < i ↔ g < j) then 1 else -1 := by
  rw [← G.rootCorrespondencePermOfCard_sign {g, i} {g, j} h
    (rootPair_card g i hi) (rootPair_card g j hj)]
  rw [finTwoPerm_sign_of_apply _ _ _
    (G.rootCorrespondencePermOfCard_pair_common g i j hi hj h)]
  by_cases hgi : g < i <;> by_cases hgj : g < j <;> simp [hgi, hgj]

/-- E1. The all-minors signs combine to the grounded cofactor sign. -/
theorem Network.groundedRootPair_sign_compensation
    [Fintype E] [DecidableEq E] {n : ℕ}
    (G : Network (Fin (n + 1)) E) (g : Fin (n + 1)) (a b : Fin n)
    (h : G.IsDoubleRootedForest {g, g.succAbove a} {g, g.succAbove b}) :
    deletedPositionSign {g, g.succAbove a} {g, g.succAbove b} *
      (Equiv.Perm.sign (G.rootCorrespondencePerm {g, g.succAbove a}
        {g, g.succAbove b} h
        ((rootPair_card g (g.succAbove b) (Fin.succAbove_ne g b)).trans
          (rootPair_card g (g.succAbove a) (Fin.succAbove_ne g a)).symm)) : ℤ) =
      (-1 : ℤ) ^ (a.val + b.val) := by
  rw [deletedPositionSign_pair g (g.succAbove a) (g.succAbove b)
    (Fin.succAbove_ne g a) (Fin.succAbove_ne g b),
    G.rootCorrespondencePerm_pair_sign g (g.succAbove a) (g.succAbove b)
      (Fin.succAbove_ne g a) (Fin.succAbove_ne g b) h,
    succAbove_val_eq_add_indicator g a, succAbove_val_eq_add_indicator g b]
  by_cases ha : g < g.succAbove a <;> by_cases hb : g < g.succAbove b
  · simpa [ha, hb] using rootPair_sign_compensation a.val b.val true true
  · simpa [ha, hb] using rootPair_sign_compensation a.val b.val true false
  · simpa [ha, hb] using rootPair_sign_compensation a.val b.val false true
  · simp [ha, hb]

end Theorie.Reseaux
