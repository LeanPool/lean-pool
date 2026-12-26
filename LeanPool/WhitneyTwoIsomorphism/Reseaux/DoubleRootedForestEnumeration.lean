/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import LeanPool.WhitneyTwoIsomorphism.Reseaux.SignedIncidenceMinors
public import LeanPool.WhitneyTwoIsomorphism.Reseaux.WeightedMatrixTree

/-! # Signed enumeration of double-rooted spanning forests -/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

open scoped BigOperators Matrix

namespace Theorie.Reseaux

variable {V E R : Type*}
/-- The signed combinatorial coefficient of a selected edge set. -/
noncomputable def Network.doubleRootedForestCoefficient
    [LinearOrder V] [DecidableEq E]
    (G : Network V E) (P Q : Finset V)
    (hc : Q.card = P.card) (S : Finset E) : ℤ := by
  classical
  exact if h : (G.restrictEdges S).IsDoubleRootedForest P Q then
    (Equiv.Perm.sign ((G.restrictEdges S).rootCorrespondencePerm P Q h hc) : ℤ)
  else 0

/-- On a double-rooted forest the coefficient is its matching sign. -/
theorem Network.doubleRootedForestCoefficient_eq_sign
    [LinearOrder V] [DecidableEq E]
    (G : Network V E) (P Q : Finset V)
    (hc : Q.card = P.card) (S : Finset E)
    (h : (G.restrictEdges S).IsDoubleRootedForest P Q) :
    G.doubleRootedForestCoefficient P Q hc S =
      (Equiv.Perm.sign ((G.restrictEdges S).rootCorrespondencePerm P Q h hc) : ℤ) := by
  classical
  simp [Network.doubleRootedForestCoefficient, h]

/-- Edge sets that are not double-rooted forests have zero coefficient. -/
theorem Network.doubleRootedForestCoefficient_eq_zero
    [LinearOrder V] [DecidableEq E]
    (G : Network V E) (P Q : Finset V)
    (hc : Q.card = P.card) (S : Finset E)
    (h : ¬ (G.restrictEdges S).IsDoubleRootedForest P Q) :
    G.doubleRootedForestCoefficient P Q hc S = 0 := by
  classical
  simp [Network.doubleRootedForestCoefficient, h]

/-- The signed weighted sum of double-rooted forests, with zero coefficients outside the forest
family. -/
noncomputable def Network.signedDoubleRootedForestSum
    [LinearOrder V] [Fintype E] [DecidableEq E] [CommRing R]
    (G : Network V E) (P Q : Finset V)
    (hc : Q.card = P.card) (m : ℕ) (c : E → R) : R :=
  ∑ s : {s : Finset E // s.card = Fintype.card (Fin m)},
    (G.doubleRootedForestCoefficient P Q hc s.val : R) *
      edgeSetWeight c s.val

/-- The finite family of spanning forests simultaneously rooted at P and Q. -/
noncomputable def Network.doubleRootedSpanningForests
    [Fintype E] [DecidableEq E]
    (G : Network V E) (P Q : Finset V) : Finset (Finset E) := by
  classical
  exact Finset.univ.filter (fun S => (G.restrictEdges S).IsDoubleRootedForest P Q)

/-- Membership in the double-rooted spanning forest family. -/
theorem Network.mem_doubleRootedSpanningForests
    [Fintype E] [DecidableEq E]
    (G : Network V E) (P Q : Finset V) (S : Finset E) :
    S ∈ G.doubleRootedSpanningForests P Q ↔
      (G.restrictEdges S).IsDoubleRootedForest P Q := by
  classical
  simp [Network.doubleRootedSpanningForests]

/-- Every double-rooted spanning forest has the prescribed number of edges. -/
theorem Network.card_of_mem_doubleRootedSpanningForests
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Network V E) (P Q : Finset V) (S : Finset E)
    (h : S ∈ G.doubleRootedSpanningForests P Q) :
    S.card = Fintype.card {v : V // v ∉ P} ∧
    S.card = Fintype.card {v : V // v ∉ Q} := by
  have hf := (G.mem_doubleRootedSpanningForests P Q S).mp h
  have hp := ((G.restrictEdges S).isRootedForest_iff_reachesBoundary_card P).mp hf.1
  have hq := ((G.restrictEdges S).isRootedForest_iff_reachesBoundary_card Q).mp hf.2
  constructor
  · simpa only [Fintype.card_coe] using hp.2
  · simpa only [Fintype.card_coe] using hq.2

/-- The indexed signed forest sum expressed as a sum over a finite family of edge sets. -/
theorem Network.signedDoubleRootedForestSum_eq_sum_filter_card
    [LinearOrder V] [Fintype E] [DecidableEq E] [CommRing R]
    (G : Network V E) (P Q : Finset V)
    (hc : Q.card = P.card) (m : ℕ) (c : E → R) :
    G.signedDoubleRootedForestSum P Q hc m c =
      ∑ S ∈ (Finset.univ : Finset (Finset E)).filter (fun S => S.card = m),
        (G.doubleRootedForestCoefficient P Q hc S : R) * edgeSetWeight c S := by
  classical
  unfold Network.signedDoubleRootedForestSum
  symm
  exact Finset.sum_subtype
    ((Finset.univ : Finset (Finset E)).filter (fun S => S.card = m))
    (fun S => by simp [Fintype.card_fin])
    (fun S : Finset E => (G.doubleRootedForestCoefficient P Q hc S : R) * edgeSetWeight c S)

/-- Every double-rooted forest belongs to the family of edge sets of complementary cardinality. -/
theorem Network.doubleRootedSpanningForests_subset_filter_card
    [Fintype V] [LinearOrder V] [Fintype E] [DecidableEq E]
    (G : Network V E) (P Q : Finset V) {m : ℕ}
    (hp : Pᶜ.card = m) :
    G.doubleRootedSpanningForests P Q ⊆
      (Finset.univ : Finset (Finset E)).filter (fun S => S.card = m) := by
  classical
  intro S hS
  have hs := (G.card_of_mem_doubleRootedSpanningForests P Q S hS).1
  have ha := Fintype.card_congr (orderedComplementEquiv P hp)
  have hm : S.card = m := by
    rw [hs, ← ha, Fintype.card_fin]
  simp [hm]

/-- Only double-rooted spanning forests contribute to the signed weighted forest sum. -/
theorem Network.signedDoubleRootedForestSum_eq_sum_forests
    [Fintype V] [LinearOrder V] [Fintype E] [DecidableEq E] [CommRing R]
    (G : Network V E) (P Q : Finset V)
    (hc : Q.card = P.card) {m : ℕ}
    (hp : Pᶜ.card = m) (c : E → R) :
    G.signedDoubleRootedForestSum P Q hc m c =
      ∑ S ∈ G.doubleRootedSpanningForests P Q,
        (G.doubleRootedForestCoefficient P Q hc S : R) * edgeSetWeight c S := by
  classical
  rw [G.signedDoubleRootedForestSum_eq_sum_filter_card P Q hc m c]
  symm
  apply Finset.sum_subset (G.doubleRootedSpanningForests_subset_filter_card P Q hp)
  intro S _ hS
  have hn : ¬ (G.restrictEdges S).IsDoubleRootedForest P Q := by
    intro hf
    exact hS ((G.mem_doubleRootedSpanningForests P Q S).mpr hf)
  rw [G.doubleRootedForestCoefficient_eq_zero P Q hc S hn,
    Int.cast_zero, zero_mul]

/-- The signed forest sum expressed explicitly through the canonical root matching permutations. -/
theorem Network.signedDoubleRootedForestSum_eq_sum_matchingSigns
    [Fintype V] [LinearOrder V] [Fintype E] [DecidableEq E] [CommRing R]
    (G : Network V E) (P Q : Finset V)
    (hc : Q.card = P.card) {m : ℕ}
    (hp : Pᶜ.card = m) (c : E → R) :
    G.signedDoubleRootedForestSum P Q hc m c =
      ∑ S : ↥(G.doubleRootedSpanningForests P Q),
        ((Equiv.Perm.sign ((G.restrictEdges S.val).rootCorrespondencePerm P Q
          ((G.mem_doubleRootedSpanningForests P Q S.val).mp S.property) hc) : ℤ) : R) *
        edgeSetWeight c S.val := by
  classical
  rw [G.signedDoubleRootedForestSum_eq_sum_forests P Q hc hp c]
  calc
    _ = ∑ S : ↥(G.doubleRootedSpanningForests P Q),
        (G.doubleRootedForestCoefficient P Q hc S.val : R) * edgeSetWeight c S.val := by
      exact Finset.sum_subtype (G.doubleRootedSpanningForests P Q)
        (fun S => Iff.rfl)
        (fun S => (G.doubleRootedForestCoefficient P Q hc S : R) * edgeSetWeight c S)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro S _
      rw [G.doubleRootedForestCoefficient_eq_sign P Q hc S.val
        ((G.mem_doubleRootedSpanningForests P Q S.val).mp S.property)]

/-- The ordered root matching of a principal forest is the identity permutation. -/
theorem Network.rootCorrespondencePerm_self
    [LinearOrder V] [Fintype E] [DecidableEq E]
    (G : Network V E) (P : Finset V)
    (h : G.IsDoubleRootedForest P P) :
    G.rootCorrespondencePerm P P h rfl = 1 := by
  apply Equiv.ext
  intro i
  apply (P.orderIsoOfFin rfl).injective
  rw [G.rootCorrespondencePerm_spec P P h rfl i]
  change G.rootCorrespondence P P h ((P.orderIsoOfFin rfl) i) =
    (P.orderIsoOfFin rfl) i
  apply G.rootCorrespondence_unique P P h
  exact Relation.ReflTransGen.refl

/-- The matching sign of a principal forest is positive. -/
theorem Network.rootCorrespondencePerm_sign_self
    [LinearOrder V] [Fintype E] [DecidableEq E]
    (G : Network V E) (P : Finset V)
    (h : G.IsDoubleRootedForest P P) :
    (Equiv.Perm.sign (G.rootCorrespondencePerm P P h rfl) : ℤ) = 1 := by
  rw [G.rootCorrespondencePerm_self P h]
  simp

/-- Every principal rooted forest has combinatorial coefficient one. -/
theorem Network.doubleRootedForestCoefficient_self_eq_one
    [LinearOrder V] [DecidableEq E]
    (G : Network V E) (P : Finset V) (S : Finset E)
    (h : (G.restrictEdges S).IsRootedForest P) :
    G.doubleRootedForestCoefficient P P rfl S = 1 := by
  rw [G.doubleRootedForestCoefficient_eq_sign P P rfl S ⟨h, h⟩]
  exact (G.restrictEdges S).rootCorrespondencePerm_sign_self P ⟨h, h⟩

/-- Principal double-rooted forests coincide with the historical rooted forest family. -/
theorem Network.doubleRootedSpanningForests_self
    [Fintype E] [DecidableEq E]
    (G : Network V E) (P : Finset V) :
    G.doubleRootedSpanningForests P P = G.rootedSpanningForests P := by
  classical
  apply Finset.ext
  intro S
  rw [G.mem_doubleRootedSpanningForests P P S, G.mem_rootedSpanningForests P S]
  exact ⟨fun h => h.1, fun h => ⟨h, h⟩⟩

/-- The principal signed forest sum recovers the historical weighted rooted forest sum. -/
theorem Network.signedDoubleRootedForestSum_self
    [Fintype V] [LinearOrder V] [Fintype E] [DecidableEq E] [CommRing R]
    (G : Network V E) (P : Finset V) {m : ℕ}
    (hp : Pᶜ.card = m) (c : E → R) :
    G.signedDoubleRootedForestSum P P rfl m c = G.weightedRootedForestSum P c := by
  classical
  rw [G.signedDoubleRootedForestSum_eq_sum_forests P P rfl hp c,
    G.doubleRootedSpanningForests_self P]
  unfold Network.weightedRootedForestSum
  apply Finset.sum_congr rfl
  intro S hS
  rw [G.doubleRootedForestCoefficient_self_eq_one P S
    ((G.mem_rootedSpanningForests P S).mp hS), Int.cast_one, one_mul]

end Theorie.Reseaux
