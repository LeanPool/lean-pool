/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import LeanPool.WhitneyTwoIsomorphism.Fondations.WeightedCauchyBinet
public import LeanPool.WhitneyTwoIsomorphism.Reseaux.WeightedForestEnumeration
public import LeanPool.WhitneyTwoIsomorphism.Reseaux.WeightedLaplacian

/-! # Weighted matrix-tree theorems — IX.J.2 -/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

open scoped BigOperators Matrix

namespace Theorie.Reseaux

section Networks

variable {V E R : Type*} [CommRing R]

/-- Weighted reduced determinants as sums over spanning edge restrictions. -/
theorem Network.weightedReducedLaplacian_det_eq_sum_restrictEdges
    [Fintype V] [DecidableEq V] [Fintype E]
    (G : Network V E) (B : Finset V) (c : E → R) :
    (G.weightedReducedLaplacian B c).det =
      ∑ s : {s : Finset E // s.card = Fintype.card {v : V // v ∉ B}},
        ((G.restrictEdges s.val).reducedLaplacian B R).det *
          edgeSetWeight c s.val := by
  classical
  rw [G.weightedReducedLaplacian_eq_gram B c,
    det_mul_diagonal_mul_transpose_eq_sum_gramSubsets]
  apply Finset.sum_congr rfl
  intro s _
  rw [G.reducedLaplacian_restrictEdges_eq_gram B s.val R]

end Networks

section Indicators

variable {V E R : Type*} [CommRing R]

/-- The historical integer indicator is valid over every commutative ring. -/
theorem Network.reducedLaplacian_restrictEdges_det_eq_indicator_ring
    [Fintype V] [DecidableEq V]
    (G : Network V E) (B : Finset V)
    (s : {s : Finset E // s.card = Fintype.card {v : V // v ∉ B}}) :
    ((G.restrictEdges s.val).reducedLaplacian B R).det =
      (by classical exact if (G.restrictEdges s.val).ReachesBoundary B then 1 else 0) := by
  classical
  let f : ℤ →+* R := Int.castRingHom R
  have hm : ((G.restrictEdges s.val).reducedLaplacian B ℤ).map f =
      (G.restrictEdges s.val).reducedLaplacian B R :=
    (G.restrictEdges s.val).reducedLaplacian_map B f
  rw [← hm]
  change (f.mapMatrix ((G.restrictEdges s.val).reducedLaplacian B ℤ)).det = _
  rw [← RingHom.map_det,
    G.reducedLaplacian_restrictEdges_det_eq_indicator B s]
  split_ifs <;> simp

end Indicators

section Kirchhoff

variable {V E R : Type*} [Fintype V] [DecidableEq V]
variable [Fintype E] [DecidableEq E] [CommRing R]

/-- C1. Weighted principal-minor matrix-tree theorem. -/
theorem Network.weightedReducedLaplacian_det_eq_rootedForestSum
    (G : Network V E) (B : Finset V) (c : E → R) :
    (G.weightedReducedLaplacian B c).det = G.weightedRootedForestSum B c := by
  classical
  rw [G.weightedReducedLaplacian_det_eq_sum_restrictEdges B c,
    ← G.sum_rootedEdgeSelections_weight_eq_rootedForestSum B c]
  unfold Network.rootedEdgeSelections
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro s _
  rw [G.reducedLaplacian_restrictEdges_det_eq_indicator_ring B s]
  split_ifs <;> simp

/-- C2. Weighted Kirchhoff matrix-tree theorem. -/
theorem Network.weightedReducedLaplacian_singleton_det_eq_spanningTreeSum
    (G : Network V E) (b : V) (c : E → R) :
    (G.weightedReducedLaplacian {b} c).det = G.weightedSpanningTreeSum b c := by
  rw [G.weightedSpanningTreeSum_eq_rootedForestSum,
    G.weightedReducedLaplacian_det_eq_rootedForestSum]

/-- C3. Unit weights recover the historical forest cardinality formula. -/
theorem Network.reducedLaplacian_det_eq_rootedForestCard_ring
    (G : Network V E) (B : Finset V) :
    (G.reducedLaplacian B R).det = ((G.rootedSpanningForests B).card : R) := by
  rw [← G.weightedReducedLaplacian_one B R,
    G.weightedReducedLaplacian_det_eq_rootedForestSum,
    G.weightedRootedForestSum_one]

/-- C3. Unit weights recover the historical spanning tree cardinality formula. -/
theorem Network.reducedLaplacian_singleton_det_eq_spanningTreeCard_ring
    (G : Network V E) (b : V) :
    (G.reducedLaplacian {b} R).det = ((G.spanningTrees b).card : R) := by
  rw [← G.weightedReducedLaplacian_one {b} R,
    G.weightedReducedLaplacian_singleton_det_eq_spanningTreeSum,
    G.weightedSpanningTreeSum_one]

omit [DecidableEq E] in
/-- C4. Missing the boundary forces the weighted determinant to vanish. -/
theorem Network.weightedReducedLaplacian_det_eq_zero_of_not_reachesBoundary
    (G : Network V E) (B : Finset V) (c : E → R)
    (h : ¬ G.ReachesBoundary B) :
    (G.weightedReducedLaplacian B c).det = 0 := by
  classical
  rw [G.weightedReducedLaplacian_det_eq_rootedForestSum]
  unfold Network.weightedRootedForestSum
  apply Finset.sum_eq_zero
  intro A hA
  exfalso
  apply h
  have hf := (G.mem_rootedSpanningForests B A).mp hA
  intro v
  obtain ⟨b, hb, hvb⟩ := hf.1 v
  exact ⟨b, hb, G.reaches_of_restrictEdges A hvb⟩

end Kirchhoff

end Theorie.Reseaux
