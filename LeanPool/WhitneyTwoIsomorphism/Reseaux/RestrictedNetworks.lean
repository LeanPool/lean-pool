/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import LeanPool.WhitneyTwoIsomorphism.Reseaux.DeterminantDirichlet
public import LeanPool.WhitneyTwoIsomorphism.Graphes.IncidenceUnimodular
public import LeanPool.WhitneyTwoIsomorphism.Fondations.CauchyBinetGram

/-! # Edge restrictions and reduced incidence Gram determinants

All vertices are retained, including isolated vertices. The restricted edge
index is a subtype, so parallel edges remain distinct. The determinant
expansion does not require boundary reachability. -/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

open scoped BigOperators Matrix

namespace Theorie.Reseaux

variable {V E : Type*}

/-- The spanning network obtained by retaining a finite set of edge indices. -/
def Network.restrictEdges (G : Network V E) (S : Finset E) : Network V ↥S where
  tail e := G.tail e.val
  head e := G.head e.val

/-- Restricting edges selects the corresponding incidence columns. -/
theorem Network.incidence_restrictEdges (G : Network V E) (S : Finset E)
    (R : Type*) [Ring R] :
    (G.restrictEdges S).incidence R =
      (G.incidence R).submatrix id (Subtype.val : ↥S → E) := by
  ext v e
  rfl

/-- The incidence matrix with the boundary rows removed. -/
noncomputable def Network.reducedIncidence (G : Network V E) (B : Finset V)
    (R : Type*) [Ring R] : Matrix {v : V // v ∉ B} E R :=
  (G.incidence R).submatrix Subtype.val id

/-- Edge restriction and boundary row restriction commute. -/
theorem Network.reducedIncidence_restrictEdges (G : Network V E)
    (B : Finset V) (S : Finset E) (R : Type*) [Ring R] :
    (G.restrictEdges S).reducedIncidence B R =
      (G.reducedIncidence B R).submatrix id (Subtype.val : ↥S → E) := by
  ext v e
  rfl

/-- The reduced Laplacian is the Gram matrix of the reduced incidence. -/
theorem Network.reducedLaplacian_eq_reducedIncidence_gram [Fintype E]
    (G : Network V E) (B : Finset V) (R : Type*) [Ring R] :
    G.reducedLaplacian B R = G.reducedIncidence B R * (G.reducedIncidence B R)ᵀ := by
  ext v w
  rfl

/-- The Gram summand on an edge subset is the reduced Laplacian of the
    spanning network on that subset. -/
theorem Network.reducedLaplacian_restrictEdges_eq_gram (G : Network V E)
    (B : Finset V) (S : Finset E) (R : Type*) [Ring R] :
    (G.restrictEdges S).reducedLaplacian B R =
      ((G.reducedIncidence B R).submatrix id (Subtype.val : ↥S → E)) *
        ((G.reducedIncidence B R).submatrix id (Subtype.val : ↥S → E))ᵀ := by
  rw [Network.reducedLaplacian_eq_reducedIncidence_gram,
    Network.reducedIncidence_restrictEdges]

/-- Removing boundary rows preserves total unimodularity. -/
theorem Network.reducedIncidence_isTotallyUnimodular (G : Network V E)
    (B : Finset V) : (G.reducedIncidence B ℤ).IsTotallyUnimodular :=
  Matrix.IsTotallyUnimodular.submatrix Subtype.val id G.incidence_isTotallyUnimodular

section Determinants

variable [Fintype V] [DecidableEq V] [DecidableEq E]

omit [DecidableEq E] in
/-- When the edge subset has the size of the interior, its reduced
    Laplacian determinant is the square of the corresponding incidence minor. -/
theorem Network.reducedLaplacian_restrictEdges_det_eq_minor_sq
    (G : Network V E) (B : Finset V) (R : Type*) [CommRing R]
    (s : {s : Finset E // s.card = Fintype.card {v : V // v ∉ B}}) :
    ((G.restrictEdges s.val).reducedLaplacian B R).det =
      ((G.reducedIncidence B R).submatrix id (subsetIndexMap s)).det ^ 2 := by
  classical
  rw [G.reducedLaplacian_restrictEdges_eq_gram B s.val R]
  exact (minor_sq_eq_gram_subset (G.reducedIncidence B R) s).symm

omit [DecidableEq E] in
/-- Cauchy–Binet for the reduced Laplacian: sum over spanning edge restrictions
    with as many edges as interior vertices. No connectivity is required. -/
theorem Network.reducedLaplacian_det_eq_sum_restrictEdges [Fintype E]
    (G : Network V E) (B : Finset V) (R : Type*) [CommRing R] :
    (G.reducedLaplacian B R).det =
      ∑ s : {s : Finset E // s.card = Fintype.card {v : V // v ∉ B}},
        ((G.restrictEdges s.val).reducedLaplacian B R).det := by
  classical
  rw [G.reducedLaplacian_eq_reducedIncidence_gram B R,
    det_mul_transpose_eq_sum_gramSubsets]
  apply Finset.sum_congr rfl
  intro s _
  rw [G.reducedLaplacian_restrictEdges_eq_gram B s.val R]

end Determinants

end Theorie.Reseaux
