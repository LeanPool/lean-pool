/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import LeanPool.WhitneyTwoIsomorphism.Graphes.EuclideanIncidenceLattices
public import LeanPool.WhitneyTwoIsomorphism.Graphes.GraphicTreeBases
public import LeanPool.WhitneyTwoIsomorphism.Reseaux.TwoComponentForestSeparation
public import LeanPool.WhitneyTwoIsomorphism.Graphes.TreeDuality
public import LeanPool.WhitneyTwoIsomorphism.Reseaux.RootedSelections
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Fundamental Integral Bases -/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

noncomputable section

namespace Theorie.Reseaux

open Theorie
open scoped BigOperators Matrix

section TreeIncidence

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- The index type of the grounded incidence rows. -/
abbrev GroundIndex (b : V) := {v : V // v ∉ ({b} : Finset V)}

theorem groundIndex_card (b : V) :
    Fintype.card (GroundIndex b) = Fintype.card V - 1 := by
  simpa only [GroundIndex, Finset.mem_singleton, Fintype.card_subtype_eq] using
    (Fintype.card_subtype_compl (fun v : V => v = b))

/-- A spanning tree has exactly as many edges as grounded incidence rows. -/
theorem spanningTree_card_groundIndex (G : Network V E) (b : V)
    (T : Finset E) (hT : T ∈ G.spanningTrees b) :
    T.card = Fintype.card (GroundIndex b) := by
  rw [groundIndex_card]
  exact ((G.mem_spanningTrees_iff_reaches_card b T).mp hT).2

/-- Historical subset enumeration applied to a spanning tree. -/
def treeIndexEquiv (G : Network V E) (b : V)
    (T : Finset E) (hT : T ∈ G.spanningTrees b) : GroundIndex b ≃ ↥T :=
  subsetIndexEquiv ⟨T, spanningTree_card_groundIndex G b T hT⟩

/-- Square reduced incidence matrix on the spanning tree. -/
def treeIncidence (G : Network V E) (b : V)
    (T : Finset E) (hT : T ∈ G.spanningTrees b) :
    Matrix (GroundIndex b) (GroundIndex b) ℤ :=
  (G.reducedIncidence {b} ℤ).submatrix id
    (subsetIndexMap ⟨T, spanningTree_card_groundIndex G b T hT⟩)

end TreeIncidence

section TreeUnimodularity

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- The square of the determinant of a spanning-tree incidence minor is one. -/
theorem treeIncidence_det_sq (G : Network V E) (b : V)
    (T : Finset E) (hT : T ∈ G.spanningTrees b) :
    (treeIncidence G b T hT).det ^ 2 = 1 := by
  classical
  let s : {s : Finset E // s.card = Fintype.card (GroundIndex b)} :=
    ⟨T, spanningTree_card_groundIndex G b T hT⟩
  have hr : (G.restrictEdges T).ReachesBoundary {b} := by
    intro v
    exact ⟨b, Finset.mem_singleton_self b, ((G.mem_spanningTrees b T).mp hT).1 v⟩
  have hi := G.reducedLaplacian_restrictEdges_det_eq_indicator {b} s
  have hd := G.reducedLaplacian_restrictEdges_det_eq_minor_sq {b} ℤ s
  change ((G.restrictEdges T).reducedLaplacian {b} ℤ).det =
    (if (G.restrictEdges T).ReachesBoundary {b} then 1 else 0) at hi
  rw [ite_eq_left hr] at hi
  change ((G.restrictEdges T).reducedLaplacian {b} ℤ).det =
    (treeIncidence G b T hT).det ^ 2 at hd
  exact hd.symm.trans hi

theorem treeIncidence_det_sign (G : Network V E) (b : V)
    (T : Finset E) (hT : T ∈ G.spanningTrees b) :
    (treeIncidence G b T hT).det = 1 ∨
      (treeIncidence G b T hT).det = -1 := by
  have h := treeIncidence_det_sq G b T hT
  have hz : ((treeIncidence G b T hT).det - 1) *
      ((treeIncidence G b T hT).det + 1) = 0 := by
    nlinarith only [h]
  rcases mul_eq_zero.mp hz with h₁ | h₂
  · left
    omega
  · right
    omega

theorem treeIncidence_det_isUnit (G : Network V E) (b : V)
    (T : Finset E) (hT : T ∈ G.spanningTrees b) :
    IsUnit (treeIncidence G b T hT).det :=
  Int.isUnit_iff.mpr (treeIncidence_det_sign G b T hT)

/-- The inverse of the tree incidence matrix, over the integers. -/
def treeIncidenceInverse (G : Network V E) (b : V)
    (T : Finset E) (hT : T ∈ G.spanningTrees b) :
    Matrix (GroundIndex b) (GroundIndex b) ℤ :=
  (treeIncidence G b T hT)⁻¹

theorem treeIncidence_mul_inverse (G : Network V E) (b : V)
    (T : Finset E) (hT : T ∈ G.spanningTrees b) :
    treeIncidence G b T hT * treeIncidenceInverse G b T hT = 1 :=
  Matrix.mul_nonsing_inv _ (treeIncidence_det_isUnit G b T hT)

theorem treeIncidence_inverse_mul (G : Network V E) (b : V)
    (T : Finset E) (hT : T ∈ G.spanningTrees b) :
    treeIncidenceInverse G b T hT * treeIncidence G b T hT = 1 :=
  Matrix.nonsing_inv_mul _ (treeIncidence_det_isUnit G b T hT)

end TreeUnimodularity

section FundamentalMatrix

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- The indices of edges outside the spanning tree. -/
abbrev CotreeIndex (T : Finset E) := {e : E // e ∉ T}

/-- Reduced incidence restricted to edges outside the spanning tree. -/
def cotreeIncidence (G : Network V E) (b : V) (T : Finset E) :
    Matrix (GroundIndex b) (CotreeIndex T) ℤ :=
  (G.reducedIncidence {b} ℤ).submatrix id Subtype.val

/-- Integral fundamental matrix associated with a spanning tree. -/
def fundamentalMatrix (G : Network V E) (b : V)
    (T : Finset E) (hT : T ∈ G.spanningTrees b) :
    Matrix (GroundIndex b) (CotreeIndex T) ℤ :=
  treeIncidenceInverse G b T hT * cotreeIncidence G b T

theorem treeIncidence_mul_fundamentalMatrix (G : Network V E) (b : V)
    (T : Finset E) (hT : T ∈ G.spanningTrees b) :
    treeIncidence G b T hT * fundamentalMatrix G b T hT =
      cotreeIncidence G b T := by
  rw [fundamentalMatrix, ← Matrix.mul_assoc, treeIncidence_mul_inverse, Matrix.one_mul]

/-- The tree incidence entries use the historical enumeration of tree edges. -/
theorem treeIncidence_apply (G : Network V E) (b : V)
    (T : Finset E) (hT : T ∈ G.spanningTrees b) (i j : GroundIndex b) :
    treeIncidence G b T hT i j =
      G.reducedIncidence {b} ℤ i (treeIndexEquiv G b T hT j).val := rfl

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem cotreeIncidence_apply (G : Network V E) (b : V)
    (T : Finset E) (i : GroundIndex b) (e : CotreeIndex T) :
    cotreeIncidence G b T i e = G.reducedIncidence {b} ℤ i e.val := rfl

end FundamentalMatrix

section FundamentalVectors

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Partition of the edge indices into tree and cotree coordinates. -/
def treeCotreeEquiv (G : Network V E) (b : V)
    (T : Finset E) (hT : T ∈ G.spanningTrees b) :
    (GroundIndex b ⊕ CotreeIndex T) ≃ E :=
  (Equiv.sumCongr (treeIndexEquiv G b T hT) (Equiv.refl (CotreeIndex T))).trans
    (Equiv.sumCompl (fun e : E => e ∈ T))

theorem treeCotreeEquiv_inl (G : Network V E) (b : V)
    (T : Finset E) (hT : T ∈ G.spanningTrees b) (i : GroundIndex b) :
    treeCotreeEquiv G b T hT (Sum.inl i) = (treeIndexEquiv G b T hT i).val := rfl

theorem treeCotreeEquiv_inr (G : Network V E) (b : V)
    (T : Finset E) (hT : T ∈ G.spanningTrees b) (e : CotreeIndex T) :
    treeCotreeEquiv G b T hT (Sum.inr e) = e.val := rfl

/-- Fundamental cycle matrix in tree-cotree coordinates. -/
def fundamentalCycleBlocks (G : Network V E) (b : V)
    (T : Finset E) (hT : T ∈ G.spanningTrees b) :
    Matrix (GroundIndex b ⊕ CotreeIndex T) (CotreeIndex T) ℤ :=
  fun i j => Sum.elim (fun k => -fundamentalMatrix G b T hT k j)
    (fun e => (1 : Matrix (CotreeIndex T) (CotreeIndex T) ℤ) e j) i

/-- Fundamental cut matrix in tree-cotree coordinates. -/
def fundamentalCutBlocks (G : Network V E) (b : V)
    (T : Finset E) (hT : T ∈ G.spanningTrees b) :
    Matrix (GroundIndex b ⊕ CotreeIndex T) (GroundIndex b) ℤ :=
  fun i j => Sum.elim (fun k => (1 : Matrix (GroundIndex b) (GroundIndex b) ℤ) k j)
    (fun e => fundamentalMatrix G b T hT j e) i

/-- Fundamental cycle vectors in the original edge coordinates. -/
def fundamentalCycleVector (G : Network V E) (b : V)
    (T : Finset E) (hT : T ∈ G.spanningTrees b) (j : CotreeIndex T) : E → ℤ :=
  fun e => fundamentalCycleBlocks G b T hT ((treeCotreeEquiv G b T hT).symm e) j

/-- Fundamental cut vectors in the original edge coordinates. -/
def fundamentalCutVector (G : Network V E) (b : V)
    (T : Finset E) (hT : T ∈ G.spanningTrees b) (j : GroundIndex b) : E → ℤ :=
  fun e => fundamentalCutBlocks G b T hT ((treeCotreeEquiv G b T hT).symm e) j

theorem fundamentalCycleVector_tree (G : Network V E) (b : V)
    (T : Finset E) (hT : T ∈ G.spanningTrees b) (j : CotreeIndex T) (i : GroundIndex b) :
    fundamentalCycleVector G b T hT j (treeIndexEquiv G b T hT i).val =
      -fundamentalMatrix G b T hT i j := by
  rw [← treeCotreeEquiv_inl G b T hT i]
  simp [fundamentalCycleVector, fundamentalCycleBlocks]

theorem fundamentalCycleVector_cotree (G : Network V E) (b : V)
    (T : Finset E) (hT : T ∈ G.spanningTrees b) (j e : CotreeIndex T) :
    fundamentalCycleVector G b T hT j e.val = (if e = j then 1 else 0) := by
  rw [← treeCotreeEquiv_inr G b T hT e]
  simp [fundamentalCycleVector, fundamentalCycleBlocks, Matrix.one_apply]

theorem fundamentalCutVector_tree (G : Network V E) (b : V)
    (T : Finset E) (hT : T ∈ G.spanningTrees b) (j i : GroundIndex b) :
    fundamentalCutVector G b T hT j (treeIndexEquiv G b T hT i).val =
      (if i = j then 1 else 0) := by
  rw [← treeCotreeEquiv_inl G b T hT i]
  simp [fundamentalCutVector, fundamentalCutBlocks, Matrix.one_apply]

theorem fundamentalCutVector_cotree (G : Network V E) (b : V)
    (T : Finset E) (hT : T ∈ G.spanningTrees b) (j : GroundIndex b) (e : CotreeIndex T) :
    fundamentalCutVector G b T hT j e.val = fundamentalMatrix G b T hT j e := by
  rw [← treeCotreeEquiv_inr G b T hT e]
  simp [fundamentalCutVector, fundamentalCutBlocks]

end FundamentalVectors

section FundamentalCycleMembership

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Every fundamental cycle vector is an integral circulation. -/
theorem fundamentalCycleVector_mem (G : Network V E) (b : V)
    (T : Finset E) (hT : T ∈ G.spanningTrees b) (j : CotreeIndex T) :
    fundamentalCycleVector G b T hT j ∈ G.intCycleLattice := by
  rw [← G.reducedIncidence_ker_eq_intCycleLattice b]
  change G.reducedIncidence {b} ℤ *ᵥ fundamentalCycleVector G b T hT j = 0
  funext i
  change (∑ e : E, G.reducedIncidence {b} ℤ i e *
    fundamentalCycleVector G b T hT j e) = 0
  rw [← Equiv.sum_comp (treeCotreeEquiv G b T hT)]
  rw [Fintype.sum_sum_type]
  simp only [treeCotreeEquiv_inl, treeCotreeEquiv_inr,
    fundamentalCycleVector_tree, fundamentalCycleVector_cotree,
    ← treeIncidence_apply, ← cotreeIncidence_apply, mul_neg, Finset.sum_neg_distrib,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hm := congrFun (congrFun (treeIncidence_mul_fundamentalMatrix G b T hT) i) j
  change (∑ k : GroundIndex b, treeIncidence G b T hT i k *
    fundamentalMatrix G b T hT k j) = cotreeIncidence G b T i j at hm
  rw [hm]
  exact neg_add_cancel _

end FundamentalCycleMembership

section FundamentalCutMembership

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Integral grounded potential associated with a fundamental cut. -/
def fundamentalCutPotential (G : Network V E) (b : V)
    (T : Finset E) (hT : T ∈ G.spanningTrees b) (j : GroundIndex b) :
    GroundIndex b → ℤ :=
  fun i => treeIncidenceInverse G b T hT j i

/-- The fundamental cut is the gradient of its integral grounded potential. -/
theorem fundamentalCutVector_eq_gradient (G : Network V E) (b : V)
    (T : Finset E) (hT : T ∈ G.spanningTrees b) (j : GroundIndex b) :
    (G.reducedIncidence {b} ℤ)ᵀ *ᵥ fundamentalCutPotential G b T hT j =
      fundamentalCutVector G b T hT j := by
  funext e
  obtain ⟨k, rfl⟩ := (treeCotreeEquiv G b T hT).surjective e
  cases k with
  | inl k =>
    rw [treeCotreeEquiv_inl, fundamentalCutVector_tree]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      fundamentalCutPotential, ← treeIncidence_apply]
    have hm := congrFun (congrFun (treeIncidence_inverse_mul G b T hT) j) k
    change (∑ i : GroundIndex b, treeIncidenceInverse G b T hT j i *
      treeIncidence G b T hT i k) = (1 : Matrix (GroundIndex b) (GroundIndex b) ℤ) j k at hm
    simpa only [mul_comm, Matrix.one_apply, eq_comm] using hm
  | inr k =>
    rw [treeCotreeEquiv_inr, fundamentalCutVector_cotree]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      fundamentalCutPotential, ← cotreeIncidence_apply]
    change (∑ i : GroundIndex b, cotreeIncidence G b T i k *
      treeIncidenceInverse G b T hT j i) =
        (∑ i : GroundIndex b, treeIncidenceInverse G b T hT j i * cotreeIncidence G b T i k)
    apply Finset.sum_congr rfl
    intro i _
    exact mul_comm _ _

/-- Every fundamental cut vector belongs to the historical integral cut lattice. -/
theorem fundamentalCutVector_mem (G : Network V E) (b : V)
    (T : Finset E) (hT : T ∈ G.spanningTrees b) (j : GroundIndex b) :
    fundamentalCutVector G b T hT j ∈ G.intCutLattice := by
  rw [← G.reducedIncidence_transpose_range_eq_intCutLattice b]
  exact ⟨fundamentalCutPotential G b T hT j, fundamentalCutVector_eq_gradient G b T hT j⟩

end FundamentalCutMembership

section TreeCombinatorics

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

omit [DecidableEq V] [Fintype V] in
/-- A historical spanning tree reaches its root in the original network. -/
theorem spanningTree_reaches_original [Finite V] (G : Network V E) (b : V)
    (T : Finset E) (hT : T ∈ G.spanningTrees b) : ∀ v, G.Reaches v b := by
  classical
  let := Fintype.ofFinite V
  intro v
  exact G.reaches_of_restrictEdges T (((G.mem_spanningTrees_iff_reaches_card b T).mp hT).1 v)

omit [DecidableEq V] [Fintype V] in
/-- Historical spanning trees are graphic forests. -/
theorem spanningTree_isEdgeForest [Finite V] (G : Network V E) (b : V)
    (T : Finset E) (hT : T ∈ G.spanningTrees b) : G.IsEdgeForest T := by
  classical
  let := Fintype.ofFinite V
  have hB := (G.isEdgeBasis_univ_iff_mem_spanningTrees b
    (spanningTree_reaches_original G b T hT) T).mpr hT
  exact (G.isEdgeIndependent_iff_forest T).mp hB.2.1

omit [DecidableEq V] [Fintype V] in
/-- Removing a tree edge separates its two endpoints. -/
theorem spanningTree_erase_not_reaches [Finite V] (G : Network V E) (b : V)
    (T : Finset E) (hT : T ∈ G.spanningTrees b) (t : E) (ht : t ∈ T) :
    ¬ (G.restrictEdges (T.erase t)).Reaches (G.tail t) (G.head t) := by
  classical
  let := Fintype.ofFinite V
  exact spanningTree_isEdgeForest G b T hT t ht

end TreeCombinatorics

section CutUniqueness

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

omit [DecidableEq V] in
/-- An integral cut vanishing on a spanning tree vanishes everywhere. -/
theorem intCutLattice_eq_zero_of_tree (G : Network V E) (b : V)
    (T : Finset E) (hT : T ∈ G.spanningTrees b) (x : E → ℤ)
    (hx : x ∈ G.intCutLattice) (hz : ∀ e ∈ T, x e = 0) : x = 0 := by
  classical
  obtain ⟨u, hu⟩ := hx
  change (G.incidence ℤ)ᵀ *ᵥ u = x at hu
  have hzero : ((G.restrictEdges T).incidence ℤ)ᵀ *ᵥ u = 0 := by
    funext e
    change (((G.restrictEdges T).incidence ℤ)ᵀ *ᵥ u) e = 0
    rw [(G.restrictEdges T).transpose_incidence_mulVec]
    have he := congrFun hu e.val
    rw [G.transpose_incidence_mulVec, hz e.val e.property] at he
    exact he
  have hc := ((G.restrictEdges T).transpose_incidence_mulVec_eq_zero_iff u).mp hzero
  have hr := ((G.mem_spanningTrees_iff_reaches_card b T).mp hT).1
  funext e
  rw [← hu, G.transpose_incidence_mulVec]
  exact sub_eq_zero.mpr ((hc _ b (hr _)).trans (hc _ b (hr _)).symm)

omit [DecidableEq V] in
/-- Integral cuts are uniquely determined by their tree coordinates. -/
theorem intCutLattice_eq_of_tree (G : Network V E) (b : V)
    (T : Finset E) (hT : T ∈ G.spanningTrees b) (x y : E → ℤ)
    (hx : x ∈ G.intCutLattice) (hy : y ∈ G.intCutLattice)
    (he : ∀ e ∈ T, x e = y e) : x = y := by
  classical
  apply sub_eq_zero.mp
  apply intCutLattice_eq_zero_of_tree G b T hT (x - y)
  · exact G.intCutLattice.sub_mem hx hy
  · intro e het
    change x e - y e = 0
    exact sub_eq_zero.mpr (he e het)

end CutUniqueness

section FundamentalSeparation

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Signed separation vector obtained by deleting a tree edge. -/
def fundamentalSeparationVector (G : Network V E) (T : Finset E)
    (t : E) : E → ℤ :=
  fun e => (G.restrictEdges (T.erase t)).forestSignedSeparation
    (G.head t) (G.tail e) (G.head e)

omit [DecidableEq V] [Fintype E] in
/-- The combinatorial separation vector is an integral cut. -/
theorem fundamentalSeparationVector_mem (G : Network V E)
    (T : Finset E) (t : E) :
    fundamentalSeparationVector G T t ∈ G.intCutLattice := by
  refine ⟨fun v => (G.restrictEdges (T.erase t)).forestSeparationIndicator
    (R := ℤ) (G.head t) v, ?_⟩
  funext e
  change ((G.incidence ℤ)ᵀ *ᵥ (fun v =>
    (G.restrictEdges (T.erase t)).forestSeparationIndicator
      (R := ℤ) (G.head t) v)) e = fundamentalSeparationVector G T t e
  rw [G.transpose_incidence_mulVec]
  rfl

omit [DecidableEq V] [Fintype V] in
/-- The deleted tree edge has signed separation one. -/
theorem fundamentalSeparationVector_self [Finite V] (G : Network V E) (b : V)
    (T : Finset E) (hT : T ∈ G.spanningTrees b) (t : E) (ht : t ∈ T) :
    fundamentalSeparationVector G T t t = 1 := by
  classical
  let := Fintype.ofFinite V
  have hn := spanningTree_erase_not_reaches G b T hT t ht
  have hr : (G.restrictEdges (T.erase t)).Reaches (G.head t) (G.head t) :=
    Relation.ReflTransGen.refl
  simp [fundamentalSeparationVector, Network.forestSignedSeparation,
    Network.forestSeparationIndicator, hn, hr]

omit [Fintype V] [DecidableEq V] [Fintype E] in
/-- Edges retained in the deleted tree have zero signed separation. -/
theorem fundamentalSeparationVector_retained (G : Network V E)
    (T : Finset E) (t e : E) (he : e ∈ T.erase t) :
    fundamentalSeparationVector G T t e = 0 := by
  classical
  let K := G.restrictEdges (T.erase t)
  have hr : K.Reaches (G.tail e) (G.head e) :=
    Relation.ReflTransGen.single (Or.inl ⟨⟨e, he⟩, rfl, rfl⟩)
  have hh : K.Reaches (G.tail e) (G.head t) ↔
      K.Reaches (G.head e) (G.head t) := by
    constructor
    · intro h
      exact (K.reaches_reverse_path hr).trans h
    · intro h
      exact hr.trans h
  change K.forestSignedSeparation (R := ℤ) (G.head t) (G.tail e) (G.head e) = 0
  unfold Network.forestSignedSeparation Network.forestSeparationIndicator
  rw [hh, sub_self]

end FundamentalSeparation

section FundamentalCutIdentification

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- The algebraic fundamental cut equals the historical signed separation vector. -/
theorem fundamentalCutVector_eq_separation (G : Network V E) (b : V)
    (T : Finset E) (hT : T ∈ G.spanningTrees b) (j : GroundIndex b) :
    fundamentalCutVector G b T hT j =
      fundamentalSeparationVector G T (treeIndexEquiv G b T hT j).val := by
  apply intCutLattice_eq_of_tree G b T hT
  · exact fundamentalCutVector_mem G b T hT j
  · exact fundamentalSeparationVector_mem G T _
  · intro e he
    obtain ⟨i, hi⟩ := (treeIndexEquiv G b T hT).surjective ⟨e, he⟩
    have hei : (treeIndexEquiv G b T hT i).val = e := congrArg Subtype.val hi
    rw [← hei, fundamentalCutVector_tree]
    by_cases hij : i = j
    · subst i
      rw [ite_eq_left rfl, fundamentalSeparationVector_self G b T hT _
        (treeIndexEquiv G b T hT j).property]
    · rw [ite_eq_right hij]
      symm
      apply fundamentalSeparationVector_retained
      apply Finset.mem_erase.mpr
      refine ⟨?_, (treeIndexEquiv G b T hT i).property⟩
      intro h
      exact hij ((treeIndexEquiv G b T hT).injective (Subtype.ext h))

end FundamentalCutIdentification

section FundamentalCutSupport

variable {V E : Type*} [DecidableEq E]

/-- A signed fundamental separation has coefficients zero, one or minus one. -/
theorem fundamentalSeparationVector_values (G : Network V E)
    (T : Finset E) (t e : E) :
    fundamentalSeparationVector G T t e = -1 ∨
      fundamentalSeparationVector G T t e = 0 ∨
      fundamentalSeparationVector G T t e = 1 := by
  classical
  unfold fundamentalSeparationVector Network.forestSignedSeparation
    Network.forestSeparationIndicator
  split <;> split <;> norm_num

/-- Nonzero coefficients detect exactly the edges crossing the separation. -/
theorem fundamentalSeparationVector_ne_zero_iff (G : Network V E)
    (T : Finset E) (t e : E) :
    fundamentalSeparationVector G T t e ≠ 0 ↔
      ¬ ((G.restrictEdges (T.erase t)).Reaches (G.tail e) (G.head t) ↔
        (G.restrictEdges (T.erase t)).Reaches (G.head e) (G.head t)) := by
  classical
  unfold fundamentalSeparationVector Network.forestSignedSeparation
    Network.forestSeparationIndicator
  by_cases ht : (G.restrictEdges (T.erase t)).Reaches (G.tail e) (G.head t) <;>
    by_cases hh : (G.restrictEdges (T.erase t)).Reaches (G.head e) (G.head t) <;>
    simp [ht, hh]

variable [Fintype V] [DecidableEq V] [Fintype E]

/-- The algebraic fundamental cut has signed unit coefficients. -/
theorem fundamentalCutVector_values (G : Network V E) (b : V)
    (T : Finset E) (hT : T ∈ G.spanningTrees b) (j : GroundIndex b) (e : E) :
    fundamentalCutVector G b T hT j e = -1 ∨
      fundamentalCutVector G b T hT j e = 0 ∨
      fundamentalCutVector G b T hT j e = 1 := by
  rw [fundamentalCutVector_eq_separation]
  exact fundamentalSeparationVector_values G T _ e

end FundamentalCutSupport

section DeletedTreeComponents

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

omit [DecidableEq V] [Fintype V] in
/-- A spanning tree with one edge removed has exactly two connected components. -/
theorem spanningTree_erase_component_card [Finite V] (G : Network V E) (b : V)
    (T : Finset E) (hT : T ∈ G.spanningTrees b) (t : E) (ht : t ∈ T) :
    Nat.card (G.restrictEdges (T.erase t)).connectivityGraph.ConnectedComponent = 2 := by
  classical
  let := Fintype.ofFinite V
  have hi : G.IsEdgeIndependent T :=
    (G.isEdgeIndependent_iff_forest T).mpr (spanningTree_isEdgeForest G b T hT)
  have hie : G.IsEdgeIndependent (T.erase t) :=
    hi.mono (Finset.erase_subset t T)
  have hc := (G.isEdgeIndependent_iff_card_sub_components (T.erase t)).mp hie
  have hTcard := ((G.mem_spanningTrees_iff_reaches_card b T).mp hT).2
  have hecard := Finset.card_erase_of_mem ht
  have hpos : 0 < T.card := Finset.card_pos.mpr ⟨t, ht⟩
  have hne : G.tail t ≠ G.head t := by
    intro h
    apply spanningTree_erase_not_reaches G b T hT t ht
    rw [h]
    exact Relation.ReflTransGen.refl
  have hv : 1 < Fintype.card V := Fintype.one_lt_card_iff_nontrivial.mpr
    ⟨⟨G.tail t, G.head t, hne⟩⟩
  by_cases htwo : Fintype.card V = 2
  · have hle : Nat.card (G.restrictEdges (T.erase t)).connectivityGraph.ConnectedComponent
      ≤ Fintype.card V := by
      classical
      have hs : Function.Surjective (G.restrictEdges (T.erase
          t)).connectivityGraph.connectedComponentMk := by
        intro c
        refine Quot.inductionOn c ?_
        intro v
        exact ⟨v, rfl⟩
      simpa only [Nat.card_eq_fintype_card] using
        (Nat.card_le_card_of_surjective _ hs)
    omega
  · omega

end DeletedTreeComponents

section FundamentalCycleCoefficients

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Fundamental cycle and cut coefficients are opposite on the tree-cotree blocks. -/
theorem fundamentalCycleCut_coefficient (G : Network V E) (b : V)
    (T : Finset E) (hT : T ∈ G.spanningTrees b)
    (j : CotreeIndex T) (i : GroundIndex b) :
    fundamentalCycleVector G b T hT j (treeIndexEquiv G b T hT i).val =
      - fundamentalCutVector G b T hT i j.val := by
  rw [fundamentalCycleVector_tree, fundamentalCutVector_cotree]

/-- Every fundamental cycle has coefficients zero, one or minus one. -/
theorem fundamentalCycleVector_values (G : Network V E) (b : V)
    (T : Finset E) (hT : T ∈ G.spanningTrees b)
    (j : CotreeIndex T) (e : E) :
    fundamentalCycleVector G b T hT j e = -1 ∨
      fundamentalCycleVector G b T hT j e = 0 ∨
      fundamentalCycleVector G b T hT j e = 1 := by
  obtain ⟨k, rfl⟩ := (treeCotreeEquiv G b T hT).surjective e
  cases k with
  | inl i =>
    rw [treeCotreeEquiv_inl, fundamentalCycleCut_coefficient]
    rcases fundamentalCutVector_values G b T hT i j.val with h | h | h <;>
      rw [h] <;> norm_num
  | inr k =>
    rw [treeCotreeEquiv_inr, fundamentalCycleVector_cotree]
    split <;> norm_num

/-- A tree edge belongs to a fundamental cycle exactly when its deletion separates the endpoints of
the added edge. -/
theorem fundamentalCycleVector_tree_ne_zero_iff (G : Network V E) (b : V)
    (T : Finset E) (hT : T ∈ G.spanningTrees b)
    (j : CotreeIndex T) (i : GroundIndex b) :
    fundamentalCycleVector G b T hT j (treeIndexEquiv G b T hT i).val ≠ 0 ↔
      ¬ ((G.restrictEdges (T.erase (treeIndexEquiv G b T hT i).val)).Reaches
          (G.tail j.val) (G.head (treeIndexEquiv G b T hT i).val) ↔
        (G.restrictEdges (T.erase (treeIndexEquiv G b T hT i).val)).Reaches
          (G.head j.val) (G.head (treeIndexEquiv G b T hT i).val)) := by
  rw [fundamentalCycleCut_coefficient, neg_ne_zero, fundamentalCutVector_eq_separation]
  exact fundamentalSeparationVector_ne_zero_iff G T _ j.val

end FundamentalCycleCoefficients

section CycleUniqueness

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

omit [DecidableEq V] [Fintype V] in
/-- An integral circulation vanishing outside a spanning tree is zero. -/
theorem intCycleLattice_eq_zero_of_cotree [Finite V] (G : Network V E) (b : V)
    (T : Finset E) (hT : T ∈ G.spanningTrees b) (x : E → ℤ)
    (hx : x ∈ G.intCycleLattice) (hz : ∀ e ∉ T, x e = 0) : x = 0 := by
  classical
  let := Fintype.ofFinite V
  have hr : (fun e => (x e : ℝ)) ∈ G.cycleSpace ℝ :=
    (intCycleLattice_iff_realCycle G x).mp hx
  have hzr : ∀ e ∉ T, (x e : ℝ) = 0 := by
    intro e he
    simp [hz e he]
  have h := G.cycle_eq_zero_of_spanningTree_support ℝ b T hT
    (fun e => (x e : ℝ)) hr hzr
  funext e
  have he := congrFun h e
  change (x e : ℝ) = 0 at he
  change x e = 0
  exact_mod_cast he

omit [DecidableEq V] [Fintype V] in
/-- Integral circulations are uniquely determined by their cotree coordinates. -/
theorem intCycleLattice_eq_of_cotree [Finite V] (G : Network V E) (b : V)
    (T : Finset E) (hT : T ∈ G.spanningTrees b) (x y : E → ℤ)
    (hx : x ∈ G.intCycleLattice) (hy : y ∈ G.intCycleLattice)
    (he : ∀ e ∉ T, x e = y e) : x = y := by
  classical
  let := Fintype.ofFinite V
  apply sub_eq_zero.mp
  apply intCycleLattice_eq_zero_of_cotree G b T hT (x - y)
  · exact G.intCycleLattice.sub_mem hx hy
  · intro e het
    change x e - y e = 0
    exact sub_eq_zero.mpr (he e het)

end CycleUniqueness

section FundamentalCircuitMinimality

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Every integral circulation supported on the augmented tree is an integral multiple of its
fundamental cycle. -/
theorem fundamentalCycleVector_generates_supported (G : Network V E) (b : V)
    (T : Finset E) (hT : T ∈ G.spanningTrees b) (j : CotreeIndex T)
    (x : E → ℤ) (hx : x ∈ G.intCycleLattice)
    (hs : ∀ e ∉ T, e ≠ j.val → x e = 0) :
    x = x j.val • fundamentalCycleVector G b T hT j := by
  apply intCycleLattice_eq_of_cotree G b T hT
  · exact hx
  · exact G.intCycleLattice.smul_mem _ (fundamentalCycleVector_mem G b T hT j)
  · intro e he
    change x e = x j.val * fundamentalCycleVector G b T hT j e
    have hc := fundamentalCycleVector_cotree G b T hT j (⟨e, he⟩ : CotreeIndex T)
    change fundamentalCycleVector G b T hT j e =
      (if (⟨e, he⟩ : CotreeIndex T) = j then 1 else 0) at hc
    rw [hc]
    by_cases hej : e = j.val
    · simp [hej]
    · have hsub : (⟨e, he⟩ : CotreeIndex T) ≠ j := by
        intro h
        exact hej (congrArg Subtype.val h)
      simp [hsub, hs e he hej]

/-- The fundamental cycle is the unique circulation on the augmented tree normalized at the added
edge. -/
theorem fundamentalCycleVector_unique_normalized (G : Network V E) (b : V)
    (T : Finset E) (hT : T ∈ G.spanningTrees b) (j : CotreeIndex T)
    (x : E → ℤ) (hx : x ∈ G.intCycleLattice)
    (hs : ∀ e ∉ T, e ≠ j.val → x e = 0) (hn : x j.val = 1) :
    x = fundamentalCycleVector G b T hT j := by
  have h := fundamentalCycleVector_generates_supported G b T hT j x hx hs
  simpa only [hn, one_smul] using h

/-- Every nonzero circulation supported on the fundamental circuit has exactly its support. -/
theorem fundamentalCycleVector_support_minimal (G : Network V E) (b : V)
    (T : Finset E) (hT : T ∈ G.spanningTrees b) (j : CotreeIndex T)
    (x : E → ℤ) (hx : x ∈ G.intCycleLattice) (hn : x ≠ 0)
    (hs : ∀ e, fundamentalCycleVector G b T hT j e = 0 → x e = 0) :
    ∀ e, x e = 0 ↔ fundamentalCycleVector G b T hT j e = 0 := by
  have hsupport : ∀ e ∉ T, e ≠ j.val → x e = 0 := by
    intro e he hej
    apply hs
    have hc := fundamentalCycleVector_cotree G b T hT j (⟨e, he⟩ : CotreeIndex T)
    have hsub : (⟨e, he⟩ : CotreeIndex T) ≠ j := by
      intro h
      exact hej (congrArg Subtype.val h)
    simpa only [ite_eq_right hsub] using hc
  have hm := fundamentalCycleVector_generates_supported G b T hT j x hx hsupport
  have ha : x j.val ≠ 0 := by
    intro h
    apply hn
    simpa only [h, zero_smul] using hm
  intro e
  constructor
  · intro he
    have hh := congrFun hm e
    change x e = x j.val * fundamentalCycleVector G b T hT j e at hh
    rw [he] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left ha
  · exact hs e

end FundamentalCircuitMinimality

section IntegralCoordinates

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Integral cycle coordinates are the values on the cotree edges. -/
def cycleCoordinateMap (G : Network V E) (T : Finset E) :
    G.intCycleLattice →ₗ[ℤ] (CotreeIndex T → ℤ) where
  toFun x e := x.val e.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Integral cut coordinates are the values on the tree edges. -/
def cutCoordinateMap (G : Network V E) (b : V)
    (T : Finset E) (hT : T ∈ G.spanningTrees b) :
    G.intCutLattice →ₗ[ℤ] (GroundIndex b → ℤ) where
  toFun x i := x.val (treeIndexEquiv G b T hT i).val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [DecidableEq V] [Fintype V] in
/-- Cotree coordinates determine an integral circulation. -/
theorem cycleCoordinateMap_injective [Finite V] (G : Network V E) (b : V)
    (T : Finset E) (hT : T ∈ G.spanningTrees b) :
    Function.Injective (cycleCoordinateMap G T) := by
  classical
  let := Fintype.ofFinite V
  intro x y h
  apply Subtype.ext
  apply intCycleLattice_eq_of_cotree G b T hT x.val y.val x.property y.property
  intro e he
  exact congrFun h (⟨e, he⟩ : CotreeIndex T)

/-- Tree coordinates determine an integral cut. -/
theorem cutCoordinateMap_injective (G : Network V E) (b : V)
    (T : Finset E) (hT : T ∈ G.spanningTrees b) :
    Function.Injective (cutCoordinateMap G b T hT) := by
  intro x y h
  apply Subtype.ext
  apply intCutLattice_eq_of_tree G b T hT x.val y.val x.property y.property
  intro e he
  obtain ⟨i, hi⟩ := (treeIndexEquiv G b T hT).surjective ⟨e, he⟩
  have hh := congrFun h i
  change x.val (treeIndexEquiv G b T hT i).val =
    y.val (treeIndexEquiv G b T hT i).val at hh
  rw [hi] at hh
  exact hh

end IntegralCoordinates

section IntegralCoordinateSurjectivity

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

omit [DecidableEq V] [Fintype V] in
/-- Every integral cotree coordinate family is realized by an integral circulation. -/
theorem cycleCoordinateMap_surjective [Finite V] (G : Network V E) (b : V)
    (T : Finset E) (hT : T ∈ G.spanningTrees b) :
    Function.Surjective (cycleCoordinateMap G T) := by
  classical
  let := Fintype.ofFinite V
  intro a
  let x : E → ℤ := ∑ j : CotreeIndex T, a j • fundamentalCycleVector G b T hT j
  have hx : x ∈ G.intCycleLattice := by
    apply Submodule.sum_mem
    intro j _
    exact G.intCycleLattice.smul_mem (a j) (fundamentalCycleVector_mem G b T hT j)
  refine ⟨⟨x, hx⟩, ?_⟩
  funext e
  change x e.val = a e
  simp [x, Finset.sum_apply, fundamentalCycleVector_cotree, mul_ite]

/-- Every integral tree coordinate family is realized by an integral cut. -/
theorem cutCoordinateMap_surjective (G : Network V E) (b : V)
    (T : Finset E) (hT : T ∈ G.spanningTrees b) :
    Function.Surjective (cutCoordinateMap G b T hT) := by
  classical
  intro a
  let x : E → ℤ := ∑ j : GroundIndex b, a j • fundamentalCutVector G b T hT j
  have hx : x ∈ G.intCutLattice := by
    apply Submodule.sum_mem
    intro j _
    exact G.intCutLattice.smul_mem (a j) (fundamentalCutVector_mem G b T hT j)
  refine ⟨⟨x, hx⟩, ?_⟩
  funext i
  change x (treeIndexEquiv G b T hT i).val = a i
  simp [x, Finset.sum_apply, fundamentalCutVector_tree, mul_ite]

end IntegralCoordinateSurjectivity

section FundamentalIntegralBases

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Integral cycle coordinates form a linear equivalence over the integers. -/
def cycleCoordinateEquiv (G : Network V E) (b : V)
    (T : Finset E) (hT : T ∈ G.spanningTrees b) :
    G.intCycleLattice ≃ₗ[ℤ] (CotreeIndex T → ℤ) :=
  LinearEquiv.ofBijective (cycleCoordinateMap G T)
    ⟨cycleCoordinateMap_injective G b T hT, cycleCoordinateMap_surjective G b T hT⟩

/-- Integral cut coordinates form a linear equivalence over the integers. -/
def cutCoordinateEquiv (G : Network V E) (b : V)
    (T : Finset E) (hT : T ∈ G.spanningTrees b) :
    G.intCutLattice ≃ₗ[ℤ] (GroundIndex b → ℤ) :=
  LinearEquiv.ofBijective (cutCoordinateMap G b T hT)
    ⟨cutCoordinateMap_injective G b T hT, cutCoordinateMap_surjective G b T hT⟩

/-- The fundamental integral cycle basis indexed by cotree edges. -/
def fundamentalCycleBasis (G : Network V E) (b : V)
    (T : Finset E) (hT : T ∈ G.spanningTrees b) :
    Module.Basis (CotreeIndex T) ℤ G.intCycleLattice :=
  Module.Basis.ofEquivFun (cycleCoordinateEquiv G b T hT)

/-- The fundamental integral cut basis indexed by tree edges. -/
def fundamentalCutBasis (G : Network V E) (b : V)
    (T : Finset E) (hT : T ∈ G.spanningTrees b) :
    Module.Basis (GroundIndex b) ℤ G.intCutLattice :=
  Module.Basis.ofEquivFun (cutCoordinateEquiv G b T hT)

omit [DecidableEq V] in
/-- Coordinates in the fundamental cycle basis are cotree evaluations. -/
theorem fundamentalCycleBasis_repr (G : Network V E) (b : V)
    (T : Finset E) (hT : T ∈ G.spanningTrees b)
    (x : G.intCycleLattice) (j : CotreeIndex T) :
    (fundamentalCycleBasis G b T hT).repr x j = x.val j.val := by
  classical
  rw [fundamentalCycleBasis, Module.Basis.ofEquivFun_repr_apply]
  rfl

/-- Coordinates in the fundamental cut basis are tree evaluations. -/
theorem fundamentalCutBasis_repr (G : Network V E) (b : V)
    (T : Finset E) (hT : T ∈ G.spanningTrees b)
    (x : G.intCutLattice) (i : GroundIndex b) :
    (fundamentalCutBasis G b T hT).repr x i =
      x.val (treeIndexEquiv G b T hT i).val := by
  rw [fundamentalCutBasis, Module.Basis.ofEquivFun_repr_apply]
  rfl

end FundamentalIntegralBases

section FundamentalBasisIdentification

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- The integral cycle basis consists exactly of the fundamental cycle vectors. -/
theorem fundamentalCycleBasis_apply (G : Network V E) (b : V)
    (T : Finset E) (hT : T ∈ G.spanningTrees b) (j : CotreeIndex T) :
    (fundamentalCycleBasis G b T hT j).val = fundamentalCycleVector G b T hT j := by
  apply intCycleLattice_eq_of_cotree G b T hT
  · exact (fundamentalCycleBasis G b T hT j).property
  · exact fundamentalCycleVector_mem G b T hT j
  · intro e he
    let i : CotreeIndex T := ⟨e, he⟩
    have hr := fundamentalCycleBasis_repr G b T hT (fundamentalCycleBasis G b T hT j) i
    rw [Module.Basis.repr_self] at hr
    have hc := fundamentalCycleVector_cotree G b T hT j i
    change (fundamentalCycleBasis G b T hT j).val i.val = fundamentalCycleVector G b T hT j i.val
    rw [← hr, hc]
    by_cases h : i = j
    · simp [h]
    · simp [h]

/-- The integral cut basis consists exactly of the fundamental cut vectors. -/
theorem fundamentalCutBasis_apply (G : Network V E) (b : V)
    (T : Finset E) (hT : T ∈ G.spanningTrees b) (j : GroundIndex b) :
    (fundamentalCutBasis G b T hT j).val = fundamentalCutVector G b T hT j := by
  apply intCutLattice_eq_of_tree G b T hT
  · exact (fundamentalCutBasis G b T hT j).property
  · exact fundamentalCutVector_mem G b T hT j
  · intro e he
    obtain ⟨i, hi⟩ := (treeIndexEquiv G b T hT).surjective ⟨e, he⟩
    have hei : (treeIndexEquiv G b T hT i).val = e := congrArg Subtype.val hi
    rw [← hei]
    have hr := fundamentalCutBasis_repr G b T hT (fundamentalCutBasis G b T hT j) i
    rw [Module.Basis.repr_self] at hr
    rw [← hr, fundamentalCutVector_tree]
    by_cases h : i = j
    · subst i
      simp
    · simp [h]

end FundamentalBasisIdentification

section FundamentalIntegralRanks

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

omit [DecidableEq V] [Fintype V] in
/-- The integral cycle rank is the number of cotree edges. -/
theorem intCycleLattice_finrank_cotree [Finite V] (G : Network V E) (b : V)
    (T : Finset E) (hT : T ∈ G.spanningTrees b) :
    Module.finrank ℤ G.intCycleLattice = Fintype.card (CotreeIndex T) := by
  classical
  let := Fintype.ofFinite V
  exact Module.finrank_eq_card_basis (fundamentalCycleBasis G b T hT)

/-- The integral cut rank is the number of tree edges. -/
theorem intCutLattice_finrank_tree (G : Network V E) (b : V)
    (T : Finset E) (hT : T ∈ G.spanningTrees b) :
    Module.finrank ℤ G.intCutLattice = Fintype.card (GroundIndex b) :=
  Module.finrank_eq_card_basis (fundamentalCutBasis G b T hT)

omit [DecidableEq V] in
/-- The integral cut rank depends only on the number of vertices. -/
theorem intCutLattice_finrank (G : Network V E) (b : V)
    (T : Finset E) (hT : T ∈ G.spanningTrees b) :
    Module.finrank ℤ G.intCutLattice = Fintype.card V - 1 := by
  classical
  rw [intCutLattice_finrank_tree G b T hT, groundIndex_card]

omit [DecidableEq V] in
/-- The integral cycle rank is the connected graph cyclomatic number. -/
theorem intCycleLattice_finrank (G : Network V E) (b : V)
    (T : Finset E) (hT : T ∈ G.spanningTrees b) :
    Module.finrank ℤ G.intCycleLattice = Fintype.card E + 1 - Fintype.card V := by
  classical
  rw [intCycleLattice_finrank_cotree G b T hT]
  have hc := Fintype.card_congr (treeCotreeEquiv G b T hT)
  rw [Fintype.card_sum, groundIndex_card] at hc
  have hv : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨b⟩
  omega

omit [DecidableEq V] in
/-- Cycle and cut ranks sum to the number of indexed edges. -/
theorem intLattice_finrank_add (G : Network V E) (b : V)
    (T : Finset E) (hT : T ∈ G.spanningTrees b) :
    Module.finrank ℤ G.intCycleLattice + Module.finrank ℤ G.intCutLattice =
      Fintype.card E := by
  classical
  rw [intCycleLattice_finrank_cotree G b T hT, intCutLattice_finrank_tree G b T hT]
  have hc := Fintype.card_congr (treeCotreeEquiv G b T hT)
  rw [Fintype.card_sum] at hc
  omega

end FundamentalIntegralRanks

section FundamentalBasisChanges

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

omit [DecidableEq V] in
/-- Fundamental cycle bases of arbitrary spanning trees have mutually inverse integral transition
matrices. -/
theorem fundamentalCycleBasis_change_inverse (G : Network V E) (b c : V)
    (T U : Finset E) (hT : T ∈ G.spanningTrees b) (hU : U ∈ G.spanningTrees c) :
    (fundamentalCycleBasis G b T hT).toMatrix (fundamentalCycleBasis G c U hU) *
      (fundamentalCycleBasis G c U hU).toMatrix (fundamentalCycleBasis G b T hT) = 1 := by
  classical
  exact Module.Basis.toMatrix_mul_toMatrix_flip _ _

/-- Fundamental cut bases of arbitrary spanning trees have mutually inverse integral transition
matrices. -/
theorem fundamentalCutBasis_change_inverse (G : Network V E) (b c : V)
    (T U : Finset E) (hT : T ∈ G.spanningTrees b) (hU : U ∈ G.spanningTrees c) :
    (fundamentalCutBasis G b T hT).toMatrix (fundamentalCutBasis G c U hU) *
      (fundamentalCutBasis G c U hU).toMatrix (fundamentalCutBasis G b T hT) = 1 :=
  Module.Basis.toMatrix_mul_toMatrix_flip _ _

end FundamentalBasisChanges

section FundamentalBasisIndependence

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Cotree index types of arbitrary spanning trees have equal cardinality. -/
def cotreeIndexEquiv (G : Network V E) (b c : V)
    (T U : Finset E) (hT : T ∈ G.spanningTrees b) (hU : U ∈ G.spanningTrees c) :
    CotreeIndex T ≃ CotreeIndex U := by
  apply Fintype.equivOfCardEq
  rw [← intCycleLattice_finrank_cotree G b T hT,
    ← intCycleLattice_finrank_cotree G c U hU]

/-- Ground index types have equal cardinality for any two roots. -/
def groundIndexEquiv (b c : V) : GroundIndex b ≃ GroundIndex c := by
  apply Fintype.equivOfCardEq
  rw [groundIndex_card, groundIndex_card]

omit [DecidableEq V] in
/-- Fundamental cycle bases for arbitrary spanning trees differ by a unimodular integral matrix
after explicit reindexing. -/
theorem fundamentalCycleBasis_change_det_sq (G : Network V E) (b c : V)
    (T U : Finset E) (hT : T ∈ G.spanningTrees b) (hU : U ∈ G.spanningTrees c)
    (e : CotreeIndex U ≃ CotreeIndex T) :
    ((fundamentalCycleBasis G b T hT).toMatrix
      ((fundamentalCycleBasis G c U hU).reindex e)).det ^ 2 = 1 := by
  classical
  exact integralBasis_toMatrix_det_sq _ _

/-- Fundamental cut bases for arbitrary spanning trees and roots differ by a unimodular integral
matrix after explicit reindexing. -/
theorem fundamentalCutBasis_change_det_sq (G : Network V E) (b c : V)
    (T U : Finset E) (hT : T ∈ G.spanningTrees b) (hU : U ∈ G.spanningTrees c)
    (e : GroundIndex c ≃ GroundIndex b) :
    ((fundamentalCutBasis G b T hT).toMatrix
      ((fundamentalCutBasis G c U hU).reindex e)).det ^ 2 = 1 :=
  integralBasis_toMatrix_det_sq _ _

end FundamentalBasisIndependence

end Theorie.Reseaux

namespace Theorie.Reseaux
open Theorie
open scoped BigOperators Matrix

noncomputable section
section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

omit [DecidableEq V] [Fintype V] in
/-- A network whose full edge set is a spanning tree has zero integral cycle lattice. -/
theorem treeIntegralCycleLattice_eq_bot [Finite V] (G : Network V E) (b : V)
    (hT : Finset.univ ∈ G.spanningTrees b) :
    G.intCycleLattice = ⊥ := by
  classical
  let := Fintype.ofFinite V
  apply le_antisymm
  · intro x hx
    have hz : x = 0 := intCycleLattice_eq_zero_of_cotree G b Finset.univ hT x hx (by simp)
    rw [hz]
    exact Submodule.zero_mem _
  · exact bot_le

end
end
end Theorie.Reseaux

namespace Theorie.Reseaux
open Theorie
open scoped BigOperators Matrix

noncomputable section
section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Subsingleton V] [Fintype E] [DecidableEq E]

omit [DecidableEq V] [Fintype V] in
/-- The empty edge set is a spanning tree of a single-vertex network. -/
theorem singleVertex_empty_mem_spanningTrees [Finite V] (G : Network V E) (b : V) :
    (∅ : Finset E) ∈ G.spanningTrees b := by
  classical
  let := Fintype.ofFinite V
  apply (G.mem_spanningTrees_iff_reaches_card b ∅).mpr
  constructor
  · intro v
    have h : v = b := Subsingleton.elim _ _
    subst v
    exact Relation.ReflTransGen.refl
  · have hc : Fintype.card V = 1 := Fintype.card_eq_one_iff.mpr ⟨b, fun v => Subsingleton.elim v b⟩
    simp [hc]

end
end
end Theorie.Reseaux
