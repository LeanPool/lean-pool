/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import LeanPool.WhitneyTwoIsomorphism.Graphes.IncidenceDuality
public import LeanPool.WhitneyTwoIsomorphism.Reseaux.ForestEnumeration

/-! # Complementary spanning trees of incidence-dual networks

The proof uses the cycle space of a spanning tree and the gradient of a
potential on the complementary edge restriction. No embedding is assumed.
-/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

open scoped BigOperators Matrix

namespace Theorie.Reseaux

variable {V U E : Type*}

/-- Restricting a flow supported on a finite edge set preserves its divergence. -/
theorem Network.incidence_mulVec_restrict_of_support [Fintype E]
    (G : Network V E) (S : Finset E) {R : Type*} [Ring R]
    (j : E → R) (hj : ∀ e ∉ S, j e = 0) :
    (G.restrictEdges S).incidence R *ᵥ (fun e : ↥S => j e.val) =
      G.incidence R *ᵥ j := by
  classical
  funext v
  rw [G.incidence_restrictEdges S R]
  let f : E → R := fun e => G.incidence R v e * j e
  change (∑ e : ↥S, f e.val) = ∑ e : E, f e
  calc
    (∑ e : ↥S, f e.val) = ∑ e ∈ S, f e := Finset.sum_coe_sort S f
    _ = ∑ e : E, f e := by
      apply Finset.sum_subset (Finset.subset_univ S)
      intro e _ he
      change G.incidence R v e * j e = 0
      rw [hj e he, mul_zero]

/-- A root is reachable from every vertex if every edge-constant rational
    potential is constant at that root. -/
theorem Network.reaches_root_of_constant_potentials (G : Network V E) (b : V)
    (h : ∀ u : V → ℚ, (∀ e : E, u (G.tail e) = u (G.head e)) →
      ∀ v : V, u v = u b) : ∀ v : V, G.Reaches v b := by
  classical
  let u : V → ℚ := fun v => if G.Reaches v b then 0 else 1
  have hu : ∀ e : E, u (G.tail e) = u (G.head e) := by
    intro e
    have he : G.Reaches (G.tail e) (G.head e) :=
      Relation.ReflTransGen.single (Or.inl ⟨e, rfl, rfl⟩)
    have heq : G.Reaches (G.tail e) b ↔ G.Reaches (G.head e) b :=
      ⟨fun ht => (G.reaches_reverse_path he).trans ht, fun hh => he.trans hh⟩
    simp only [u, heq]
  intro v
  have hv := h u hu v
  have hb : G.Reaches b b := Relation.ReflTransGen.refl
  by_contra hn
  simp [u, hn, hb] at hv

/-- The cardinal criterion for a spanning tree with a specified root. -/
theorem Network.mem_spanningTrees_iff_reaches_card [Fintype V]
    [Fintype E] [DecidableEq E] (G : Network V E) (a : V) (S : Finset E) :
    S ∈ G.spanningTrees a ↔
      (∀ v : V, (G.restrictEdges S).Reaches v a) ∧ S.card = Fintype.card V - 1 := by
  classical
  rw [Network.spanningTrees, G.mem_rootedSpanningForests,
    (G.restrictEdges S).isRootedForest_iff_reachesBoundary_card]
  have hc : Fintype.card {v : V // v ∉ ({a} : Finset V)} = Fintype.card V - 1 := by
    simpa only [Finset.mem_singleton, Fintype.card_subtype_eq] using
      (Fintype.card_subtype_compl (fun v : V => v = a))
  rw [Fintype.card_coe, hc]
  simp [Network.ReachesBoundary]

/-- A network connected to a root with the minimum number of edges has
    trivial cycle space over any field. -/
theorem Network.cycleSpace_eq_bot_of_reaches_card [Fintype V] [Fintype E]
    (G : Network V E) (K : Type*) [Field K] (a : V)
    (hr : ∀ v : V, G.Reaches v a) (hc : Fintype.card E = Fintype.card V - 1) :
    G.cycleSpace K = ⊥ := by
  have hp : G.connectivityGraph.Preconnected := by
    intro x y
    exact (G.connectivityGraph_reachable x y).mpr
      ((hr x).trans (G.reaches_reverse_path (hr y)))
  have hcomp : Nat.card G.connectivityGraph.ConnectedComponent = 1 :=
    Nat.card_eq_one_iff_unique.mpr
      ⟨hp.subsingleton_connectedComponent, ⟨G.connectivityGraph.connectedComponentMk a⟩⟩
  apply Submodule.finrank_eq_zero.mp
  rw [G.finrank_cycleSpace K, hcomp, hc, Nat.sub_self]

/-- Any circulation supported in a spanning tree is zero. -/
theorem Network.cycle_eq_zero_of_spanningTree_support [Finite V]
    [Fintype E] [DecidableEq E] (G : Network V E) (K : Type*) [Field K]
    (a : V) (S : Finset E) (hS : S ∈ G.spanningTrees a)
    (j : E → K) (hj : j ∈ G.cycleSpace K) (hs : ∀ e ∉ S, j e = 0) : j = 0 := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨hr, hc⟩ := (G.mem_spanningTrees_iff_reaches_card a S).mp hS
  have hbot : (G.restrictEdges S).cycleSpace K = ⊥ :=
    (G.restrictEdges S).cycleSpace_eq_bot_of_reaches_card K a hr (by simpa only [Fintype.card_coe]
        using hc)
  have hjS : (fun e : ↥S => j e.val) ∈ (G.restrictEdges S).cycleSpace K := by
    apply LinearMap.mem_ker.mpr
    change (G.restrictEdges S).incidence K *ᵥ (fun e : ↥S => j e.val) = 0
    rw [G.incidence_mulVec_restrict_of_support S j hs]
    exact LinearMap.mem_ker.mp hj
  rw [hbot] at hjS
  have hz := (Submodule.mem_bot K).mp hjS
  funext e
  by_cases he : e ∈ S
  · exact congrFun hz ⟨e, he⟩
  · exact hs e he

section Dual

variable [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
  [Fintype E] [DecidableEq E]
  {G : Network V E} {D : Network U E}

omit [DecidableEq U] [DecidableEq V] in
/-- The complement of a spanning tree in one incidence-dual network is a
    spanning tree in the other, with arbitrary choices of roots. -/
theorem Network.IsIncidenceDual.compl_mem_spanningTrees
    (h : G.IsIncidenceDual D) (a : V) (b : U) (S : Finset E)
    (hS : S ∈ G.spanningTrees a) : Sᶜ ∈ D.spanningTrees b := by
  classical
  apply (D.mem_spanningTrees_iff_reaches_card b Sᶜ).mpr
  constructor
  · apply (D.restrictEdges Sᶜ).reaches_root_of_constant_potentials b
    intro u hu v
    let j : E → ℚ := (D.incidence ℚ)ᵀ *ᵥ u
    have hjD : j ∈ D.cutSpace ℚ := LinearMap.mem_range.mpr ⟨u, rfl⟩
    have hjG : j ∈ G.cycleSpace ℚ := by
      rw [← h.cutSpace_eq_cycleSpace ℚ]
      exact hjD
    have hsupport : ∀ e ∉ S, j e = 0 := by
      intro e he
      have hec : e ∈ Sᶜ := Finset.mem_compl.mpr he
      have heq := hu ⟨e, hec⟩
      change u (D.tail e) = u (D.head e) at heq
      change ((D.incidence ℚ)ᵀ *ᵥ u) e = 0
      rw [D.transpose_incidence_mulVec, heq, sub_self]
    have hz := G.cycle_eq_zero_of_spanningTree_support ℚ a S hS j hjG hsupport
    have hreach : D.Reaches v b :=
      (D.connectivityGraph_reachable v b).mp (h.2.2.1.preconnected v b)
    exact (D.transpose_incidence_mulVec_eq_zero_iff u).mp hz v b hreach
  · have hc := ((G.mem_spanningTrees_iff_reaches_card a S).mp hS).2
    have hcard := h.2.2.2
    have hv : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨a⟩
    have hu : 0 < Fintype.card U := Fintype.card_pos_iff.mpr ⟨b⟩
    rw [Finset.card_compl, hc]
    omega

omit [DecidableEq U] [DecidableEq V] in
/-- Complementation characterizes both spanning tree families. -/
theorem Network.IsIncidenceDual.mem_spanningTrees_iff_compl
    (h : G.IsIncidenceDual D) (a : V) (b : U) (S : Finset E) :
    S ∈ G.spanningTrees a ↔ Sᶜ ∈ D.spanningTrees b := by
  classical
  constructor
  · exact h.compl_mem_spanningTrees a b S
  · intro hs
    simpa only [compl_compl] using h.symm.compl_mem_spanningTrees b a Sᶜ hs

omit [DecidableEq U] [DecidableEq V] in
/-- Dual networks have the same number of spanning trees. -/
theorem Network.IsIncidenceDual.card_spanningTrees_eq
    (h : G.IsIncidenceDual D) (a : V) (b : U) :
    (G.spanningTrees a).card = (D.spanningTrees b).card := by
  classical
  apply Finset.card_bij (fun S _ => Sᶜ)
  · intro S hs
    exact h.compl_mem_spanningTrees a b S hs
  · intro S _ T _ he
    simpa only [compl_compl] using congrArg (fun s : Finset E => sᶜ) he
  · intro T ht
    exact ⟨Tᶜ, h.symm.compl_mem_spanningTrees b a T ht, compl_compl T⟩

omit [DecidableEq E] in
/-- Equality of integer Laplacian cofactors, for arbitrary roots. -/
theorem Network.IsIncidenceDual.reducedLaplacian_singleton_det_eq
    (h : G.IsIncidenceDual D) (a : V) (b : U) :
    (G.reducedLaplacian {a} ℤ).det = (D.reducedLaplacian {b} ℤ).det := by
  classical
  rw [G.reducedLaplacian_singleton_det_eq_card_spanningTrees,
    D.reducedLaplacian_singleton_det_eq_card_spanningTrees, h.card_spanningTrees_eq a b]

end Dual

end Theorie.Reseaux
