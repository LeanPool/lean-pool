/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.Matrix.Rank
public import LeanPool.WhitneyTwoIsomorphism.Graphes.Incidence
public import LeanPool.WhitneyTwoIsomorphism.Reseaux.Dirichlet

/-! # Incidence spaces of finite networks

The simple graph used here records reachability only. Loops are omitted
from its adjacency relation, but all edge indices remain in the incidence
matrix. The kernel of the transposed incidence is the space of potentials
on the connected components. -/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

open scoped Matrix

namespace Theorie.Reseaux

variable {V E : Type*}

/-- Loopless support for connectivity, including networks with loops. -/
def Network.connectivityGraph (G : Network V E) : SimpleGraph V where
  Adj a b := a ≠ b ∧ G.Adj a b
  symm := ⟨by
    intro a b h
    exact ⟨Ne.symm h.1, Or.elim h.2 Or.inr Or.inl⟩⟩
  loopless := ⟨by
    intro a h
    exact h.1 rfl⟩

/-- Removing loops from the support does not change reachability. -/
theorem Network.connectivityGraph_reachable (G : Network V E) (a b : V) :
    G.connectivityGraph.Reachable a b ↔ G.Reaches a b := by
  rw [SimpleGraph.reachable_iff_reflTransGen]
  constructor
  · intro h
    change Relation.ReflTransGen G.Adj a b
    refine h.head_induction_on Relation.ReflTransGen.refl ?_
    intro x y hxy _ ih
    exact (Relation.ReflTransGen.single hxy.2).trans ih
  · intro h
    change Relation.ReflTransGen G.Adj a b at h
    refine h.head_induction_on Relation.ReflTransGen.refl ?_
    intro x y hxy _ ih
    by_cases h : x = y
    · subst y
      exact ih
    · exact (Relation.ReflTransGen.single (show G.connectivityGraph.Adj x y from ⟨h, hxy⟩)).trans ih

/-- A potential is constant on reachable vertices iff its edge differences vanish. -/
theorem Network.endpoint_eq_iff_reaches_eq (G : Network V E) {R : Type*}
    (u : V → R) :
    (∀ e : E, u (G.tail e) = u (G.head e)) ↔
      ∀ a b : V, G.Reaches a b → u a = u b := by
  constructor
  · intro hu a b h
    change Relation.ReflTransGen G.Adj a b at h
    refine h.head_induction_on rfl ?_
    intro x y hxy _ ih
    have heq : u x = u y := by
      rcases hxy with ⟨e, ht, hh⟩ | ⟨e, ht, hh⟩
      · simpa only [ht, hh] using hu e
      · simpa only [ht, hh] using (hu e).symm
    exact heq.trans ih
  · intro hu e
    exact hu _ _ (Relation.ReflTransGen.single (Or.inl ⟨e, rfl, rfl⟩))

/-- Characterization of the kernel of the transpose over an arbitrary ring. -/
theorem Network.transpose_incidence_mulVec_eq_zero_iff [Fintype V]
    (G : Network V E) {R : Type*} [Ring R] (u : V → R) :
    (G.incidence R)ᵀ *ᵥ u = 0 ↔
      ∀ a b : V, G.Reaches a b → u a = u b := by
  rw [← G.endpoint_eq_iff_reaches_eq u]
  constructor
  · intro h e
    have he := congrFun h e
    rw [G.transpose_incidence_mulVec] at he
    exact sub_eq_zero.mp he
  · intro h
    funext e
    change ((G.incidence R)ᵀ *ᵥ u) e = 0
    rw [G.transpose_incidence_mulVec, h e, sub_self]

section Linear

variable [Fintype V] (G : Network V E) (K : Type*) [Field K]

/-- Pullback along the component quotient identifies component potentials
    with the kernel of the transpose. No root or representative is chosen. -/
noncomputable def Network.componentPotentialEquiv :
    (G.connectivityGraph.ConnectedComponent → K) ≃ₗ[K]
      LinearMap.ker ((G.incidence K)ᵀ).mulVecLin where
  toFun f := ⟨fun v => f (G.connectivityGraph.connectedComponentMk v), by
    apply LinearMap.mem_ker.mpr
    apply (G.transpose_incidence_mulVec_eq_zero_iff _).mpr
    intro a b h
    exact congrArg f (SimpleGraph.ConnectedComponent.sound ((G.connectivityGraph_reachable a
        b).mpr h))⟩
  invFun u := SimpleGraph.ConnectedComponent.lift (G := G.connectivityGraph)
    (fun v => u.val v) (by
    intro a b p _hp
    have hu : (G.incidence K)ᵀ *ᵥ u.val = 0 := LinearMap.mem_ker.mp u.property
    exact (G.transpose_incidence_mulVec_eq_zero_iff u.val).mp hu a b
      ((G.connectivityGraph_reachable a b).mp p.reachable))
  left_inv f := by
    funext c
    refine SimpleGraph.ConnectedComponent.ind (G := G.connectivityGraph) ?_ c
    intro v
    rfl
  right_inv u := by
    apply Subtype.ext
    funext v
    rfl
  map_add' f g := by
    apply Subtype.ext
    funext v
    rfl
  map_smul' c f := by
    apply Subtype.ext
    funext v
    rfl

/-- Dimension of the space of potentials with zero edge differences. -/
theorem Network.finrank_ker_transpose_incidence :
    Module.finrank K (LinearMap.ker ((G.incidence K)ᵀ).mulVecLin) =
      Nat.card G.connectivityGraph.ConnectedComponent := by
  classical
  let : Fintype G.connectivityGraph.ConnectedComponent := Fintype.ofFinite _
  calc
    _ = Module.finrank K (G.connectivityGraph.ConnectedComponent → K) :=
      (G.componentPotentialEquiv K).finrank_eq.symm
    _ = _ := by rw [Module.finrank_pi, Nat.card_eq_fintype_card]

variable [Fintype E]

/-- Cycle space: arbitrary signed edge flows with zero divergence. -/
noncomputable abbrev Network.cycleSpace : Submodule K (E → K) :=
  LinearMap.ker (G.incidence K).mulVecLin

/-- Cut space: edge differences of vertex potentials. -/
noncomputable abbrev Network.cutSpace : Submodule K (E → K) :=
  LinearMap.range ((G.incidence K)ᵀ).mulVecLin

omit [Fintype E] in
/-- Rank-nullity applied to the gradient map. -/
theorem Network.finrank_cutSpace_add_components :
    Module.finrank K (G.cutSpace K) + Nat.card G.connectivityGraph.ConnectedComponent =
      Fintype.card V := by
  have h := LinearMap.finrank_range_add_finrank_ker ((G.incidence K)ᵀ).mulVecLin
  rw [G.finrank_ker_transpose_incidence K, Module.finrank_pi] at h
  exact h

omit [Fintype E] in
/-- Incidence rank, including isolated vertices and loops. -/
theorem Network.incidence_rank [Finite E] :
    (G.incidence K).rank = Fintype.card V - Nat.card G.connectivityGraph.ConnectedComponent := by
  have h := G.finrank_cutSpace_add_components K
  have hrank : Module.finrank K (G.cutSpace K) = (G.incidence K)ᵀ.rank :=
    Matrix.finrank_range_mulVecLin _
  rw [hrank, Matrix.rank_transpose] at h
  omega

omit [Fintype E] in
/-- Dimension of the cut space. -/
theorem Network.finrank_cutSpace :
    Module.finrank K (G.cutSpace K) = Fintype.card V - Nat.card
        G.connectivityGraph.ConnectedComponent := by
  have h := G.finrank_cutSpace_add_components K
  omega

/-- Dimension of the cycle space (subtraction is parenthesized in Nat). -/
theorem Network.finrank_cycleSpace :
    Module.finrank K (G.cycleSpace K) = Fintype.card E - (Fintype.card V
        - Nat.card G.connectivityGraph.ConnectedComponent) := by
  have h := LinearMap.finrank_range_add_finrank_ker (G.incidence K).mulVecLin
  rw [Matrix.finrank_range_mulVecLin] at h
  change (G.incidence K).rank + Module.finrank K (G.cycleSpace K) = Module.finrank K (E → K) at h
  rw [G.incidence_rank K, Module.finrank_pi] at h
  omega

end Linear

end Theorie.Reseaux
