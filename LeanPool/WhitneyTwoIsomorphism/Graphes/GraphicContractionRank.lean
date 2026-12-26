/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import LeanPool.WhitneyTwoIsomorphism.Graphes.GraphicContraction
public import LeanPool.WhitneyTwoIsomorphism.Graphes.GraphicDeletion

/-! # The rank identity for indexed graphic contraction -/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

open scoped Matrix

namespace Theorie.Reseaux

variable {V E : Type*} [DecidableEq V] [DecidableEq E]

/-- Pullback identifies component potentials before and after contraction. -/
noncomputable def Network.contractPotentialEquiv [Fintype V] (G : Network V E)
    (S : Finset E) (e : E) :
    LinearMap.ker ((((G.contractNetwork e).restrictEdges S).incidence ℚ)ᵀ).mulVecLin ≃ₗ[ℚ]
      LinearMap.ker (((G.restrictEdges (insert e S)).incidence ℚ)ᵀ).mulVecLin where
  toFun u := ⟨fun v => u.val (G.contractVertex e v), by
    apply LinearMap.mem_ker.mpr
    apply ((G.restrictEdges (insert e S)).transpose_incidence_mulVec_eq_zero_iff _).mpr
    intro a b hab
    exact (((G.contractNetwork e).restrictEdges S).transpose_incidence_mulVec_eq_zero_iff u.val).mp
      (LinearMap.mem_ker.mp u.property) _ _ (G.reaches_contract_of_reaches S e hab)⟩
  map_add' u v := by
    apply Subtype.ext
    rfl
  map_smul' c u := by
    apply Subtype.ext
    rfl
  invFun u := ⟨fun v => u.val v.val, by
    apply LinearMap.mem_ker.mpr
    apply (((G.contractNetwork e).restrictEdges S).transpose_incidence_mulVec_eq_zero_iff _).mpr
    intro a b hab
    exact ((G.restrictEdges (insert e S)).transpose_incidence_mulVec_eq_zero_iff u.val).mp
      (LinearMap.mem_ker.mp u.property) _ _ (G.reaches_of_contract_reaches S e hab)⟩
  left_inv u := by
    apply Subtype.ext
    funext v
    change u.val (G.contractVertex e v.val) = u.val v
    rw [G.contractVertex_coe]
  right_inv u := by
    apply Subtype.ext
    funext v
    change u.val (G.contractVertex e v).val = u.val v
    exact (((G.restrictEdges (insert e S)).transpose_incidence_mulVec_eq_zero_iff u.val).mp
      (LinearMap.mem_ker.mp u.property) _ _ (G.reaches_contractVertex S e v)).symm

variable [Fintype V]

omit [DecidableEq E] in
/-- Contraction removes a vertex precisely when the edge is not a loop. -/
theorem Network.card_contractVertex (G : Network V E) (e : E) :
    Fintype.card (G.ContractVertex e) + (if G.tail e = G.head e then 0 else 1) =
      Fintype.card V := by
  by_cases h : G.tail e = G.head e
  · have eqv : G.ContractVertex e ≃ V :=
      { toFun := Subtype.val
        invFun := G.contractVertex e
        left_inv := G.contractVertex_coe e
        right_inv := by
          intro v
          rw [G.contractVertex_val]
          by_cases hv : v = G.head e
          · rw [ite_eq_left hv,h,hv]
          · rw [ite_eq_right hv] }
    simpa only [ite_eq_left h,Nat.add_zero] using Fintype.card_congr eqv
  · let eqv : G.ContractVertex e ≃ {v : V // v ≠ G.head e} :=
      { toFun := fun v => ⟨v.val,v.property.elim id (fun hv => by simpa only [hv] using h)⟩
        invFun := fun v => ⟨v.val,Or.inl v.property⟩
        left_inv := fun v => Subtype.ext rfl
        right_inv := fun v => Subtype.ext rfl }
    have hc : Fintype.card {v : V // v ≠ G.head e} = Fintype.card V - 1 := by
      simpa only [Fintype.card_subtype_eq] using
        (Fintype.card_subtype_compl (fun v : V => v = G.head e))
    rw [Fintype.card_congr eqv,hc,ite_eq_right h]
    have hp : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨G.tail e⟩
    omega

omit [Fintype V] in
/-- Graphic contraction realizes the matroid contraction rank identity. -/
theorem Network.contract_rank_add_singleton [Finite V] (G : Network V E) (S : Finset E) (e : E) :
    (G.contractNetwork e).edgeRank S + G.edgeRank {e} = G.edgeRank (insert e S) := by
  let := Fintype.ofFinite V
  have hc := (G.contractNetwork e).edgeRank_add_potentialDimension S
  have ho := G.edgeRank_add_potentialDimension (insert e S)
  have he := (G.contractPotentialEquiv S e).finrank_eq
  have hv := G.card_contractVertex e
  rw [G.edgeRank_singleton]
  omega

omit [Fintype V] in
theorem Network.contract_rank [Finite V] (G : Network V E) (S : Finset E) (e : E) :
    (G.contractNetwork e).edgeRank S = G.edgeRank (insert e S) - G.edgeRank {e} := by
  let := Fintype.ofFinite V
  have h := G.contract_rank_add_singleton S e
  omega

omit [Fintype V] in
theorem Network.contract_rank_of_nonloop [Finite V] (G : Network V E) (S : Finset E) (e : E)
    (h : G.tail e ≠ G.head e) :
    (G.contractNetwork e).edgeRank S + 1 = G.edgeRank (insert e S) := by
  let := Fintype.ofFinite V
  have hh := G.contract_rank_add_singleton S e
  rwa [G.edgeRank_singleton,ite_eq_right h] at hh

omit [DecidableEq E] [Fintype V] in
theorem Network.contract_rank_of_loop [Finite V] (G : Network V E) (S : Finset E) (e : E)
    (h : G.tail e = G.head e) :
    (G.contractNetwork e).edgeRank S = G.edgeRank S := by
  classical
  let := Fintype.ofFinite V
  have hh := G.contract_rank_add_singleton S e
  rw [G.edgeRank_singleton,ite_eq_left h,Nat.add_zero] at hh
  have hr := (G.edgeRank_insert_eq_iff_reaches S e).mpr (by
    rw [h]
    exact Relation.ReflTransGen.refl)
  exact hh.trans hr

omit [Fintype V] in
theorem Network.contract_independent_iff [Finite V] (G : Network V E) {S : Finset E} {e : E}
    (hne : e ∉ S) (hl : G.tail e ≠ G.head e) :
    (G.contractNetwork e).IsEdgeIndependent S ↔ G.IsEdgeIndependent (insert e S) := by
  let := Fintype.ofFinite V
  have hr := G.contract_rank_of_nonloop S e hl
  unfold Network.IsEdgeIndependent
  rw [Finset.card_insert_of_notMem hne]
  omega

end Theorie.Reseaux
