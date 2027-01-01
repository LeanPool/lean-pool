/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import LeanPool.WhitneyTwoIsomorphism.Graphes.GraphicIndependence
public import LeanPool.WhitneyTwoIsomorphism.Graphes.RootedForests

/-! # Graphic rank and preservation of connectivity -/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

open scoped Matrix

namespace Theorie.Reseaux

variable {V E : Type*} [Fintype V]

/-- Rank plus the dimension of the component-potential space. -/
theorem Network.edgeRank_add_potentialDimension (G : Network V E) (S : Finset E) :
    G.edgeRank S +
      Module.finrank ℚ (LinearMap.ker (((G.restrictEdges S).incidence ℚ)ᵀ).mulVecLin) =
      Fintype.card V := by
  have h := LinearMap.finrank_range_add_finrank_ker (((G.restrictEdges S).incidence ℚ)ᵀ).mulVecLin
  rw [Matrix.finrank_range_mulVecLin] at h
  rw [Matrix.rank_transpose, Module.finrank_pi] at h
  exact h

theorem Network.edgePotentialKer_antitone (G : Network V E) {S T : Finset E}
    (hST : S ⊆ T) :
    LinearMap.ker (((G.restrictEdges T).incidence ℚ)ᵀ).mulVecLin ≤
      LinearMap.ker (((G.restrictEdges S).incidence ℚ)ᵀ).mulVecLin := by
  intro u hu
  apply LinearMap.mem_ker.mpr
  apply ((G.restrictEdges S).transpose_incidence_mulVec_eq_zero_iff u).mpr
  have ht := ((G.restrictEdges T).transpose_incidence_mulVec_eq_zero_iff u).mp
    (LinearMap.mem_ker.mp hu)
  intro a b hab
  exact ht a b (G.reaches_restrictEdges_mono hST hab)

omit [Fintype V] in
/-- For nested edge sets, equal rank is equivalent to equal reachability. -/
theorem Network.edgeRank_eq_iff_reaches [Finite V] (G : Network V E) {S T : Finset E}
    (hST : S ⊆ T) :
    G.edgeRank S = G.edgeRank T ↔
      ∀ a b : V, (G.restrictEdges T).Reaches a b → (G.restrictEdges S).Reaches a b := by
  classical
  let := Fintype.ofFinite V
  have hsub := G.edgePotentialKer_antitone hST
  have hs := G.edgeRank_add_potentialDimension S
  have ht := G.edgeRank_add_potentialDimension T
  constructor
  · intro hr a b hab
    have heq : LinearMap.ker (((G.restrictEdges T).incidence ℚ)ᵀ).mulVecLin =
        LinearMap.ker (((G.restrictEdges S).incidence ℚ)ᵀ).mulVecLin := by
      apply Submodule.eq_of_le_of_finrank_eq hsub
      omega
    let u : V → ℚ := fun v => if (G.restrictEdges S).Reaches a v then 1 else 0
    have hu : u ∈ LinearMap.ker (((G.restrictEdges S).incidence ℚ)ᵀ).mulVecLin := by
      apply LinearMap.mem_ker.mpr
      apply ((G.restrictEdges S).transpose_incidence_mulVec_eq_zero_iff u).mpr
      intro x y hxy
      have hiff : (G.restrictEdges S).Reaches a x ↔ (G.restrictEdges S).Reaches a y :=
        ⟨fun h => h.trans hxy, fun h => h.trans ((G.restrictEdges S).reaches_reverse_path hxy)⟩
      simp only [u,hiff]
    rw [← heq] at hu
    have huv := ((G.restrictEdges T).transpose_incidence_mulVec_eq_zero_iff u).mp
      (LinearMap.mem_ker.mp hu) a b hab
    by_contra hn
    have ha : (G.restrictEdges S).Reaches a a := Relation.ReflTransGen.refl
    simp [u,ha,hn] at huv
  · intro hr
    have heq : LinearMap.ker (((G.restrictEdges T).incidence ℚ)ᵀ).mulVecLin =
        LinearMap.ker (((G.restrictEdges S).incidence ℚ)ᵀ).mulVecLin := by
      apply le_antisymm hsub
      intro u hu
      apply LinearMap.mem_ker.mpr
      apply ((G.restrictEdges T).transpose_incidence_mulVec_eq_zero_iff u).mpr
      have h := ((G.restrictEdges S).transpose_incidence_mulVec_eq_zero_iff u).mp
        (LinearMap.mem_ker.mp hu)
      exact fun a b hab => h a b (hr a b hab)
    rw [heq] at ht
    omega

variable [DecidableEq E]

omit [Fintype V] in
/-- An inserted edge is rank-neutral exactly when its endpoints are already connected. -/
theorem Network.edgeRank_insert_eq_iff_reaches [Finite V] (G : Network V E) (S : Finset E) (e : E) :
    G.edgeRank (insert e S) = G.edgeRank S ↔
      (G.restrictEdges S).Reaches (G.tail e) (G.head e) := by
  let := Fintype.ofFinite V
  rw [eq_comm, G.edgeRank_eq_iff_reaches (Finset.subset_insert e S)]
  constructor
  · intro h
    apply h
    exact Relation.ReflTransGen.single (Or.inl ⟨⟨e,Finset.mem_insert_self _ _⟩,rfl,rfl⟩)
  · intro h a b hab
    apply (G.restrictEdges (insert e S)).reaches_transfer_of_edgePaths
      (G.restrictEdges S) _ hab
    intro f
    rcases Finset.mem_insert.mp f.property with hf | hf
    · change (G.restrictEdges S).Reaches (G.tail f.val) (G.head f.val)
      simpa only [hf] using h
    · exact Relation.ReflTransGen.single (Or.inl ⟨⟨f.val,hf⟩,rfl,rfl⟩)

omit [Fintype V] in
theorem Network.edgeRank_insert_eq_add_one_of_not_reaches [Finite V] (G : Network V E)
    (S : Finset E) (e : E) (h : ¬ (G.restrictEdges S).Reaches (G.tail e) (G.head e)) :
    G.edgeRank (insert e S) = G.edgeRank S + 1 := by
  let := Fintype.ofFinite V
  have hn : G.edgeRank (insert e S) ≠ G.edgeRank S :=
    fun he => h ((G.edgeRank_insert_eq_iff_reaches S e).mp he)
  have hlo : G.edgeRank S ≤ G.edgeRank (insert e S) :=
    G.edgeRank_mono (Finset.subset_insert e S)
  have hlt : G.edgeRank S < G.edgeRank (insert e S) :=
    lt_of_le_of_ne hlo (Ne.symm hn)
  have hhi := G.edgeRank_insert_le S e
  omega

end Theorie.Reseaux
