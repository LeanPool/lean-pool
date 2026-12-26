/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import LeanPool.WhitneyTwoIsomorphism.Matroides.MatroidTransport
public import LeanPool.WhitneyTwoIsomorphism.Matroides.GraphicMatroid
public import LeanPool.WhitneyTwoIsomorphism.Matroides.MatroidSeparations

/-! # Graphic matroid transport, duality and minors -/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

namespace Theorie.Reseaux
open Theorie.Matroides

variable {V E : Type*} [Fintype V] [DecidableEq E] [Fintype E]

section Transport

variable {W F : Type*} [Fintype W] [Fintype F] [DecidableEq F]

omit [Fintype E] [Fintype F] [DecidableEq F] in
theorem Network.graphicMatroid_map_ground (G : Network V E) (f : E ≃ F) :
    (G.graphicMatroid.mapEquiv f).E = Set.univ := by
  simp [Matroid.mapEquiv_ground_eq]

omit [Fintype E] [Fintype F] in
theorem Network.graphicMatroid_map_eq_iff_indep (G : Network V E) (H : Network W F) (f : E ≃ F) :
    G.graphicMatroid.mapEquiv f = H.graphicMatroid ↔
      ∀ I : Set E, G.graphicMatroid.Indep I ↔ H.graphicMatroid.Indep (f '' I) := by
  rw [Matroid.ext_iff_indep, G.graphicMatroid_map_ground, H.graphicMatroid_ground]
  simp only [Set.subset_univ, true_implies, true_and, Matroid.mapEquiv_indep_iff]
  constructor
  · intro h I
    simpa using h (I := f '' I)
  · intro h I
    simpa using h (f.symm '' I)

omit [Fintype E] [Fintype F] in
theorem Network.graphicMatroid_map_eq_iff_base (G : Network V E) (H : Network W F) (f : E ≃ F) :
    G.graphicMatroid.mapEquiv f = H.graphicMatroid ↔
      ∀ B : Set E, G.graphicMatroid.IsBase B ↔ H.graphicMatroid.IsBase (f '' B) := by
  have aux (B : Set E) :
      (G.graphicMatroid.mapEquiv f).IsBase (f '' B) ↔ G.graphicMatroid.IsBase B := by
    rw [Matroid.mapEquiv_eq_map]
    apply Matroid.map_image_isBase_iff
    rw [G.graphicMatroid_ground]
    exact Set.subset_univ _
  constructor
  · intro h B
    rw [← aux B, h]
  · intro h
    apply Matroid.ext_isBase (G.graphicMatroid_map_ground f |>.trans H.graphicMatroid_ground.symm)
    intro B _
    simpa using (aux (f.symm '' B)).trans (h (f.symm '' B))

omit [Fintype E] [Fintype F] in
theorem Network.graphicMatroid_map_eq_iff_rank [Finite F] (G : Network V E) (H : Network W F) (f :
    E ≃ F) :
    G.graphicMatroid.mapEquiv f = H.graphicMatroid ↔
      ∀ X : Set E, G.graphicMatroid.eRk X = H.graphicMatroid.eRk (f '' X) := by
  let := Fintype.ofFinite F
  have aux (X : Set E) : (G.graphicMatroid.mapEquiv f).eRk (f '' X) = G.graphicMatroid.eRk X := by
    rw [Matroid.mapEquiv_eq_map]
    apply Matroid.eRk_map
    rw [G.graphicMatroid_ground]
    exact Set.subset_univ _
  constructor
  · intro h X
    rw [← aux X, h]
  · intro h
    apply (matroid_eq_iff_eRk_of_rankFinite _ _).mpr
    refine ⟨G.graphicMatroid_map_ground f |>.trans H.graphicMatroid_ground.symm, ?_⟩
    intro X
    simpa using (aux (f.symm '' X)).trans (h (f.symm '' X))

omit [Fintype E] [Fintype F] in
theorem Network.graphicMatroid_map_eq_iff_circuit (G : Network V E) (H : Network W F) (f : E ≃ F) :
    G.graphicMatroid.mapEquiv f = H.graphicMatroid ↔
      ∀ C : Set E, G.graphicMatroid.IsCircuit C ↔ H.graphicMatroid.IsCircuit (f '' C) := by
  classical
  have aux (C : Set E) :
      (G.graphicMatroid.mapEquiv f).IsCircuit (f '' C) ↔ G.graphicMatroid.IsCircuit C := by
    exact matroid_mapEmbedding_image_isCircuit_iff G.graphicMatroid f.toEmbedding C
      (by rw [G.graphicMatroid_ground]; exact Set.subset_univ _)
  constructor
  · intro h C
    rw [← aux C, h]
  · intro h
    apply Matroid.ext_isCircuit
      (G.graphicMatroid_map_ground f |>.trans H.graphicMatroid_ground.symm)
    intro C _
    simpa using (aux (f.symm '' C)).trans (h (f.symm '' C))

omit [Fintype E] [Fintype F] in
theorem Network.graphicMatroid_map_eq_iff_historical_circuit [Finite E] [Finite F] (G : Network V E)
    (H : Network W F) (f : E ≃ F) :
    G.graphicMatroid.mapEquiv f = H.graphicMatroid ↔
      ∀ C : Finset E, IsCircuit G C ↔ IsCircuit H (C.map f.toEmbedding) := by
  classical
  let := Fintype.ofFinite E
  let := Fintype.ofFinite F
  rw [G.graphicMatroid_map_eq_iff_circuit H f]
  constructor
  · intro h C
    rw [← G.graphicMatroid_isCircuit_iff, ← H.graphicMatroid_isCircuit_iff]
    simpa only [Finset.coe_map, Equiv.toEmbedding_apply] using h (C : Set E)
  · intro h C
    have hc := h C.toFinite.toFinset
    rw [← G.graphicMatroid_isCircuit_iff, ← H.graphicMatroid_isCircuit_iff] at hc
    simpa only [Finset.coe_map, Equiv.toEmbedding_apply, Set.Finite.coe_toFinset] using hc

end Transport

open scoped Matroid

theorem Network.graphicMatroid_dual_isBase_iff (G : Network V E) (B : Finset E) :
    G.graphicMatroid✶.IsBase (B : Set E) ↔ G.IsEdgeBasis (Finset.univ \ B) Finset.univ := by
  rw [Matroid.dual_isBase_iff (by rw [G.graphicMatroid_ground]; exact Set.subset_univ _)]
  rw [G.graphicMatroid_ground, ← Finset.coe_univ, ← Finset.coe_sdiff, G.graphicMatroid_isBase_iff]

theorem Network.graphicMatroid_dual_rank (G : Network V E) (S : Finset E) :
    G.graphicMatroid✶.eRk (S : Set E) + (G.edgeRank Finset.univ : ℕ∞) =
      (G.edgeRank (Finset.univ \ S) : ℕ∞) + S.card := by
  have h := G.graphicMatroid.eRk_dual_add_eRank (S : Set E)
    (by rw [G.graphicMatroid_ground]; exact Set.subset_univ _)
  rw [G.graphicMatroid_eRank, G.graphicMatroid_ground, ← Finset.coe_univ,
    ← Finset.coe_sdiff, G.graphicMatroid_eRk] at h
  simpa using h

theorem Network.graphicMatroid_dual_isCircuit_iff (G : Network V E) (B : Finset E) :
    G.graphicMatroid✶.IsCircuit (B : Set E) ↔ IsBond G B :=
  G.graphicMatroid_isCocircuit_iff B

omit [Fintype E] in
theorem Network.graphicMatroid_dual_isCocircuit_iff [Finite E] (G : Network V E) (C : Finset E) :
    G.graphicMatroid✶.IsCocircuit (C : Set E) ↔ IsCircuit G C := by
  let := Fintype.ofFinite E
  rw [Matroid.dual_isCocircuit_iff, G.graphicMatroid_isCircuit_iff]

omit [Fintype E] in
theorem Network.graphicMatroid_isLoop_iff (G : Network V E) (e : E) :
    G.graphicMatroid.IsLoop e ↔ G.tail e = G.head e := by
  classical
  rw [← Matroid.singleton_isCircuit]
  rw [Matroid.isCircuit_iff_dep_forall_sdiff_singleton_indep]
  rw [← Matroid.not_indep_iff (by rw [G.graphicMatroid_ground]; exact Set.subset_univ _)]
  rw [← Finset.coe_singleton, G.graphicMatroid_indep_iff]
  have hi : G.IsEdgeIndependent ({e} : Finset E) ↔ G.tail e ≠ G.head e := by
    unfold Network.IsEdgeIndependent
    rw [G.edgeRank_singleton]
    by_cases h : G.tail e = G.head e <;> simp [h]
  rw [hi]
  simp

theorem Network.graphicMatroid_isColoop_iff (G : Network V E) (e : E) :
    G.graphicMatroid.IsColoop e ↔
      ¬ (G.restrictEdges (Finset.univ.erase e)).Reaches (G.tail e) (G.head e) := by
  rw [Matroid.isColoop_iff_sdiff_not_spanning]
  rw [Matroid.spanning_iff_eRk_le (by exact Set.sdiff_subset)]
  have hs : G.graphicMatroid.E \ ({e} : Set E) = ((Finset.univ.erase e : Finset E) : Set E) := by
    ext x
    simp
  rw [hs, G.graphicMatroid_eRank, G.graphicMatroid_eRk]
  have hle := G.edgeRank_mono (Finset.erase_subset e Finset.univ)
  have heq := G.edgeRank_erase_eq_iff_reaches (Finset.mem_univ e)
  constructor
  · intro hn hr
    apply hn
    rw [heq.mpr hr]
  · intro hn hr
    apply hn
    apply heq.mp
    have hh : G.edgeRank Finset.univ ≤ G.edgeRank (Finset.univ.erase e) := by exact_mod_cast hr
    exact le_antisymm hle hh

theorem Network.graphicMatroid_deleteEdge (G : Network V E) (e : E) :
    (G.deleteEdge e).graphicMatroid.mapEmbedding (Function.Embedding.subtype _) =
      G.graphicMatroid ＼ ({e} : Set E) := by
  classical
  have hg : ((G.deleteEdge e).graphicMatroid.mapEmbedding (Function.Embedding.subtype _)).E =
      (G.graphicMatroid ＼ ({e} : Set E)).E := by
    rw [Matroid.mapEmbedding_ground_eq, Network.graphicMatroid_ground, Matroid.delete_ground,
      G.graphicMatroid_ground]
    ext x
    simp
  apply Matroid.ext_indep hg
  intro I hI
  have hs : I ⊆ Set.range
      (Function.Embedding.subtype (fun x : E => x ∈ (Finset.univ.erase e : Finset E))) := by
    rw [← Set.image_univ]
    simpa only [Matroid.mapEmbedding_ground_eq, Network.graphicMatroid_ground] using hI
  rw [Matroid.mapEmbedding_indep_iff, and_iff_left hs, Matroid.delete_indep_iff]
  have hd : Disjoint I ({e} : Set E) := by
    rw [hg, Matroid.delete_ground] at hI
    exact Set.disjoint_left.mpr fun x hx he => (hI hx).2 he
  rw [and_iff_left hd]
  let T := (Subtype.val ⁻¹' I : Set ↥(Finset.univ.erase e : Finset E)).toFinite.toFinset
  have ht : (T : Set ↥(Finset.univ.erase e : Finset E)) = Subtype.val ⁻¹' I :=
    Set.Finite.coe_toFinset _
  have him : (T.image Subtype.val : Set E) = I :=
    by
    rw [Finset.coe_image, ht]
    exact Set.image_preimage_eq_iff.mpr hs
  change (G.deleteEdge e).graphicMatroid.Indep (Subtype.val ⁻¹' I) ↔ G.graphicMatroid.Indep I
  rw [← ht, ← him, Network.graphicMatroid_indep_iff, G.graphicMatroid_indep_iff]
  unfold Network.IsEdgeIndependent
  rw [G.deleteEdge_rank, Finset.card_image_of_injective _ Subtype.val_injective]

theorem Network.graphicMatroid_contractEdge_indep_iff [DecidableEq V]
    (G : Network V E) (e : E) (T : Finset ↥(Finset.univ.erase e : Finset E)) :
    (G.contractEdge e).graphicMatroid.Indep (T : Set ↥(Finset.univ.erase e : Finset E)) ↔
      (G.graphicMatroid ／ ({e} : Set E)).Indep (T.image Subtype.val : Set E) :=
    by
  classical
  have he : e ∉ T.image Subtype.val :=
    by
    intro h
    obtain ⟨x, _, hx⟩ :=
    Finset.mem_image.mp h
    have hp :=
    Finset.mem_erase.mp x.property
    exact hp.1 hx
  have hd : Disjoint (T.image Subtype.val : Set E) ({e} : Set E) :=
    by
    simp
  have hr :=
    G.contractEdge_rank e T
  have hc : (T.image Subtype.val).card = T.card :=
    Finset.card_image_of_injective _ Subtype.val_injective
  have hci : (insert e (T.image Subtype.val)).card = T.card + 1 :=
    by
    rw [Finset.card_insert_of_notMem he, hc]
  rw [Network.graphicMatroid_indep_iff]
  by_cases hl : G.tail e = G.head e
  · have hm : G.graphicMatroid.IsLoop e :=
    (G.graphicMatroid_isLoop_iff e).2 hl
    rw [Matroid.contract_eq_delete_of_subset_loops (Set.singleton_subset_iff.mpr hm),
      Matroid.delete_indep_iff, and_iff_left hd, G.graphicMatroid_indep_iff]
    have hz : G.edgeRank ({e} : Finset E) = 0 :=
    by rw [G.edgeRank_singleton, ite_eq_left hl]
    have hi : G.edgeRank (insert e (T.image Subtype.val)) = G.edgeRank (T.image Subtype.val) :=
    by
      apply (G.edgeRank_insert_eq_iff_reaches _ _).2
      rw [hl]
      exact Relation.ReflTransGen.refl
    rw [hz, Nat.add_zero, hi] at hr
    unfold Network.IsEdgeIndependent
    rw [hr, hc]
  · have hn : G.graphicMatroid.IsNonloop e :=
    by
      apply (Matroid.not_isLoop_iff (by rw [G.graphicMatroid_ground]; exact Set.mem_univ e)).1
      exact fun h => hl ((G.graphicMatroid_isLoop_iff e).1 h)
    rw [hn.indep.contract_indep_iff, and_iff_right hd]
    rw [Set.union_singleton, ← Finset.coe_insert, G.graphicMatroid_indep_iff]
    have ho : G.edgeRank ({e} : Finset E) = 1 :=
    by rw [G.edgeRank_singleton, ite_eq_right hl]
    rw [ho] at hr
    unfold Network.IsEdgeIndependent
    rw [← hr, hci]
    omega

theorem Network.graphicMatroid_contractEdge [DecidableEq V] (G : Network V E) (e : E) :
    (G.contractEdge e).graphicMatroid.mapEmbedding
      (Function.Embedding.subtype _) =
      G.graphicMatroid ／ ({e} : Set E) :=
    by
  classical
  have hg : ((G.contractEdge e).graphicMatroid.mapEmbedding
      (Function.Embedding.subtype _)).E =
      (G.graphicMatroid ／ ({e} : Set E)).E :=
    by
    rw [Matroid.mapEmbedding_ground_eq, Network.graphicMatroid_ground, Matroid.contract_ground,
      G.graphicMatroid_ground]
    ext x
    simp
  apply Matroid.ext_indep hg
  intro I hI
  have hs : I ⊆ Set.range
      (Function.Embedding.subtype (fun x : E => x ∈ (Finset.univ.erase e : Finset E))) :=
    by
    rw [← Set.image_univ]
    simpa only [Matroid.mapEmbedding_ground_eq, Network.graphicMatroid_ground] using hI
  rw [Matroid.mapEmbedding_indep_iff, and_iff_left hs]
  let T :=
    (Subtype.val ⁻¹' I : Set ↥(Finset.univ.erase e : Finset E)).toFinite.toFinset
  have ht : (T : Set ↥(Finset.univ.erase e : Finset E)) = Subtype.val ⁻¹' I :=
    Set.Finite.coe_toFinset _
  have him : (T.image Subtype.val : Set E) = I := by
    rw [Finset.coe_image, ht]
    exact Set.image_preimage_eq_iff.mpr hs
  change (G.contractEdge e).graphicMatroid.Indep (Subtype.val ⁻¹' I) ↔
    (G.graphicMatroid ／ ({e} : Set E)).Indep I
  rw [← ht, ← him]
  exact G.graphicMatroid_contractEdge_indep_iff e T

end Theorie.Reseaux

namespace Theorie.Reseaux

section LocalEdgeEquivalence

variable {E F : Type*}

/-- The induced map between edge subtypes for corresponding restrictions. -/
def whitneyLocalEdgeEquiv (f : E ≃ F) (S : Finset E) :
    ↥S ≃ ↥(S.map f.toEmbedding) where
  toFun e := ⟨f e.val, Finset.mem_map.mpr ⟨e.val, e.property, rfl⟩⟩
  invFun x := ⟨f.symm x.val, by
    obtain ⟨e, he, hex⟩ := Finset.mem_map.mp x.property
    change f e = x.val at hex
    rw [← hex, Equiv.symm_apply_apply]
    exact he⟩
  left_inv e := Subtype.ext (f.symm_apply_apply e.val)
  right_inv x := Subtype.ext (f.apply_symm_apply x.val)

@[simp] theorem whitneyLocalEdgeEquiv_val
    (f : E ≃ F) (S : Finset E) (e : ↥S) :
    (whitneyLocalEdgeEquiv f S e).val = f e.val := rfl

@[simp] theorem whitneyLocalEdgeEquiv_symm_val
    (f : E ≃ F) (S : Finset E) (x : ↥(S.map f.toEmbedding)) :
    ((whitneyLocalEdgeEquiv f S).symm x).val = f.symm x.val := rfl

end LocalEdgeEquivalence

end Theorie.Reseaux

namespace Theorie.Reseaux
open Theorie.Matroides
section WhitneyLambdaTransport
variable {V E W F : Type*} [Fintype V] [Finite E] [DecidableEq E] [Fintype W] [Finite F]
    [DecidableEq F]

theorem whitney_lambda_image_eq
    (G : Network V E) (H : Network W F) (f : E ≃ F)
    (hm : G.graphicMatroid.mapEquiv f = H.graphicMatroid)
    (X : Set E) :
    matroidLambda G.graphicMatroid X = matroidLambda H.graphicMatroid (f '' X) := by
  classical
  let := Fintype.ofFinite E
  let := Fintype.ofFinite F
  have hr := (G.graphicMatroid_map_eq_iff_rank H f).mp hm
  have hc : f '' Xᶜ = (f '' X)ᶜ := by
    ext y
    simp
  have hu : f '' (Set.univ : Set E) = (Set.univ : Set F) := by simp
  unfold matroidLambda matroidNatRank
  rw [G.graphicMatroid_ground, H.graphicMatroid_ground]
  have hsE : (Set.univ : Set E) \ X = Xᶜ := by
    ext x
    simp
  have hsF : (Set.univ : Set F) \ (f '' X) = (f '' X)ᶜ := by
    ext x
    simp
  rw [hsE, hsF]
  rw [hr X, hr Xᶜ, hr Set.univ, hc, hu]

end WhitneyLambdaTransport
end Theorie.Reseaux
namespace Theorie.Reseaux
open Theorie.Matroides
section WhitneySeparationTransport
variable {V E W F : Type*} [Fintype V] [Finite E] [DecidableEq E] [Fintype W] [Finite F]
    [DecidableEq F]

theorem whitney_exactTwoSeparation_image
    (G : Network V E) (H : Network W F) (f : E ≃ F)
    (hm : G.graphicMatroid.mapEquiv f = H.graphicMatroid) (X : Set E)
    (hs : MatroidExactKSeparation G.graphicMatroid 2 X) :
    MatroidExactKSeparation H.graphicMatroid 2 (f '' X) := by
  classical
  let := Fintype.ofFinite E
  let := Fintype.ofFinite F
  obtain ⟨_, h1, h2, hl⟩ := (matroid_exactTwoSeparation_iff G.graphicMatroid X).mp hs
  have hc : f '' Xᶜ = (f '' X)ᶜ := by
    ext y
    simp
  have hn (S : Set E) : (f '' S).ncard = S.ncard :=
    Set.ncard_image_of_injective S f.injective
  apply (matroid_exactTwoSeparation_iff H.graphicMatroid _).mpr
  refine ⟨by simp, ?_, ?_, ?_⟩
  · rw [hn]
    exact h1
  · have hG : G.graphicMatroid.E \ X = Xᶜ := by
      ext e
      simp
    have hH : H.graphicMatroid.E \ (f '' X) = (f '' X)ᶜ := by
      ext e
      simp
    rw [hG] at h2
    rw [hH, ← hc, hn]
    exact h2
  · rw [← whitney_lambda_image_eq G H f hm X]
    exact hl

end WhitneySeparationTransport
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyPartitionInductionStep
open Theorie.Matroides
universe u v
variable {V W : Type u} {E F : Type v}
variable [Fintype V] [Fintype W] [Fintype E] [Fintype F]

omit [Fintype E] [Fintype F] [Fintype W] in
open Classical in
theorem whitney_graphicMatroid_decEq_congr
    (G : Network V E) (i j : DecidableEq E) :
    @Network.graphicMatroid V E _ i G = @Network.graphicMatroid V E _ j G := by
  have h : i = j := Subsingleton.elim _ _
  cases h
  rfl

end WhitneyPartitionInductionStep
end Theorie.Reseaux
