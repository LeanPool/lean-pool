/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import LeanPool.WhitneyTwoIsomorphism.Graphes.GraphicIndependence

/-! # Independent-set augmentation via the graphic rank axioms -/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

namespace Theorie.Reseaux

variable {V E : Type*} [Fintype V] [DecidableEq E]

omit [Fintype V] in
/-- A rank-neutral edge remains neutral when the edge set is enlarged. -/
theorem Network.edgeRank_insert_eq_of_mono [Finite V] (G : Network V E)
    {S T : Finset E} (hST : S ⊆ T) (e : E)
    (h : G.edgeRank (insert e S) = G.edgeRank S) :
    G.edgeRank (insert e T) = G.edgeRank T := by
  let := Fintype.ofFinite V
  have hu : insert e S ∪ T = insert e T := by
    ext x
    simp only [Finset.mem_union, Finset.mem_insert]
    constructor
    · rintro ((rfl | hx) | hx)
      · exact Or.inl rfl
      · exact Or.inr (hST hx)
      · exact Or.inr hx
    · rintro (rfl | hx)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr hx
  have hi : S ⊆ insert e S ∩ T := by
    intro x hx
    exact Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hx,hST hx⟩
  have hs := G.edgeRank_submodular (insert e S) T
  rw [hu,h] at hs
  have hl := G.edgeRank_mono hi
  have ht := G.edgeRank_mono (Finset.subset_insert e T)
  omega

omit [Fintype V] in
/-- If every edge of T is rank-neutral over S, their union adds no rank. -/
theorem Network.edgeRank_union_eq_of_neutral [Finite V] (G : Network V E) (S T : Finset E)
    (h : ∀ e ∈ T, G.edgeRank (insert e S) = G.edgeRank S) :
    G.edgeRank (S ∪ T) = G.edgeRank S := by
  let := Fintype.ofFinite V
  induction T using Finset.induction_on with
  | empty => simp
  | @insert e T he ih =>
    have ht := ih (fun f hf => h f (Finset.mem_insert_of_mem hf))
    have hi := G.edgeRank_insert_eq_of_mono (T := S ∪ T)
      Finset.subset_union_left e (h e (Finset.mem_insert_self _ _))
    have hu : S ∪ insert e T = insert e (S ∪ T) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_insert]
      tauto
    rw [hu,hi,ht]

omit [Fintype V] in
/-- Augmentation of independent sets, on the actual indexed edges. -/
theorem Network.isEdgeIndependent_augmentation [Finite V] (G : Network V E)
    (I J : Finset E) (hI : G.IsEdgeIndependent I) (hJ : G.IsEdgeIndependent J)
    (hcard : I.card < J.card) :
    ∃ e ∈ J, e ∉ I ∧ G.IsEdgeIndependent (insert e I) := by
  classical
  let := Fintype.ofFinite V
  by_contra hn
  have hneutral (e : E) (he : e ∈ J) : G.edgeRank (insert e I) = G.edgeRank I := by
    by_cases hm : e ∈ I
    · rw [Finset.insert_eq_of_mem hm]
    · have hnot : ¬ G.IsEdgeIndependent (insert e I) :=
        fun hi => hn ⟨e,he,hm,hi⟩
      have hupper := G.edgeRank_le_card (insert e I)
      have hlower := G.edgeRank_mono (Finset.subset_insert e I)
      rw [Finset.card_insert_of_notMem hm] at hupper
      unfold Network.IsEdgeIndependent at hnot hI
      rw [Finset.card_insert_of_notMem hm] at hnot
      omega
  have heq := G.edgeRank_union_eq_of_neutral I J hneutral
  have hle := G.edgeRank_mono (S := J) (T := I ∪ J) Finset.subset_union_right
  unfold Network.IsEdgeIndependent at hI hJ
  omega

end Theorie.Reseaux
