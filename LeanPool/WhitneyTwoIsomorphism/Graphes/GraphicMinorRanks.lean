/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import LeanPool.WhitneyTwoIsomorphism.Graphes.GraphicContractionRank

/-! # Rank transport between subtype edge indices and the original labels -/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

open scoped Matrix

namespace Theorie.Reseaux

variable {V E : Type*} [DecidableEq E]

/-- Restricting twice computes the original rank on the image of the second set. -/
theorem Network.edgeRank_restrictEdges (G : Network V E) (S : Finset E)
    (T : Finset ↥S) :
    (G.restrictEdges S).edgeRank T = G.edgeRank (T.image Subtype.val) := by
  rw [(G.restrictEdges S).edgeRank_eq_span, G.edgeRank_eq_span]
  have h : (G.restrictEdges S).edgeColumnSpan ℚ T =
      G.edgeColumnSpan ℚ (T.image Subtype.val) := by
    unfold Network.edgeColumnSpan
    apply congrArg (Submodule.span ℚ)
    ext x
    constructor
    · rintro ⟨f,rfl⟩
      exact ⟨⟨f.val.val,Finset.mem_image_of_mem Subtype.val f.property⟩,rfl⟩
    · rintro ⟨f,rfl⟩
      obtain ⟨g,hg,hgf⟩ := Finset.mem_image.mp f.property
      refine ⟨⟨g,hg⟩,?_⟩
      change (G.incidence ℚ).col g.val = (G.incidence ℚ).col f.val
      rw [hgf]
  rw [h]

omit [DecidableEq E] in
theorem Network.edgeRank_restrictEdges_univ (G : Network V E) (S : Finset E) :
    (G.restrictEdges S).edgeRank Finset.univ = G.edgeRank S := by
  classical
  rw [G.edgeRank_restrictEdges]
  have h : (Finset.univ : Finset ↥S).image Subtype.val = S := by
    ext x
    constructor
    · intro hx
      obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp hx
      exact f.property
    · intro hx
      exact Finset.mem_image.mpr ⟨⟨x,hx⟩,Finset.mem_univ _,rfl⟩
  rw [h]

variable [Fintype E]

theorem Network.deleteEdge_rank (G : Network V E) (e : E)
    (T : Finset ↥(Finset.univ.erase e : Finset E)) :
    (G.deleteEdge e).edgeRank T = G.edgeRank (T.image Subtype.val) :=
  G.edgeRank_restrictEdges _ T

theorem Network.deleteEdge_rank_univ (G : Network V E) (e : E) :
    (G.deleteEdge e).edgeRank Finset.univ = G.edgeRank (Finset.univ.erase e) :=
  G.edgeRank_restrictEdges_univ _

variable [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- The rank identity on the actual minor, with the distinguished index absent. -/
theorem Network.contractEdge_rank [Finite V] (G : Network V E) (e : E)
    (T : Finset ↥(Finset.univ.erase e : Finset E)) :
    (G.contractEdge e).edgeRank T + G.edgeRank {e} =
      G.edgeRank (insert e (T.image Subtype.val)) := by
  let := Fintype.ofFinite V
  unfold Network.contractEdge
  rw [(G.contractNetwork e).edgeRank_restrictEdges]
  exact G.contract_rank_add_singleton _ e

omit [Fintype V] in
theorem Network.contractEdge_rank_univ [Finite V] (G : Network V E) (e : E) :
    (G.contractEdge e).edgeRank Finset.univ + G.edgeRank {e} =
      G.edgeRank Finset.univ := by
  let := Fintype.ofFinite V
  unfold Network.contractEdge
  rw [(G.contractNetwork e).edgeRank_restrictEdges_univ]
  have h := G.contract_rank_add_singleton (Finset.univ.erase e) e
  rwa [Finset.insert_erase (Finset.mem_univ e)] at h

end Theorie.Reseaux
