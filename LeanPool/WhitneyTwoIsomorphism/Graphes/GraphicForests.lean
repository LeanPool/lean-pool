/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import LeanPool.WhitneyTwoIsomorphism.Graphes.GraphicBasisExtension
public import LeanPool.WhitneyTwoIsomorphism.Graphes.GraphicRankConnectivity

/-! # Independent sets are precisely forests on the indexed edges -/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

namespace Theorie.Reseaux

variable {V E : Type*} [Fintype V] [DecidableEq E]

/-- Every retained edge is a bridge of the restriction. In particular
a loop is excluded and parallel edges cannot both be retained. -/
def Network.IsEdgeForest (G : Network V E) (S : Finset E) : Prop :=
  ∀ e ∈ S, ¬ (G.restrictEdges (S.erase e)).Reaches (G.tail e) (G.head e)

omit [Fintype V] in
theorem Network.isEdgeIndependent_iff_forest [Finite V] (G : Network V E) (S : Finset E) :
    G.IsEdgeIndependent S ↔ G.IsEdgeForest S := by
  let := Fintype.ofFinite V
  constructor
  · intro hI e he hr
    have hh := (G.edgeRank_insert_eq_iff_reaches (S.erase e) e).mpr hr
    rw [Finset.insert_erase he] at hh
    have heI := hI.mono (Finset.erase_subset e S)
    unfold Network.IsEdgeIndependent at hI heI
    rw [Finset.card_erase_of_mem he] at heI
    have hp := Finset.card_pos.mpr ⟨e,he⟩
    omega
  · intro hF
    obtain ⟨B,hB⟩ := G.exists_edgeBasis S
    have hr := (G.edgeRank_eq_iff_reaches hB.1).mp hB.2.2
    have hSB : S ⊆ B := by
      intro e he
      by_contra hn
      have hBE : B ⊆ S.erase e := by
        intro x hx
        exact Finset.mem_erase.mpr ⟨fun heq => hn (by simpa only [heq] using hx),hB.1 hx⟩
      have hpath : (G.restrictEdges S).Reaches (G.tail e) (G.head e) :=
        Relation.ReflTransGen.single (Or.inl ⟨⟨e,he⟩,rfl,rfl⟩)
      exact hF e he (G.reaches_restrictEdges_mono hBE (hr _ _ hpath))
    have hEq : B = S := by
      ext x
      exact ⟨fun hx => hB.1 hx,fun hx => hSB hx⟩
    simpa only [hEq] using hB.2.1

omit [Fintype V] in
theorem Network.isEdgeBasis_iff_spanningForest [Finite V] (G : Network V E) (B S : Finset E) :
    G.IsEdgeBasis B S ↔ B ⊆ S ∧ G.IsEdgeForest B ∧
      ∀ a b : V, (G.restrictEdges S).Reaches a b → (G.restrictEdges B).Reaches a b := by
  let := Fintype.ofFinite V
  constructor
  · intro h
    exact ⟨h.1,(G.isEdgeIndependent_iff_forest B).mp h.2.1,
      (G.edgeRank_eq_iff_reaches h.1).mp h.2.2⟩
  · rintro ⟨hsub,hF,hr⟩
    exact ⟨hsub,(G.isEdgeIndependent_iff_forest B).mpr hF,
      (G.edgeRank_eq_iff_reaches hsub).mpr hr⟩

omit [Fintype V] in
theorem Network.exists_spanningEdgeForest [Finite V] (G : Network V E) (S : Finset E) :
    ∃ B, B ⊆ S ∧ G.IsEdgeForest B ∧ B.card = G.edgeRank S ∧
      ∀ a b : V, (G.restrictEdges S).Reaches a b → (G.restrictEdges B).Reaches a b := by
  let := Fintype.ofFinite V
  obtain ⟨B,hB⟩ := G.exists_edgeBasis S
  exact ⟨B,hB.1,(G.isEdgeIndependent_iff_forest B).mp hB.2.1,hB.card_eq_rank,
    (G.edgeRank_eq_iff_reaches hB.1).mp hB.2.2⟩

omit [DecidableEq E] [Fintype V] in
theorem Network.not_isEdgeIndependent_of_loop [Finite V] (G : Network V E)
    {S : Finset E} {e : E} (he : e ∈ S) (hl : G.tail e = G.head e) :
    ¬ G.IsEdgeIndependent S := by
  classical
  let := Fintype.ofFinite V
  intro h
  apply (G.isEdgeIndependent_iff_forest S).mp h e he
  rw [hl]
  exact Relation.ReflTransGen.refl

omit [DecidableEq E] [Fintype V] in
theorem Network.not_isEdgeIndependent_of_parallel [Finite V] (G : Network V E)
    {S : Finset E} {e f : E} (he : e ∈ S) (hf : f ∈ S) (hne : f ≠ e)
    (hp : (G.tail f = G.tail e ∧ G.head f = G.head e) ∨
      (G.tail f = G.head e ∧ G.head f = G.tail e)) :
    ¬ G.IsEdgeIndependent S := by
  classical
  let := Fintype.ofFinite V
  intro h
  apply (G.isEdgeIndependent_iff_forest S).mp h e he
  have hmem : f ∈ S.erase e := Finset.mem_erase.mpr ⟨hne,hf⟩
  rcases hp with ⟨ht,hh⟩ | ⟨ht,hh⟩
  · exact Relation.ReflTransGen.single (Or.inl ⟨⟨f,hmem⟩,ht,hh⟩)
  · exact Relation.ReflTransGen.single (Or.inr ⟨⟨f,hmem⟩,ht,hh⟩)

end Theorie.Reseaux
