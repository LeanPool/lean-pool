/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import LeanPool.WhitneyTwoIsomorphism.Graphes.GraphicBases

/-! # Bases of finite indexed edge sets -/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

namespace Theorie.Reseaux

variable {V E : Type*} [Fintype V] [DecidableEq E]

/-- A basis of S is an independent subset attaining its rank. -/
def Network.IsEdgeBasis (G : Network V E) (B S : Finset E) : Prop :=
  B ⊆ S ∧ G.IsEdgeIndependent B ∧ G.edgeRank B = G.edgeRank S

omit [Fintype V] in
/-- An independent family extends to one spanning its union with T. -/
theorem Network.exists_independent_extension [Finite V] (G : Network V E)
    (I T : Finset E) (hI : G.IsEdgeIndependent I) :
    ∃ B, I ⊆ B ∧ G.IsEdgeBasis B (I ∪ T) := by
  let := Fintype.ofFinite V
  induction T using Finset.induction_on with
  | empty =>
    rw [Finset.union_empty]
    exact ⟨I,fun _ hx => hx,fun _ hx => hx,hI,rfl⟩
  | @insert e T he ih =>
    obtain ⟨B,hIB,hBT,hB,hRank⟩ := ih
    have hu : I ∪ insert e T = insert e (I ∪ T) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_insert]
      tauto
    rw [hu]
    by_cases h : G.edgeRank (insert e B) = G.edgeRank B
    · have h' := G.edgeRank_insert_eq_of_mono hBT e h
      exact ⟨B,hIB,hBT.trans (Finset.subset_insert e _),hB,hRank.trans h'.symm⟩
    · have hen : e ∉ B := by
        intro hm
        exact h (by rw [Finset.insert_eq_of_mem hm])
      have hlow := G.edgeRank_mono (Finset.subset_insert e B)
      have hhigh := G.edgeRank_insert_le B e
      have hstep : G.edgeRank (insert e B) = G.edgeRank B + 1 := by omega
      have hnew : G.IsEdgeIndependent (insert e B) := by
        unfold Network.IsEdgeIndependent at hB ⊢
        rw [Finset.card_insert_of_notMem hen, hstep, hB]
      have hsub : insert e B ⊆ insert e (I ∪ T) := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (hBT hx)
      have hl := G.edgeRank_mono hsub
      have hh := G.edgeRank_insert_le (I ∪ T) e
      exact ⟨insert e B,hIB.trans (Finset.subset_insert e B),hsub,hnew,by omega⟩

omit [DecidableEq E] [Fintype V] in
theorem Network.exists_edgeBasis_extension [Finite V] (G : Network V E)
    {I S : Finset E} (hI : G.IsEdgeIndependent I) (hIS : I ⊆ S) :
    ∃ B, I ⊆ B ∧ G.IsEdgeBasis B S := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨B,hIB,hB⟩ := G.exists_independent_extension I S hI
  have h : I ∪ S = S := by
    ext x
    simp only [Finset.mem_union]
    exact ⟨fun hx => hx.elim (fun h => hIS h) id, Or.inr⟩
  rw [h] at hB
  exact ⟨B,hIB,hB⟩

omit [DecidableEq E] [Fintype V] in
theorem Network.exists_edgeBasis [Finite V] (G : Network V E) (S : Finset E) :
    ∃ B, G.IsEdgeBasis B S := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨B,_,hB⟩ := G.exists_edgeBasis_extension
    (G.isEdgeIndependent_empty) (Finset.empty_subset S)
  exact ⟨B,hB⟩

omit [Fintype V] [DecidableEq E] in
theorem Network.IsEdgeBasis.card_eq_rank {G : Network V E} {B S : Finset E}
    (h : G.IsEdgeBasis B S) : B.card = G.edgeRank S := by
  have hi : G.edgeRank B = B.card := h.2.1
  exact hi.symm.trans h.2.2

omit [Fintype V] [DecidableEq E] in
theorem Network.isEdgeBasis_iff_card (G : Network V E) (B S : Finset E) :
    G.IsEdgeBasis B S ↔ B ⊆ S ∧ G.IsEdgeIndependent B ∧ B.card = G.edgeRank S := by
  constructor
  · intro h
    exact ⟨h.1,h.2.1,h.card_eq_rank⟩
  · rintro ⟨hsub,hI,hcard⟩
    have hi : G.edgeRank B = B.card := hI
    exact ⟨hsub,hI,hi.trans hcard⟩

omit [Fintype V] in
/-- Bases are exactly the maximal independent subsets. -/
theorem Network.isEdgeBasis_iff_maximal [Finite V] (G : Network V E) (B S : Finset E) :
    G.IsEdgeBasis B S ↔ B ⊆ S ∧ G.IsEdgeIndependent B ∧
      ∀ e ∈ S, e ∉ B → ¬ G.IsEdgeIndependent (insert e B) := by
  let := Fintype.ofFinite V
  constructor
  · intro h
    refine ⟨h.1,h.2.1,?_⟩
    intro e he hn hi
    have hs : insert e B ⊆ S := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact he
      · exact h.1 hx
    have hr := G.edgeRank_mono hs
    have hc := h.card_eq_rank
    unfold Network.IsEdgeIndependent at hi
    rw [Finset.card_insert_of_notMem hn] at hi
    omega
  · rintro ⟨hsub,hI,hmax⟩
    obtain ⟨C,hBC,hC⟩ := G.exists_edgeBasis_extension hI hsub
    have hCB : C ⊆ B := by
      intro e he
      by_contra hn
      have heS : e ∈ S := hC.1 he
      have hs : insert e B ⊆ C := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact he
        · exact hBC hx
      exact hmax e heS hn (hC.2.1.mono hs)
    have hEq : C = B := by
      ext x
      exact ⟨fun hx => hCB hx,fun hx => hBC hx⟩
    simpa only [hEq] using hC

end Theorie.Reseaux
