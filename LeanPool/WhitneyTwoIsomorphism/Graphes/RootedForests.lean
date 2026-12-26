/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import LeanPool.WhitneyTwoIsomorphism.Reseaux.RootedSelections

/-! # Structural characterization of rooted spanning forests

A forest is described by bridges, not by a determinant. The counting
identity of RootedSelections provides a spanning edge selection of minimum
size whenever the boundary is reachable. -/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

namespace Theorie.Reseaux

variable {V E F : Type*}

/-- Reachability is symmetric for the underlying undirected network. -/
theorem Network.reaches_reverse_path (G : Network V E) {a b : V}
    (h : G.Reaches a b) : G.Reaches b a := by
  change Relation.ReflTransGen G.Adj a b at h
  refine h.head_induction_on Relation.ReflTransGen.refl ?_
  intro x y hxy _ ih
  have hyx : G.Adj y x := by
    change G.Step x y ∨ G.Step y x at hxy
    rcases hxy with hxy | hyx
    · exact Or.inr hxy
    · exact Or.inl hyx
  exact ih.trans (Relation.ReflTransGen.single hyx)

/-- Replacing every edge by a path preserves reachability. -/
theorem Network.reaches_transfer_of_edgePaths (G : Network V E) (K : Network V F)
    (he : ∀ e : E, K.Reaches (G.tail e) (G.head e)) {a b : V}
    (h : G.Reaches a b) : K.Reaches a b := by
  change Relation.ReflTransGen G.Adj a b at h
  refine h.head_induction_on Relation.ReflTransGen.refl ?_
  intro x y hxy _ ih
  change G.Step x y ∨ G.Step y x at hxy
  rcases hxy with ⟨e, ht, hh⟩ | ⟨e, ht, hh⟩
  · have hp := he e
    rw [ht, hh] at hp
    exact hp.trans ih
  · have hp := K.reaches_reverse_path (he e)
    rw [ht, hh] at hp
    exact hp.trans ih

/-- Reachability in an edge restriction implies reachability in the full network. -/
theorem Network.reaches_of_restrictEdges (G : Network V E) (S : Finset E)
    {a b : V} (h : (G.restrictEdges S).Reaches a b) : G.Reaches a b := by
  apply (G.restrictEdges S).reaches_transfer_of_edgePaths G _ h
  intro e
  exact Relation.ReflTransGen.single (Or.inl ⟨e.val, rfl, rfl⟩)

/-- Enlarging the allowed edge set preserves reachability. -/
theorem Network.reaches_restrictEdges_mono (G : Network V E) {S T : Finset E}
    (hST : S ⊆ T) {a b : V} (h : (G.restrictEdges S).Reaches a b) :
    (G.restrictEdges T).Reaches a b := by
  apply (G.restrictEdges S).reaches_transfer_of_edgePaths (G.restrictEdges T) _ h
  intro e
  exact Relation.ReflTransGen.single (Or.inl ⟨⟨e.val, hST e.property⟩, rfl, rfl⟩)

section Finite

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

omit [DecidableEq E] [Fintype E] in
/-- Boundary access guarantees an edge selection of exactly interior size. -/
theorem Network.exists_rooted_edge_selection [Finite E] (G : Network V E) (B : Finset V)
    (hr : G.ReachesBoundary B) :
    ∃ S : Finset E, S.card = Fintype.card {v : V // v ∉ B} ∧
      (G.restrictEdges S).ReachesBoundary B := by
  classical
  let := Fintype.ofFinite E
  have hd := (G.reducedLaplacian_int_det_ne_zero_iff B).mpr hr
  have hc : (G.rootedEdgeSelections B).card ≠ 0 := by
    intro hz
    apply hd
    simp [G.reducedLaplacian_det_eq_card_rootedEdgeSelections B, hz]
  obtain ⟨s, hs⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hc)
  have hs' : (G.restrictEdges s.val).ReachesBoundary B := by
    simpa [Network.rootedEdgeSelections] using hs
  exact ⟨s.val, s.property, hs'⟩

omit [DecidableEq E] in
/-- Every boundary-reaching network has at least as many edges as interior vertices. -/
theorem Network.card_interior_le_card_edges (G : Network V E) (B : Finset V)
    (hr : G.ReachesBoundary B) : Fintype.card {v : V // v ∉ B} ≤ Fintype.card E := by
  classical
  obtain ⟨S, hS, _⟩ := G.exists_rooted_edge_selection B hr
  rw [← hS]
  exact Finset.card_le_univ S

/-- A spanning rooted forest: access to the boundary, at most one root in
    each component, and every indexed edge is a bridge. -/
def Network.IsRootedForest (G : Network V E) (B : Finset V) : Prop :=
  G.ReachesBoundary B ∧
    (∀ a ∈ B, ∀ b ∈ B, G.Reaches a b → a = b) ∧
    (∀ e : E, ¬ (G.restrictEdges (Finset.univ.erase e)).Reaches (G.tail e) (G.head e))

/-- A rooted forest is exactly a boundary-reaching network of minimum edge size. -/
theorem Network.isRootedForest_iff_reachesBoundary_card (G : Network V E) (B : Finset V) :
    G.IsRootedForest B ↔
      G.ReachesBoundary B ∧ Fintype.card E = Fintype.card {v : V // v ∉ B} := by
  classical
  constructor
  · rintro ⟨hr, hroot, hbridge⟩
    obtain ⟨S, hS, hsreach⟩ := G.exists_rooted_edge_selection B hr
    have hall : S = Finset.univ := by
      ext e
      simp only [Finset.mem_univ, iff_true]
      by_contra he
      obtain ⟨a, ha, hra⟩ := hsreach (G.tail e)
      obtain ⟨b, hb, hrb⟩ := hsreach (G.head e)
      have hef : G.Reaches (G.tail e) (G.head e) :=
        Relation.ReflTransGen.single (Or.inl ⟨e, rfl, rfl⟩)
      have hab : G.Reaches a b :=
        (G.reaches_reverse_path (G.reaches_of_restrictEdges S hra)).trans
          (hef.trans (G.reaches_of_restrictEdges S hrb))
      have hab' := hroot a ha b hb hab
      subst b
      have hp : (G.restrictEdges S).Reaches (G.tail e) (G.head e) :=
        hra.trans ((G.restrictEdges S).reaches_reverse_path hrb)
      have hsub : S ⊆ Finset.univ.erase e := by
        intro f hf
        apply Finset.mem_erase.mpr
        refine ⟨?_, Finset.mem_univ _⟩
        intro hfe
        exact he (hfe ▸ hf)
      exact hbridge e (G.reaches_restrictEdges_mono hsub hp)
    exact ⟨hr, by simpa [hall] using hS⟩
  · rintro ⟨hr, hc⟩
    refine ⟨hr, ?_, ?_⟩
    · intro a ha b hb hab
      by_contra hne
      have hr' : G.ReachesBoundary (B.erase b) := by
        intro v
        obtain ⟨c, hcb, hvc⟩ := hr v
        by_cases h : c = b
        · subst c
          exact ⟨a, Finset.mem_erase.mpr ⟨hne, ha⟩,
            hvc.trans (G.reaches_reverse_path hab)⟩
        · exact ⟨c, Finset.mem_erase.mpr ⟨h, hcb⟩, hvc⟩
      let f : {v : V // v ∉ B} → {v : V // v ∉ B.erase b} :=
        fun v => ⟨v.val, fun hv => v.property (Finset.mem_erase.mp hv).2⟩
      have hlt : Fintype.card {v : V // v ∉ B} < Fintype.card {v : V // v ∉ B.erase b} := by
        apply Fintype.card_lt_of_injective_not_surjective f
        · intro x y hxy
          apply Subtype.ext
          exact congrArg (fun z : {v : V // v ∉ B.erase b} => z.val) hxy
        · intro hs
          obtain ⟨x, hx⟩ := hs ⟨b, by simp⟩
          have hxb : x.val = b := congrArg Subtype.val hx
          exact x.property (hxb.symm ▸ hb)
      have hle := G.card_interior_le_card_edges (B.erase b) hr'
      omega
    · intro e hp
      let K := G.restrictEdges (Finset.univ.erase e)
      have he : ∀ f : E, K.Reaches (G.tail f) (G.head f) := by
        intro f
        by_cases h : f = e
        · subst f
          exact hp
        · exact Relation.ReflTransGen.single
            (Or.inl ⟨⟨f, Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩⟩, rfl, rfl⟩)
      have hk : K.ReachesBoundary B := by
        intro v
        obtain ⟨b, hb, hvb⟩ := hr v
        exact ⟨b, hb, G.reaches_transfer_of_edgePaths K he hvb⟩
      have hle := K.card_interior_le_card_edges B hk
      have hlt : (Finset.univ.erase e : Finset E).card < Fintype.card E :=
        Finset.card_lt_univ_of_notMem (x := e) (by simp)
      change Fintype.card {v : V // v ∉ B} ≤ Fintype.card ↥(Finset.univ.erase e) at hle
      rw [Fintype.card_coe] at hle
      omega

end Finite

end Theorie.Reseaux
