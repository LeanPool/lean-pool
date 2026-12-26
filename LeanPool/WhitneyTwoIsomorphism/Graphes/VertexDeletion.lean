/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import LeanPool.WhitneyTwoIsomorphism.Matroides.GraphicMatroidConnectivity

/-!
# Vertex stars and vertex deletion

Graphical constructions and connectivity properties used in Whitney reconstruction.
-/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

namespace Theorie.Reseaux

section WhitneyNonseparatingCocircuits

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

/-- The vertex star, expressed using the historical singleton cut. -/
noncomputable def whitneyVertexStar (G : Network V E) (v : V) : Finset E :=
  G.cutEdges {v}

omit [Fintype V] [DecidableEq E] in
theorem whitney_mem_vertexStar_iff (G : Network V E)
    (hl : ∀ e : E, G.tail e ≠ G.head e) (v : V) (e : E) :
    e ∈ whitneyVertexStar G v ↔ G.tail e = v ∨ G.head e = v := by
  classical
  rw [whitneyVertexStar, G.mem_cutEdges]
  simp only [Set.mem_singleton_iff]
  by_cases ht : G.tail e = v <;> by_cases hh : G.head e = v
  · exact False.elim (hl e (ht.trans hh.symm))
  · simp [ht, hh]
  · simp [ht, hh]
  · simp [ht, hh]

omit [Fintype V] in
theorem whitney_mem_vertexStar_compl_iff (G : Network V E)
    (hl : ∀ e : E, G.tail e ≠ G.head e) (v : V) (e : E) :
    e ∈ (whitneyVertexStar G v)ᶜ ↔ G.tail e ≠ v ∧ G.head e ≠ v := by
  rw [Finset.mem_compl, whitney_mem_vertexStar_iff G hl]
  exact not_or

end WhitneyNonseparatingCocircuits

section WhitneyThreeConnected

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

omit [Fintype E] [DecidableEq E] [Fintype V] in
theorem whitney_threeConnected_not_cutVertex [Finite V] (G : Network V E)
    (hl : ∀ e : E, G.tail e ≠ G.head e)
    (hc : IsVertexConnected (G.simpleSupport hl) 3) (v : V) :
    ¬ IsCutVertex G hl v := by
  classical
  let := Fintype.ofFinite V
  have h₂ : IsVertexConnected (G.simpleSupport hl) 2 :=
    isVertexConnected_mono (G.simpleSupport hl) (by decide) hc
  have ht := (G.isTwoVertexConnected_iff_isVertexConnected hl).mpr h₂
  exact ht.2.2 v

end WhitneyThreeConnected

section WhitneyInducedConnectedness

variable {V : Type*}

/-- Removing one vertex and fewer than two additional vertices preserves connectedness in a
    3-connected graph. -/
theorem whitney_induce_delete_connected (H : SimpleGraph V)
    (hc : IsVertexConnected H 3) (v : V)
    (S : Finset ↥(({v} : Set V)ᶜ)) (hS : S.card < 2) :
    ((H.induce ({v} : Set V)ᶜ).induce ((S : Set ↥(({v} : Set V)ᶜ))ᶜ)).Connected := by
  classical
  let T : Finset V := insert v (S.map (Function.Embedding.subtype _))
  have hT : T.card < 3 := by
    have hb : T.card ≤ S.card + 1 := by
      dsimp [T]
      rw [← Finset.card_map (Function.Embedding.subtype (fun x : V => x ∈ ({v} : Set V)ᶜ))]
      exact Finset.card_insert_le _ _
    omega
  have ht := hc.2 T hT
  let f : H.induce ((T : Set V)ᶜ) →g
      (H.induce ({v} : Set V)ᶜ).induce ((S : Set ↥(({v} : Set V)ᶜ))ᶜ) :=
    { toFun := fun x =>
        ⟨⟨x.val, by
          intro hx
          apply x.property
          have he : x.val = v := Set.mem_singleton_iff.mp hx
          change x.val ∈ T
          simp [T, he]⟩, by
          intro hx
          apply x.property
          change x.val ∈ T
          apply Finset.mem_insert_of_mem
          exact Finset.mem_map.mpr ⟨_, hx, rfl⟩⟩
      map_rel' := fun h => h }
  apply SimpleGraph.Connected.map f _ ht
  intro y
  have hy : y.val.val ∉ T := by
    intro hm
    rcases Finset.mem_insert.mp hm with he | he
    · exact y.val.property (Set.mem_singleton_iff.mpr he)
    · obtain ⟨z, hz, heq⟩ := Finset.mem_map.mp he
      have hzv : z = y.val := Subtype.ext heq
      exact y.property (hzv ▸ hz)
  refine ⟨⟨y.val.val, hy⟩, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  rfl

end WhitneyInducedConnectedness

section WhitneyInducedTwoConnected

variable {V : Type*} [Fintype V]

omit [Fintype V] in
theorem whitney_induce_delete_twoConnected [Finite V] (H : SimpleGraph V)
    (hc : IsVertexConnected H 3) (v : V) :
    IsVertexConnected (H.induce ({v} : Set V)ᶜ) 2 := by
  classical
  let := Fintype.ofFinite V
  refine ⟨?_, fun S hS => whitney_induce_delete_connected H hc v S hS⟩
  have hcard : Fintype.card {x : V // x = v} = 1 := by
    let : Unique {x : V // x = v} :=
      { default := ⟨v, rfl⟩
        uniq := fun x => Subtype.ext x.property }
    exact Fintype.card_unique
  have hcompl := Fintype.card_subtype_compl (fun x : V => x = v)
  rw [hcard] at hcompl
  change Fintype.card {x : V // x ≠ v} = Fintype.card V - 1 at hcompl
  have hmin := hc.1
  rw [Nat.card_eq_fintype_card] at hmin
  rw [Nat.card_eq_fintype_card]
  change 2 < Fintype.card {x : V // x ≠ v}
  omega

end WhitneyInducedTwoConnected

section WhitneyVertexDeletion

variable {V E : Type*} [Fintype E] [DecidableEq E]

/-- Delete a vertex and precisely the edges incident with it. -/
noncomputable def whitneyDeleteVertex (G : Network V E)
    (hl : ∀ e : E, G.tail e ≠ G.head e) (v : V) :
    Network {x : V // x ≠ v} ↥((whitneyVertexStar G v)ᶜ) where
  tail e := ⟨G.tail e.val,
    ((whitney_mem_vertexStar_compl_iff G hl v e.val).mp e.property).1⟩
  head e := ⟨G.head e.val,
    ((whitney_mem_vertexStar_compl_iff G hl v e.val).mp e.property).2⟩

theorem whitneyDeleteVertex_loopless (G : Network V E)
    (hl : ∀ e : E, G.tail e ≠ G.head e) (v : V) :
    ∀ e, (whitneyDeleteVertex G hl v).tail e ≠
      (whitneyDeleteVertex G hl v).head e := by
  intro e he
  exact hl e.val (congrArg Subtype.val he)

theorem whitneyDeleteVertex_adj_iff (G : Network V E)
    (hl : ∀ e : E, G.tail e ≠ G.head e) (v : V)
    (a b : {x : V // x ≠ v}) :
    (whitneyDeleteVertex G hl v).Adj a b ↔ G.Adj a.val b.val := by
  constructor
  · rintro (⟨e, ht, hh⟩ | ⟨e, ht, hh⟩)
    · exact Or.inl ⟨e.val, congrArg Subtype.val ht, congrArg Subtype.val hh⟩
    · exact Or.inr ⟨e.val, congrArg Subtype.val ht, congrArg Subtype.val hh⟩
  · rintro (⟨e, ht, hh⟩ | ⟨e, ht, hh⟩)
    · have he := (whitney_mem_vertexStar_compl_iff G hl v e).mpr
        ⟨ht ▸ a.property, hh ▸ b.property⟩
      exact Or.inl ⟨⟨e, he⟩, Subtype.ext ht, Subtype.ext hh⟩
    · have he := (whitney_mem_vertexStar_compl_iff G hl v e).mpr
        ⟨ht ▸ b.property, hh ▸ a.property⟩
      exact Or.inr ⟨⟨e, he⟩, Subtype.ext ht, Subtype.ext hh⟩

end WhitneyVertexDeletion

section WhitneyVertexDeletionSupport

variable {V E : Type*} [Fintype E] [DecidableEq E]

theorem whitneyDeleteVertex_support (G : Network V E)
    (hl : ∀ e : E, G.tail e ≠ G.head e) (v : V) :
    (whitneyDeleteVertex G hl v).simpleSupport
      (whitneyDeleteVertex_loopless G hl v) =
        (G.simpleSupport hl).induce ({v} : Set V)ᶜ := by
  ext a b
  exact whitneyDeleteVertex_adj_iff G hl v a b

theorem whitneyDeleteVertex_twoConnected [Finite V]
    (G : Network V E) (hl : ∀ e : E, G.tail e ≠ G.head e)
    (hc : IsVertexConnected (G.simpleSupport hl) 3) (v : V) :
    IsVertexConnected ((whitneyDeleteVertex G hl v).simpleSupport
      (whitneyDeleteVertex_loopless G hl v)) 2 := by
  let := Fintype.ofFinite V
  rw [whitneyDeleteVertex_support G hl v]
  exact whitney_induce_delete_twoConnected (G.simpleSupport hl) hc v

end WhitneyVertexDeletionSupport

section WhitneyVertexStarInjective

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

omit [DecidableEq E] [Fintype V] in
theorem whitney_threeConnected_vertexStar_injective [Finite V] (G : Network V E)
    (hl : ∀ e : E, G.tail e ≠ G.head e)
    (hc : IsVertexConnected (G.simpleSupport hl) 3) :
    Function.Injective (whitneyVertexStar G) := by
  classical
  let := Fintype.ofFinite V
  intro v w heq
  by_contra hvw
  let H := whitneyDeleteVertex G hl w
  let a : {x : V // x ≠ w} := ⟨v, hvw⟩
  have ht := whitneyDeleteVertex_twoConnected G hl hc w
  have h₂ := (H.isTwoVertexConnected_iff_isVertexConnected
    (whitneyDeleteVertex_loopless G hl w)).mpr ht
  have hn : ∀ e, H.tail e ≠ a ∧ H.head e ≠ a := by
    intro e
    have he : e.val ∉ whitneyVertexStar G w :=
      Finset.mem_compl.mp e.property
    have hv : e.val ∉ whitneyVertexStar G v := by
      rw [heq]
      exact he
    have hends := not_or.mp (fun h =>
      hv ((whitney_mem_vertexStar_iff G hl v e.val).mpr h))
    exact ⟨fun h => hends.1 (congrArg Subtype.val h),
      fun h => hends.2 (congrArg Subtype.val h)⟩
  have hall : ∀ b, b = a := fun b =>
    network_reaches_eq_of_no_incident H a hn (h₂.2.1 a b)
  have hcard : Fintype.card {x : V // x ≠ w} ≤ 1 :=
    Fintype.card_le_one_iff.mpr (fun b c => (hall b).trans (hall c).symm)
  have hmin := h₂.1
  omega

end WhitneyVertexStarInjective

end Theorie.Reseaux
