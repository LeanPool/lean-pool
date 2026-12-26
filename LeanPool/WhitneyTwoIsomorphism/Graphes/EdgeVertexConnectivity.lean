/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import LeanPool.WhitneyTwoIsomorphism.Graphes.EdgeSeparations

/-! # Edge separations and vertex connectivity
Keep the indexed edges until simplicity of the network has been established.
The two implications have deliberately different hypotheses. -/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

open Set Relation
namespace Theorie.Reseaux.Network
variable {V E : Type*} (G : Network V E)

theorem edgePartVertices_univ_iff (v : V) : v ∈ G.edgePartVertices (Set.univ : Set E) ↔
    ∃ e : E, G.tail e = v ∨ G.head e = v := by
  constructor
  · rintro ⟨e, _, he⟩
    exact ⟨e,he⟩
  · rintro ⟨e,he⟩
    exact ⟨e,Set.mem_univ _,he⟩

theorem edgePartVertices_cover (F : Set E) (v : V)
    (hv : ∃ e : E, G.tail e = v ∨ G.head e = v) :
    v ∈ G.edgePartVertices F ∨ v ∈ G.edgePartVertices Fᶜ := by
  classical
  obtain ⟨e,he⟩ := hv
  by_cases h : e ∈ F
  · exact Or.inl ⟨e,h,he⟩
  · exact Or.inr ⟨e,h,he⟩

theorem edgePartVertices_exclusive {F : Set E} {S : Set V} {v : V}
    (hB : G.edgePartBoundary F ⊆ S) (hv : v ∉ S) :
    ¬ (v ∈ G.edgePartVertices F ∧ v ∈ G.edgePartVertices Fᶜ) :=
  fun h => hv (hB h)

/-- A side containing two edges of a loopless simple network cannot be
supported on a vertex set of size at most two. -/
theorem exists_edgePartVertex_outside_of_two (hl : ∀ e, G.tail e ≠ G.head e)
    (hi : Function.Injective G.edgePair) {F : Set E}
    (hF : ∃ e ∈ F, ∃ f ∈ F, e ≠ f) (S : Finset V) (hS : S.card ≤ 2) :
    ∃ v ∈ G.edgePartVertices F, v ∉ (S : Set V) := by
  classical
  by_contra hn
  push Not at hn
  obtain ⟨e,he,f,hf,hef⟩ := hF
  have het := hn _ (G.tail_mem_edgePartVertices he)
  have heh := hn _ (G.head_mem_edgePartVertices he)
  have hft := hn _ (G.tail_mem_edgePartVertices hf)
  have hfh := hn _ (G.head_mem_edgePartVertices hf)
  have heS : ({G.tail e, G.head e} : Finset V) = S := by
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact het
      · exact heh
    · simpa [hl e] using hS
  have hft' : G.tail f = G.tail e ∨ G.tail f = G.head e := by
    have h : G.tail f ∈ ({G.tail e, G.head e} : Finset V) := heS.symm ▸ hft
    simpa using h
  have hfh' : G.head f = G.tail e ∨ G.head f = G.head e := by
    have h : G.head f ∈ ({G.tail e, G.head e} : Finset V) := heS.symm ▸ hfh
    simpa using h
  apply hef
  apply hi
  unfold edgePair
  rw [Sym2.eq_iff]
  rcases hft' with h₁ | h₁ <;> rcases hfh' with h₂ | h₂
  · exact False.elim (hl f (h₁.trans h₂.symm))
  · exact Or.inl ⟨h₁.symm,h₂.symm⟩
  · exact Or.inr ⟨h₂.symm,h₁.symm⟩
  · exact False.elim (hl f (h₁.trans h₂.symm))

/-- If all vertices are incident to an edge, an indexed separation with
exclusive vertices on both sides disconnects the graph after deletion. -/
theorem not_connected_induce_of_edgePart (hl : ∀ e, G.tail e ≠ G.head e)
    (hinc : ∀ v : V, ∃ e : E, G.tail e = v ∨ G.head e = v)
    {F : Set E} (S : Finset V) (hB : G.edgePartBoundary F ⊆ (S : Set V))
    {u v : V} (hu : u ∈ G.edgePartVertices F) (huS : u ∉ (S : Set V))
    (hv : v ∈ G.edgePartVertices Fᶜ) (hvS : v ∉ (S : Set V)) :
    ¬ ((G.simpleSupport hl).induce ((S : Set V)ᶜ)).Connected := by
  classical
  intro hc
  let R : Set V := (S : Set V)ᶜ
  let H := (G.simpleSupport hl).induce R
  let a : R := ⟨u,huS⟩
  let b : R := ⟨v,hvS⟩
  have hp : ReflTransGen H.Adj a b := (SimpleGraph.reachable_iff_reflTransGen a b).mp (hc a b)
  have hinv (x y : R) (hxy : H.Adj x y) (hx : x.val ∈ G.edgePartVertices F) :
      y.val ∈ G.edgePartVertices F := by
    rcases G.edgePartVertices_cover F y.val (hinc y.val) with hy | hy
    · exact hy
    · exact False.elim (G.not_adj_of_separated_vertices hB hx x.property hy y.property hxy)
  have hprop (w : R) (hw : ReflTransGen H.Adj a w) :
      w.val ∈ G.edgePartVertices F := by
    induction hw with
    | refl => exact hu
    | tail _ hxy ih => exact hinv _ _ hxy ih
  exact (G.edgePartVertices_exclusive hB hvS) ⟨hprop b hp,hv⟩

theorem no_edgeSeparation_of_three_connected (hl : ∀ e, G.tail e ≠ G.head e)
    (hi : Function.Injective G.edgePair)
    (hinc : ∀ v : V, ∃ e : E, G.tail e = v ∨ G.head e = v)
    (hc : IsVertexConnected (G.simpleSupport hl) 3) : ¬ G.HasEdgeSeparation 2 := by
  rintro ⟨F,hF,hC,S,hS,hB⟩
  obtain ⟨u,hu,huS⟩ := G.exists_edgePartVertex_outside_of_two hl hi hF S hS
  obtain ⟨v,hv,hvS⟩ := G.exists_edgePartVertex_outside_of_two hl hi (F := Fᶜ) hC S hS
  exact G.not_connected_induce_of_edgePart hl hinc S hB hu huS hv hvS (hc.2 S (by omega))

/-- Choose all edges incident to a vertex subset. -/
def incidentEdgePart (C : Set V) : Set E := {e | G.tail e ∈ C ∨ G.head e ∈ C}

theorem edgePartBoundary_incident_subset (hl : ∀ e, G.tail e ≠ G.head e) (C : Set V) :
    G.edgePartBoundary (G.incidentEdgePart C) ⊆ vertexBoundary (G.simpleSupport hl) C := by
  rintro v ⟨⟨e,he,hv⟩,⟨f,hf,hw⟩⟩
  have hn : v ∉ C := by
    intro h
    apply hf
    rcases hw with hw | hw
    · exact Or.inl (by rw [hw]; exact h)
    · exact Or.inr (by rw [hw]; exact h)
  apply (mem_vertexBoundary _).mpr
  refine ⟨hn, ?_⟩
  rcases he with he | he <;> rcases hv with hv | hv
  · exact False.elim (hn (by rw [← hv]; exact he))
  · exact ⟨G.tail e, he, Or.inl ⟨e,rfl,hv⟩⟩
  · exact ⟨G.head e, he, Or.inr ⟨e,hv,rfl⟩⟩
  · exact False.elim (hn (by rw [← hv]; exact he))

theorem incidentEdgePart_has_two (C : Set V) {v : V} (hv : v ∈ C)
    (h : ∃ e f : E, e ≠ f ∧ (G.tail e = v ∨ G.head e = v) ∧
      (G.tail f = v ∨ G.head f = v)) :
    ∃ e ∈ G.incidentEdgePart C, ∃ f ∈ G.incidentEdgePart C, e ≠ f := by
  obtain ⟨e,f,hef,he,hf⟩ := h
  have he' : e ∈ G.incidentEdgePart C := by
    rcases he with he | he
    · exact Or.inl (by rw [he]; exact hv)
    · exact Or.inr (by rw [he]; exact hv)
  have hf' : f ∈ G.incidentEdgePart C := by
    rcases hf with hf | hf
    · exact Or.inl (hf ▸ hv)
    · exact Or.inr (hf ▸ hv)
  exact ⟨e,he',f,hf',hef⟩

theorem incidentEdgePart_compl_has_two (hl : ∀ e, G.tail e ≠ G.head e)
    {C S : Set V} (hB : vertexBoundary (G.simpleSupport hl) C ⊆ S)
    {v : V} (hv : v ∉ C) (hvS : v ∉ S)
    (h : ∃ e f : E, e ≠ f ∧ (G.tail e = v ∨ G.head e = v) ∧
      (G.tail f = v ∨ G.head f = v)) :
    ∃ e ∉ G.incidentEdgePart C, ∃ f ∉ G.incidentEdgePart C, e ≠ f := by
  have hnot (e : E) (he : G.tail e = v ∨ G.head e = v) : e ∉ G.incidentEdgePart C := by
    intro hm
    apply hvS
    apply hB
    apply (mem_vertexBoundary _).mpr
    refine ⟨hv,?_⟩
    rcases hm with hm | hm <;> rcases he with he | he
    · exact False.elim (hv (by rw [← he]; exact hm))
    · exact ⟨G.tail e,hm,Or.inl ⟨e,rfl,he⟩⟩
    · exact ⟨G.head e,hm,Or.inr ⟨e,he,rfl⟩⟩
    · exact False.elim (hv (by rw [← he]; exact hm))
  obtain ⟨e,f,hef,he,hf⟩ := h
  exact ⟨e,hnot e he,f,hnot f hf,hef⟩

/-- With two incident indexed edges at every vertex and sufficiently many
vertices, absence of small edge separations implies vertex 3-connectivity. -/
theorem three_connected_of_no_edgeSeparation [Finite V] (hl : ∀ e, G.tail e ≠ G.head e)
    (hV : 3 < Nat.card V)
    (hinc : ∀ v : V, ∃ e f : E, e ≠ f ∧ (G.tail e = v ∨ G.head e = v) ∧
      (G.tail f = v ∨ G.head f = v)) (hno : ¬ G.HasEdgeSeparation 2) :
    IsVertexConnected (G.simpleSupport hl) 3 := by
  classical
  refine ⟨hV,?_⟩
  intro S hS
  let R : Set V := (S : Set V)ᶜ
  let H := (G.simpleSupport hl).induce R
  let : Fintype V := Fintype.ofFinite V
  have hcard : S.card < (Finset.univ : Finset V).card := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    omega
  obtain ⟨v,_,hv⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  let a : R := ⟨v,hv⟩
  let : Nonempty R := ⟨a⟩
  change H.Connected
  by_contra hn
  have hpair : ∃ u v : R, ¬ H.Reachable u v := by
    by_cases h : ∃ u v : R, ¬ H.Reachable u v
    · exact h
    · exfalso
      have hpre : H.Preconnected := by
        intro x y
        by_contra hxy
        exact h ⟨x,y,hxy⟩
      exact hn (show H.Connected from
        { preconnected := hpre, nonempty := ⟨a⟩ })
  obtain ⟨u,w,huw⟩ := hpair
  let D := H.connectedComponentMk u
  let C := componentVertices (G.simpleSupport hl) R D
  have hu : u.val ∈ C := by
    exact ⟨u, (show u ∈ D.supp from rfl), rfl⟩
  have hw : w.val ∉ C := by
    intro h
    obtain ⟨hwR,hwC⟩ := (mem_componentVertices_iff (G.simpleSupport hl)).mp h
    have h' : w ∈ D.supp := hwC
    exact huw (D.reachable_of_mem_supp (by rfl : u ∈ D.supp) h')
  have hB : vertexBoundary (G.simpleSupport hl) C ⊆ (S : Set V) := by
    intro x hx
    have h := vertexBoundary_componentVertices_subset (G.simpleSupport hl) R D hx
    simpa [R] using h
  apply hno
  exact ⟨G.incidentEdgePart C, G.incidentEdgePart_has_two C hu (hinc u.val),
    G.incidentEdgePart_compl_has_two hl hB hw w.property (hinc w.val),
    S, by omega, (G.edgePartBoundary_incident_subset hl C).trans hB⟩

end Theorie.Reseaux.Network
