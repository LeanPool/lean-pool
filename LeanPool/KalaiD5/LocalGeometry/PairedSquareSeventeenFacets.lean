/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.PairedSquareFacets
public import LeanPool.KalaiD5.LocalGeometry.PairedSquareSeventeenLabelling

/-!
# Two square pyramids on a common square base with seventeen edges: the facet table

Setting (PQ), as in `PairedSquareSeventeenNonEdges.lean`. Write `V(F)` for
`extremePoints ℝ (F : Set E)`. The public result is
`PolytopeSet.exists_pairedSquareFacets_labelling`: for the labelling `σ`
(`exists_pairedSquare_labelling_of_seventeen`), the vertex sets of the facets of `X` are exactly the
images under `σ` of the eight members of `pairedSquareFacets`.

* Step 8, first part: every facet has four or five vertices
  (`ncard_extremePoints_facet_le_five_of_shared_base`), and one with five vertices is of kind S or
  Z (`five_vertex_counts`). By `#S = 2` and `#Z = 1`, a facet other than `Q₁ = σ0123X`,
  `Q₂ = σ0123Y` and `Z₀ = σ03XYw` is a tetrahedron.
* Steps 6-7 (`exists_facet_extremePoints_eq_image`): at a vertex `σ i` of degree four, the facet
  through `σ i` meeting the neighbours of `σ i` in `σ t` (`existsUnique_facet_inter_neighbours_eq`,
  DV) is none of `Q₁, Q₂, Z₀`, so it is a tetrahedron and its vertex set is `σ (insert i t)`. At
  `w` this gives `M_X = w23X`, `M_Y = w23Y`, `M = w2XY`; at `0` it gives `B = 01XY`; at `1` it
  gives `D = 12XY`.
* Step 8, second part: the five tetrahedra are distinct facets with four vertices, so by `#T = 5`
  they are all of them (`Function.Injective.bijective_of_nat_card_le`).
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

namespace PolytopeSet

/-! ### Helpers -/

/-- A vertex of a face `G` of `X` is a vertex of `X` lying in `G`. -/
private theorem mem_extremePoints_face {G : Face X} {w : E} :
    w ∈ extremePoints ℝ (G : Set E) ↔ w ∈ (G : Set E) ∧ w ∈ extremePoints ℝ X := by
  have h : extremePoints ℝ (G : Set E) = (G : Set E) ∩ extremePoints ℝ X :=
    G.isFaceOf.extremePoints_eq
  rw [h]
  rfl

/-- A type with two elements has no three distinct elements. -/
private theorem false_of_natCard_eq_two {α : Type*} (h : Nat.card α = 2) {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : False := by
  obtain ⟨u, v, -, huv⟩ := Nat.card_eq_two_iff.1 h
  have hmem : ∀ z : α, z = u ∨ z = v := fun z ↦ by
    have : z ∈ ({u, v} : Set α) := huv ▸ mem_univ z
    exact this
  rcases hmem a with rfl | rfl <;> rcases hmem b with rfl | rfl <;> rcases hmem c with rfl | rfl <;>
    first | exact hab rfl | exact hac rfl | exact hbc rfl

/-! ### Steps 6-7: the facets through a vertex of degree four -/

/-- **Steps 6-7**, one facet through a vertex of degree four (general part of the sparse polar
structure lemma (a)(v)): let `σ` label the vertices of a polytope `X` of dimension `4`, let the
neighbours of `σ i` be `σ n` with `n` of size four, and let `t ⊆ n` have three elements. Suppose
every facet is a tetrahedron or has vertex set `σ s` for some `s ∈ F`, and no `s ∈ F` contains `i`
and meets `n` in exactly `t`. Then `σ (insert i t)` is the vertex set of a facet: the facet `G ∋
σ i`
with `N(σ i) ∩ V(G) = σ t` (`existsUnique_facet_inter_neighbours_eq`) is not of the form `σ s` with
`s ∈ F`, so it is a tetrahedron containing the four vertices `σ (insert i t)`. -/
private theorem exists_facet_extremePoints_eq_image (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) {σ : Fin 7 → E} (hinj : Function.Injective σ)
    (hrange : range σ = extremePoints ℝ X) {F : Finset (Finset (Fin 7))}
    (hF : ∀ G : Face X, G.rank = 4 → (extremePoints ℝ (G : Set E)).ncard = 4 ∨
      ∃ s ∈ F, extremePoints ℝ (G : Set E) = σ '' ↑s)
    {i : Fin 7} {n : Finset (Fin 7)} (hN : {v | IsEdge X (σ i) v} = σ '' ↑n)
    {t u : Finset (Fin 7)} (hn : n.card = 4) (ht : t ⊆ n) (ht3 : t.card = 3)
    (hFt : ∀ s ∈ F, ¬ (i ∈ s ∧ n ∩ s = t)) (hu : insert i t = u) :
    ∃ G : Face X, G.rank = 4 ∧ extremePoints ℝ (G : Set E) = σ '' ↑u := by
  classical
  subst hu
  have hiX : σ i ∈ extremePoints ℝ X := hrange ▸ mem_range_self i
  have hcard : ∀ s : Finset (Fin 7), (σ '' ↑s).ncard = s.card := fun s ↦ by
    rw [ncard_image_of_injective _ hinj, ncard_coe_finset]
  have hdeg : Nat.card {K : Face X // K.rank = 2 ∧ σ i ∈ (K : Set E)} = 4 := by
    rw [hX.natCard_edges_mem_eq_ncard_isEdge hiX, hN, hcard, hn]
  have hT : σ '' ↑t ⊆ {v | IsEdge X (σ i) v} := hN ▸ image_mono (Finset.coe_subset.2 ht)
  obtain ⟨G, ⟨hG, hiG, hGt⟩, -⟩ :=
    existsUnique_facet_inter_neighbours_eq hX h4 hiX hdeg hT (by rw [hcard, ht3])
  have hiG' : σ i ∈ extremePoints ℝ (G : Set E) := mem_extremePoints_face.2 ⟨hiG, hiX⟩
  refine ⟨G, hG, ?_⟩
  rcases hF G hG with hG4 | ⟨s, hs, hGs⟩
  · have hit : i ∉ t := fun h ↦ (isEdge_iff_isFaceOf_segment.1
      (hT (mem_image_of_mem σ (Finset.mem_coe.2 h)))).1 rfl
    have hGfin : (extremePoints ℝ (G : Set E)).Finite :=
      (G.isFaceOf.polytopeSet hX).extremePoints_finite
    refine (eq_of_subset_of_ncard_le ?_ ?_ hGfin).symm
    · rw [Finset.coe_insert, image_insert_eq]
      exact insert_subset hiG' (hGt ▸ inter_subset_right)
    · rw [hG4, hcard, Finset.card_insert_of_notMem hit, ht3]
  · refine absurd ⟨?_, ?_⟩ (hFt s hs)
    · rw [hGs] at hiG'
      exact Finset.mem_coe.1 (hinj.mem_set_image.1 hiG')
    · rw [hGs, hN, ← image_inter hinj, ← Finset.coe_inter] at hGt
      exact Finset.coe_injective (hinj.image_injective hGt)

/-! ### The facet table -/

/-- **Part (b), Steps 6-8**: let `X` be a polytope of dimension `4`
with seven vertices and seventeen edges, `Q₁ ≠ Q₂` facets with five vertices and five facets each,
`C` a square (rank `3`, four vertices) with `C ≤ Q₁`, `C ≤ Q₂`, and let `X` have two facets of kind
S (five vertices, eight edges), one of kind Z (five vertices, nine edges) and five tetrahedra. Then
there is a bijection `σ` from `Fin 7` onto the vertices of `X` such that the vertex sets of the
facets of `X` are exactly the images under `σ` of the eight members of `pairedSquareFacets`. -/
theorem exists_pairedSquareFacets_labelling (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (h7 : (extremePoints ℝ X).ncard = 7)
    (h17 : Nat.card {K : Face X // K.rank = 2} = 17)
    {Q₁ Q₂ C : Face X} (hQ₁ : Q₁.rank = 4) (hQ₂ : Q₂.rank = 4) (hne : Q₁ ≠ Q₂)
    (hS₁ : (extremePoints ℝ (Q₁ : Set E)).ncard = 5 ∧
      Nat.card {K : Face (Q₁ : Set E) // K.rank = 3} = 5)
    (hS₂ : (extremePoints ℝ (Q₂ : Set E)).ncard = 5 ∧
      Nat.card {K : Face (Q₂ : Set E) // K.rank = 3} = 5)
    (hC : C.rank = 3) (hC4 : (extremePoints ℝ (C : Set E)).ncard = 4) (hC₁ : C ≤ Q₁)
    (hC₂ : C ≤ Q₂)
    (hS : Nat.card {G : Face X // G.rank = 4 ∧ (extremePoints ℝ (G : Set E)).ncard = 5 ∧
      Nat.card {K : Face (G : Set E) // K.rank = 2} = 8} = 2)
    (hZ : Nat.card {G : Face X // G.rank = 4 ∧ (extremePoints ℝ (G : Set E)).ncard = 5 ∧
      Nat.card {K : Face (G : Set E) // K.rank = 2} = 9} = 1)
    (hT : Nat.card {G : Face X // G.rank = 4 ∧ (extremePoints ℝ (G : Set E)).ncard = 4} = 5) :
    ∃ σ : Fin 7 → E, Function.Injective σ ∧ Set.range σ = extremePoints ℝ X ∧
      ∀ S : Set E, (∃ G : Face X, G.rank = 4 ∧ extremePoints ℝ (G : Set E) = S) ↔
        ∃ s ∈ pairedSquareFacets, S = σ '' ↑s := by
  classical
  obtain ⟨σ, hinj, hrange, hQ₁σ, hQ₂σ, hnon, Z₀, hZ₀, hZσ⟩ :=
    exists_pairedSquare_labelling_of_seventeen hX h4 h7 h17 hQ₁ hQ₂ hne hS₁ hS₂ hC hC4 hC₁ hC₂ hS
      hZ hT
  have hlab : ∀ s s' : Finset (Fin 7), σ '' ↑s = σ '' ↑s' → s = s' := fun s s' h ↦
    Finset.coe_injective (hinj.image_injective h)
  have hcard : ∀ s : Finset (Fin 7), (σ '' ↑s).ncard = s.card := fun s ↦ by
    rw [ncard_image_of_injective _ hinj, ncard_coe_finset]
  -- Step 8, first part: a facet other than `Q₁`, `Q₂`, `Z₀` is a tetrahedron
  have hcap := ncard_extremePoints_facet_le_five_of_shared_base hX h4 (by omega) hQ₁ hQ₂ hne hS₁
    hS₂ hC hC4 hC₁ hC₂ (by omega)
  have hS8 : ∀ Q : Face X, Q.rank = 4 → (extremePoints ℝ (Q : Set E)).ncard = 5 →
      Nat.card {K : Face (Q : Set E) // K.rank = 3} = 5 →
      Nat.card {K : Face (Q : Set E) // K.rank = 2} = 8 := fun Q hQ h5 hf ↦ by
    have hQp : PolytopeSet (Q : Set E) := Q.isFaceOf.polytopeSet hX
    rcases (five_vertex_counts hQp (Face.finrank_vectorSpan_of_rank_eq_add_one Q (k := 3) hQ)
      h5).1 with ⟨h8, -⟩ | ⟨-, h6⟩
    · exact h8
    · omega
  have hZk : ∀ G : Face X, G.rank = 4 → (extremePoints ℝ (G : Set E)).ncard = 5 → G ≠ Q₁ →
      G ≠ Q₂ → Nat.card {K : Face (G : Set E) // K.rank = 2} = 9 := by
    intro G hG h5 h1 h2
    have hGp : PolytopeSet (G : Set E) := G.isFaceOf.polytopeSet hX
    rcases (five_vertex_counts hGp (Face.finrank_vectorSpan_of_rank_eq_add_one G (k := 3) hG)
      h5).1 with ⟨h8, -⟩ | ⟨h9, -⟩
    · exact (false_of_natCard_eq_two hS (a := ⟨Q₁, hQ₁, hS₁.1, hS8 Q₁ hQ₁ hS₁.1 hS₁.2⟩)
        (b := ⟨Q₂, hQ₂, hS₂.1, hS8 Q₂ hQ₂ hS₂.1 hS₂.2⟩) (c := ⟨G, hG, h5, h8⟩)
        (fun h ↦ hne (congrArg Subtype.val h)) (fun h ↦ h1 (congrArg Subtype.val h).symm)
        (fun h ↦ h2 (congrArg Subtype.val h).symm)).elim
    · exact h9
  have hZ5 : (extremePoints ℝ (Z₀ : Set E)).ncard = 5 := by rw [hZσ, hcard]; rfl
  have hZ₁ : Z₀ ≠ Q₁ := by
    rintro rfl
    exact absurd (hlab _ _ (hZσ.symm.trans hQ₁σ)) (by decide)
  have hZ₂ : Z₀ ≠ Q₂ := by
    rintro rfl
    exact absurd (hlab _ _ (hZσ.symm.trans hQ₂σ)) (by decide)
  have hF : ∀ G : Face X, G.rank = 4 → (extremePoints ℝ (G : Set E)).ncard = 4 ∨
      ∃ s ∈ ({{0, 1, 2, 3, 4}, {0, 1, 2, 3, 5}, {0, 3, 4, 5, 6}} : Finset (Finset (Fin 7))),
        extremePoints ℝ (G : Set E) = σ '' ↑s := by
    intro G hG
    by_cases h1 : G = Q₁
    · exact Or.inr ⟨{0, 1, 2, 3, 4}, by decide, by rw [h1, hQ₁σ]⟩
    by_cases h2 : G = Q₂
    · exact Or.inr ⟨{0, 1, 2, 3, 5}, by decide, by rw [h2, hQ₂σ]⟩
    by_cases h3 : G = Z₀
    · exact Or.inr ⟨{0, 3, 4, 5, 6}, by decide, by rw [h3, hZσ]⟩
    left
    have hGp : PolytopeSet (G : Set E) := G.isFaceOf.polytopeSet hX
    have hle := hGp.finrank_vectorSpan_add_one_le_ncard
      (Face.nonempty_of_rank_eq_add_one G (k := 3) hG)
    rw [Face.finrank_vectorSpan_of_rank_eq_add_one G (k := 3) hG] at hle
    by_contra h4'
    have h5 : (extremePoints ℝ (G : Set E)).ncard = 5 := by have := hcap G hG; omega
    exact h3 (congrArg Subtype.val ((Nat.card_eq_one_iff_unique.1 hZ).1.elim
      ⟨G, hG, h5, hZk G hG h5 h1 h2⟩ ⟨Z₀, hZ₀, hZ5, hZk Z₀ hZ₀ hZ5 hZ₁ hZ₂⟩))
  -- the neighbours of `σ i`, read off the nonedges `{0, 2}`, `{1, 3}`, `{0, 6}`, `{1, 6}`
  have hN : ∀ i, {v | IsEdge X (σ i) v} = σ '' ↑(Finset.univ.filter fun j ↦ j ≠ i ∧
      ({i, j} : Finset (Fin 7)) ∉ ({{0, 2}, {1, 3}, {0, 6}, {1, 6}} : Finset (Finset (Fin 7))))
        := by
    intro i
    ext v
    simp only [mem_ofPred_eq, Finset.coe_filter, Finset.mem_univ, true_and, mem_image]
    refine ⟨fun h ↦ ?_, ?_⟩
    · obtain ⟨j, rfl⟩ : v ∈ range σ := hrange ▸ h.mem_extremePoints_right
      have hij : i ≠ j := fun e ↦ (isEdge_iff_isFaceOf_segment.1 h).1 (congrArg σ e)
      exact ⟨j, ⟨Ne.symm hij, fun hL ↦ (hnon i j hij).2 hL h⟩, rfl⟩
    · rintro ⟨j, ⟨hji, hL⟩, rfl⟩
      by_contra h
      exact hL ((hnon i j (Ne.symm hji)).1 h)
  -- Steps 6-7: the five tetrahedra, at `w = σ 6`, `σ 0` and `σ 1`
  have hex : ∀ s ∈ pairedSquareFacets,
      ∃ G : Face X, G.rank = 4 ∧ extremePoints ℝ (G : Set E) = σ '' ↑s := by
    simp only [pairedSquareFacets, Finset.mem_insert, Finset.mem_singleton]
    rintro s (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨Q₁, hQ₁, hQ₁σ⟩
    · exact ⟨Q₂, hQ₂, hQ₂σ⟩
    · exact ⟨Z₀, hZ₀, hZσ⟩
    · exact exists_facet_extremePoints_eq_image hX h4 hinj hrange hF (hN 6) (t := {2, 3, 4})
        (u := {2, 3, 4, 6}) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    · exact exists_facet_extremePoints_eq_image hX h4 hinj hrange hF (hN 6) (t := {2, 3, 5})
        (u := {2, 3, 5, 6}) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    · exact exists_facet_extremePoints_eq_image hX h4 hinj hrange hF (hN 6) (t := {2, 4, 5})
        (u := {2, 4, 5, 6}) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    · exact exists_facet_extremePoints_eq_image hX h4 hinj hrange hF (hN 0) (t := {1, 4, 5})
        (u := {0, 1, 4, 5}) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    · exact exists_facet_extremePoints_eq_image hX h4 hinj hrange hF (hN 1) (t := {2, 4, 5})
        (u := {1, 2, 4, 5}) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
  refine ⟨σ, hinj, hrange, fun S ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨G, hG, rfl⟩
    rcases hF G hG with hG4 | ⟨s, hs, hGs⟩
    · -- Step 8, second part: the five tetrahedra found are all the facets with four vertices
      choose M hM hMV using fun s : {s // s ∈ pairedSquareFacets.filter (·.card = 4)} ↦
        hex s (Finset.mem_filter.1 s.property).1
      have := hX.finite_face
      let φ : {s // s ∈ pairedSquareFacets.filter (·.card = 4)} →
          {G : Face X // G.rank = 4 ∧ (extremePoints ℝ (G : Set E)).ncard = 4} :=
        fun s ↦ ⟨M s, hM s, by rw [hMV, hcard]; exact (Finset.mem_filter.1 s.property).2⟩
      have hφ : Function.Injective φ := fun s s' h ↦ Subtype.ext (hlab _ _ ((hMV s).symm.trans
        ((congrArg (fun G ↦ extremePoints ℝ ((G.val : Face X) : Set E)) h).trans (hMV s'))))
      obtain ⟨s, hs⟩ := (hφ.bijective_of_nat_card_le (by
        rw [hT, Nat.card_eq_fintype_card, Fintype.card_coe]; decide)).2 ⟨G, hG, hG4⟩
      refine ⟨s, (Finset.mem_filter.1 s.property).1, ?_⟩
      rw [← hMV s]
      exact congrArg (fun G ↦ extremePoints ℝ ((G.val : Face X) : Set E)) hs.symm
    · exact ⟨s, (by decide : ({{0, 1, 2, 3, 4}, {0, 1, 2, 3, 5}, {0, 3, 4, 5, 6}} :
        Finset (Finset (Fin 7))) ⊆ pairedSquareFacets) hs, hGs⟩
  · rintro ⟨s, hs, rfl⟩
    exact hex s hs

end PolytopeSet

end KalaiD5
