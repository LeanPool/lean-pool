/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.PairedSquareSeventeenFacets

/-!
# The paired-square labels as indexed equivalences

* `pairedSquareFacet`: the table `pairedSquareFacets` of the paired square structure lemma (b),
  indexed
  by `Fin 8` in the order `Q₁, Q₂, Z₀, M_X, M_Y, M, B, D`; `image_pairedSquareFacet` says that its
  members are those of `pairedSquareFacets`.
* `PolytopeSet.exists_pairedSquare_labels`: for a polytope with the data (PQ), the seven vertices
  are labelled by `Fin 7` and the facets by `Fin 8` (both as equivalences) so that the incidences
  are those of `pairedSquareFacet`. It is `PolytopeSet.exists_pairedSquareFacets_labelling`,
  with the labelling `σ` made into an equivalence onto the vertices, and the facets, which are
  determined by their vertices (`PolytopeSet.eq_of_extremePoints_eq`), into an equivalence with the
  table, in the style of `IsStacking.exists_stackedPrism_labels`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

/-- The facets of the table `pairedSquareFacets` of the paired square structure lemma (b), indexed
in
the order `Q₁, Q₂, Z₀, M_X, M_Y, M, B, D`, with the labels `0, 1, 2, 3, X, Y, w` written
`0, …, 6`. -/
def pairedSquareFacet : Fin 8 → Finset (Fin 7) :=
  ![{0, 1, 2, 3, 4}, {0, 1, 2, 3, 5}, {0, 3, 4, 5, 6}, {2, 3, 4, 6}, {2, 3, 5, 6}, {2, 4, 5, 6},
    {0, 1, 4, 5}, {1, 2, 4, 5}]

/-- The indexed table lists exactly the members of `pairedSquareFacets`. -/
theorem image_pairedSquareFacet : Finset.univ.image pairedSquareFacet = pairedSquareFacets := by
  decide

/-- The members of the indexed table are pairwise distinct. -/
theorem pairedSquareFacet_injective : Function.Injective pairedSquareFacet := by
  decide

/-- Each member of the indexed table is a member of `pairedSquareFacets`. -/
theorem pairedSquareFacet_mem : ∀ k, pairedSquareFacet k ∈ pairedSquareFacets := fun k ↦ by
  rw [← image_pairedSquareFacet]; exact Finset.mem_image_of_mem _ (Finset.mem_univ k)

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

/-- **The paired square primal lemma, labels.** Let `X` be a polytope of dimension `4` with seven
vertices, seventeen `2`-faces and the face data (PQ) of the paired square structure lemma: facets
`Q₁ ≠
Q₂` with five vertices and five facets each, sharing a square `C`; two facets of kind S, one of kind
Z and five tetrahedra. Then the vertices of `X` are labelled by `Fin 7` and the facets (faces of
rank `4`) by `Fin 8`, both bijectively, so that vertex `u` lies in facet `k` iff
`u ∈ pairedSquareFacet k`. -/
theorem PolytopeSet.exists_pairedSquare_labels (hX : PolytopeSet X)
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
    ∃ (ev : Fin 7 ≃ extremePoints ℝ X) (e : Fin 8 ≃ {G : Face X // G.rank = 4}),
      ∀ u k, (ev u : E) ∈ ((e k : Face X) : Set E) ↔ u ∈ pairedSquareFacet k := by
  classical
  obtain ⟨σ, hσ, hr, hL⟩ := hX.exists_pairedSquareFacets_labelling h4 h7 h17 hQ₁ hQ₂ hne hS₁ hS₂
    hC hC4 hC₁ hC₂ hS hZ hT
  have hσX : ∀ u, σ u ∈ extremePoints ℝ X := fun u ↦ by rw [← hr]; exact mem_range_self u
  -- the vertices
  have hev : Function.Bijective fun u : Fin 7 ↦ (⟨σ u, hσX u⟩ : extremePoints ℝ X) :=
    ⟨fun u u' h ↦ hσ (congrArg Subtype.val h), fun v ↦ by
      obtain ⟨u, hu⟩ : (v : E) ∈ range σ := by rw [hr]; exact v.property
      exact ⟨u, Subtype.ext hu⟩⟩
  -- the facets, labelled by their vertex sets
  have hfac : ∀ k, ∃ G : Face X, G.rank = 4 ∧
      extremePoints ℝ (G : Set E) = σ '' ↑(pairedSquareFacet k) := fun k ↦
    (hL _).2 ⟨_, pairedSquareFacet_mem k, rfl⟩
  choose f hfr hfV using hfac
  have hlab : ∀ s s' : Finset (Fin 7), σ '' ↑s = σ '' ↑s' → s = s' := fun s s' h ↦
    Finset.coe_injective (hσ.image_injective h)
  have hfinj : Function.Injective fun k ↦ (⟨f k, hfr k⟩ : {G : Face X // G.rank = 4}) := by
    intro k k' h
    have h' : f k = f k' := congrArg Subtype.val h
    exact pairedSquareFacet_injective (hlab _ _ ((hfV k).symm.trans ((congrArg (fun G : Face X ↦
      extremePoints ℝ (G : Set E)) h').trans (hfV k'))))
  have hfsurj : Function.Surjective fun k ↦ (⟨f k, hfr k⟩ : {G : Face X // G.rank = 4}) := by
    rintro ⟨G, hG⟩
    obtain ⟨s, hs, hGs⟩ := (hL _).1 ⟨G, hG, rfl⟩
    obtain ⟨k, rfl⟩ : ∃ k, pairedSquareFacet k = s := by
      rw [← image_pairedSquareFacet] at hs
      simpa using hs
    refine ⟨k, Subtype.ext (SetLike.coe_injective ?_)⟩
    exact (G.isFaceOf.polytopeSet hX).eq_of_extremePoints_eq ((f k).isFaceOf.polytopeSet hX)
      (hGs.trans (hfV k).symm) |>.symm
  refine ⟨Equiv.ofBijective _ hev, Equiv.ofBijective _ ⟨hfinj, hfsurj⟩, fun u k ↦ ?_⟩
  have hV : extremePoints ℝ ((f k : Face X) : Set E) =
      ((f k : Face X) : Set E) ∩ extremePoints ℝ X := (f k).isFaceOf.isExtreme.extremePoints_eq
  have hmem : σ u ∈ ((f k : Face X) : Set E) ↔ σ u ∈ extremePoints ℝ ((f k : Face X) : Set E) := by
    rw [hV]
    exact ⟨fun h ↦ ⟨h, hσX u⟩, fun h ↦ h.1⟩
  change σ u ∈ ((f k : Face X) : Set E) ↔ _
  rw [hmem, hfV k, hσ.mem_set_image, Finset.mem_coe]

end KalaiD5
