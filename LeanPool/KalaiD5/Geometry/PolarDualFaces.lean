/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.PolarFaceEquiv
public import LeanPool.KalaiD5.Geometry.PolarPolytope
public import LeanPool.KalaiD5.Counting.LowDimEuler

/-!
# Dual faces in the polar: vertex and facet counts, dual polygons

For a polytope `X` with core point `0`, the face anti-isomorphism `G ↦ G^◇` (`polarFaceEquiv`)
satisfies `rk G + rk G^◇ = d + 1`. Transporting the counts of faces of rank `1` (vertices,
`PolytopeSet.natCard_rank_eq_one`) and of a polygon's edges (`PolytopeSet.natCard_polygon_edges`)
along it gives:

* (a) `dim G^◇ + dim G + 1 = d` for a nonempty proper face `G`;
* (b) the vertices of `G^◇` are the facets containing `G`;
* (c) the facets of `X°` containing `G^◇` are the vertices of `G`;
* (d), (e) for `d = 5` and a `2`-face `T`, the polygon `T^◇` has as many edges as vertices;
* (f) for `d = 5` and a vertex `v`, the edges (rank-`2` faces) of `X°` inside the facet `v^◇`
  correspond to the `3`-faces (rank-`4` faces) of `X` through `v`.

The statements are general in the face-lattice API and use no topology.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

private theorem ncard_extremePoints_congr {A B : Set E} (h : A = B) :
    (Set.extremePoints ℝ A).ncard = (Set.extremePoints ℝ B).ncard := by
  rw [h]

/-- The vertices of a face `G` of a polytope `X` are the faces of `X` of rank `1` inside `G`. -/
private theorem ncard_extremePoints_face (hX : PolytopeSet X) (G : Face X) :
    (Set.extremePoints ℝ (G : Set E)).ncard =
      Nat.card {K : Face X // K ≤ G ∧ K.rank = 1} := by
  have h1 : Nat.card {K : Face (G : Set E) // K.rank = 1} =
      (Set.extremePoints ℝ (G : Set E)).ncard :=
    (G.isFaceOf.polytopeSet hX).natCard_rank_eq_one
  rw [← h1, Face.natCard_rank_eq G 1]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun K ↦ Iff.rfl)

variable [FiniteDimensional ℝ E]

/-- For a nonempty proper face `G` of a polytope `X` with
core point `0`, `dim G^◇ + dim G + 1 = d`. -/
theorem finrank_vectorSpan_polarFace_add (hX : PolytopeSet X)
    (h0 : ∀ x : E, ∃ t : ℝ, 0 < t ∧ t • x ∈ X) {G : Set E} (hG : IsFaceOf G X) (hne : G.Nonempty)
    (hGX : G ≠ X) :
    Module.finrank ℝ (vectorSpan ℝ (polarFace X G)) + Module.finrank ℝ (vectorSpan ℝ G) + 1 =
      Module.finrank ℝ E := by
  obtain ⟨ℓ, hℓ, -⟩ := exists_polarFace_eq hX h0 hG hne hGX
  let F : Face X := ⟨G, hG⟩
  set Fd : Face (polar X) := OrderDual.ofDual (polarFaceEquiv hX h0 F)
  have h : F.rank + Fd.rank = Module.finrank ℝ E + 1 := rank_add_rank_polarFaceEquiv hX h0 F
  have e : (Fd : Set (Module.Dual ℝ E)) = polarFace X G := coe_polarFaceEquiv hX h0 F
  have h1 : F.rank = Module.finrank ℝ (vectorSpan ℝ G) + 1 :=
    Face.rank_eq_finrank_vectorSpan_add_one F hne
  have h2 : Fd.rank = Module.finrank ℝ (vectorSpan ℝ (polarFace X G)) + 1 := by
    have := Face.rank_eq_finrank_vectorSpan_add_one Fd (e ▸ ⟨ℓ, hℓ⟩)
    rwa [e] at this
  omega

/-- The vertices of `G^◇` correspond to the facets
of `X` containing `G`. -/
theorem ncard_extremePoints_polarFace (hX : PolytopeSet X)
    (h0 : ∀ x : E, ∃ t : ℝ, 0 < t ∧ t • x ∈ X) (G : Face X) :
    (Set.extremePoints ℝ (polarFace X (G : Set E))).ncard =
      Nat.card {K : Face X // G ≤ K ∧ K.rank = Module.finrank ℝ E} := by
  have hQ := hX.polytopeSet_polar h0
  set Gd : Face (polar X) := OrderDual.ofDual (polarFaceEquiv hX h0 G)
  have e : (Gd : Set (Module.Dual ℝ E)) = polarFace X G := coe_polarFaceEquiv hX h0 G
  exact (ncard_extremePoints_congr e).symm.trans ((ncard_extremePoints_face hQ Gd).trans
    (natCard_le_polarFaceEquiv hX h0 G (j := Module.finrank ℝ E) (k := 1) (by omega)))

/-- The facets of `X°` containing `G^◇` correspond
to the vertices of `G`. -/
theorem natCard_facets_supset_polarFace (hX : PolytopeSet X)
    (h0 : ∀ x : E, ∃ t : ℝ, 0 < t ∧ t • x ∈ X) (G : Face X) :
    Nat.card {H : Face (polar X) //
        polarFace X (G : Set E) ⊆ (H : Set (Module.Dual ℝ E)) ∧ H.rank = Module.finrank ℝ E} =
      (Set.extremePoints ℝ (G : Set E)).ncard := by
  rw [ncard_extremePoints_face hX G,
    ← natCard_polarFaceEquiv_le hX h0 G (j := 1) (k := Module.finrank ℝ E) (by omega)]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun H ↦ ?_)
  rw [← coe_polarFaceEquiv hX h0 G]
  exact Iff.rfl

/-- For `d = 5` and a `2`-face `T` of `X`, the polygon `T^◇` has as many
edges as vertices, i.e. as many faces of rank `4` as of rank `5` of `X` contain `T`. -/
theorem natCard_rank_four_ge_eq_natCard_rank_five_ge (hX : PolytopeSet X)
    (h0 : ∀ x : E, ∃ t : ℝ, 0 < t ∧ t • x ∈ X) (h5 : Module.finrank ℝ E = 5) (T : Face X)
    (hT : T.rank = 3) :
    Nat.card {K : Face X // T ≤ K ∧ K.rank = 4} = Nat.card {K : Face X // T ≤ K ∧ K.rank = 5} := by
  have hQ := hX.polytopeSet_polar h0
  set Td : Face (polar X) := OrderDual.ofDual (polarFaceEquiv hX h0 T)
  have hrank : T.rank + Td.rank = Module.finrank ℝ E + 1 := rank_add_rank_polarFaceEquiv hX h0 T
  have hTd : Td.rank = 3 := by omega
  have h2 := Td.finrank_vectorSpan_of_rank_eq_add_one (k := 2) hTd
  have hpoly : Nat.card {G : Face (Td : Set (Module.Dual ℝ E)) // G.rank = 2} =
      (Set.extremePoints ℝ (Td : Set (Module.Dual ℝ E))).ncard :=
    (Td.isFaceOf.polytopeSet hQ).natCard_polygon_edges h2
  exact (natCard_le_polarFaceEquiv hX h0 T (j := 4) (k := 2) (by omega)).symm.trans
    ((Face.natCard_rank_eq Td 2).symm.trans (hpoly.trans ((ncard_extremePoints_face hQ Td).trans
      (natCard_le_polarFaceEquiv hX h0 T (j := 5) (k := 1) (by omega)))))

/-- For `d = 5` and a `2`-face `T` of `X`, the faces of `X°` of rank `4`
containing the polygon `T^◇` are as many as the vertices of `T`. -/
theorem natCard_rank_four_supset_polarFace (hX : PolytopeSet X)
    (h0 : ∀ x : E, ∃ t : ℝ, 0 < t ∧ t • x ∈ X) (h5 : Module.finrank ℝ E = 5) (T : Face X)
    (hT : T.rank = 3) :
    Nat.card {H : Face (polar X) //
        polarFace X (T : Set E) ⊆ (H : Set (Module.Dual ℝ E)) ∧ H.rank = 4} =
      (Set.extremePoints ℝ (T : Set E)).ncard := by
  have h2 := T.finrank_vectorSpan_of_rank_eq_add_one (k := 2) hT
  have hpoly : Nat.card {G : Face (T : Set E) // G.rank = 2} =
      (Set.extremePoints ℝ (T : Set E)).ncard :=
    (T.isFaceOf.polytopeSet hX).natCard_polygon_edges h2
  refine Eq.trans (Nat.card_congr (Equiv.subtypeEquivRight fun H ↦ ?_))
    ((natCard_polarFaceEquiv_le hX h0 T (j := 2) (k := 4) (by omega)).trans
      ((Face.natCard_rank_eq T 2).symm.trans hpoly))
  rw [← coe_polarFaceEquiv hX h0 T]
  exact Iff.rfl

/-- For `d = 5` and a vertex `v` of `X`, the edges (rank-`2` faces) of `X°`
inside the facet `v^◇` correspond to the `3`-faces (rank-`4` faces) of `X` through `v`. -/
theorem natCard_rank_two_subset_polarFace_singleton (hX : PolytopeSet X)
    (h0 : ∀ x : E, ∃ t : ℝ, 0 < t ∧ t • x ∈ X) (h5 : Module.finrank ℝ E = 5) {v : E}
    (hv : v ∈ Set.extremePoints ℝ X) :
    Nat.card {H : Face (polar X) // (H : Set (Module.Dual ℝ E)) ⊆ polarFace X {v} ∧
        H.rank = 2} = Nat.card {K : Face X // v ∈ (K : Set E) ∧ K.rank = 4} := by
  let G : Face X := ⟨{v}, convex_singleton _, isExtreme_singleton.2 hv⟩
  have e : ((OrderDual.ofDual (polarFaceEquiv hX h0 G) : Face (polar X)) :
      Set (Module.Dual ℝ E)) = polarFace X {v} := coe_polarFaceEquiv hX h0 G
  have h := natCard_le_polarFaceEquiv hX h0 G (j := 4) (k := 2) (by omega)
  refine Eq.trans (Nat.card_congr (Equiv.subtypeEquivRight fun H ↦ ?_)) (h.trans
    (Nat.card_congr (Equiv.subtypeEquivRight fun K ↦ ?_)))
  · rw [← e]
    exact Iff.rfl
  · change (({v} : Set E) ⊆ K) ∧ _ ↔ _
    rw [singleton_subset_iff]

end KalaiD5
