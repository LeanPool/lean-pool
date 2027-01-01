/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.Stacking.Counts
public import LeanPool.KalaiD5.Geometry.Stacking.UnstackFacets
public import LeanPool.KalaiD5.Geometry.VertexStar
public import LeanPool.KalaiD5.LocalGeometry.ForbiddenNineVertex
public import LeanPool.KalaiD5.LocalGeometry.SmallSignatures

/-!
# The forbidden face vector `(9, 21, 21, 9)`: Steps 8 (d), (e) and the theorem

Let `X` be a polytope of dimension `4` with `f₀ = 9`, `f₁ = 21` and `f₃ = 9`. Take the simple vertex
`w` of `PolytopeSet.exists_simple_vertex_of_nine`.
* (8d) A facet `R ∋ w` is a tetrahedron. Otherwise `n = f₀(R) ≥ 5`, and `w` lies in exactly `3`
  edges of `R` (`natCard_edges_facet_le`: all four neighbours in `R` would span `aff X`). Every
  `2`-face of `R` through `w` is a triangle, hence a simplex, so `R` is a stacking of
  `Y_R = conv (V(R) \ {w})` (`isStacking_of_simple_vertex`), with `f₀(Y_R) = n - 1` and
  `f₁(Y_R) = f₁(R) - 3 = 2 n - 5` (Euler's relation in `R`). Then `3 (n - 1) ≤ 2 (2 n - 5)` in the
  `3`-polytope `Y_R` gives `n ≥ 7`: `ncard_extremePoints_facet_eq_four`.
* (8e) `X` is a stacking of `Y = conv (V(X) \ {w})`, a `4`-polytope with `8` vertices and `17`
  edges, so `κ(Y) = 1` and `vertexSurplus Y = 3`, against `signature_of_charge_eq_one`.

The main results are `PolytopeSet.not_fvector_nine` and
`PolytopeSet.not_signature_four_three_four`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

namespace PolytopeSet

/-- A facet `G ∋ w` of a polytope `X` of dimension `4` has dimension `3`. -/
private theorem finrank_vectorSpan_facet_eq_three {G : Face X} (hG : G.rank = 4) {w : E} (hwG :
    w ∈ (G : Set E)) :
    finrank ℝ (vectorSpan ℝ (G : Set E)) = 3 := by
  have := G.rank_eq_finrank_vectorSpan_add_one ⟨w, hwG⟩
  omega

/-- **Step (8d), the degree in a facet**: if a vertex `w` of a polytope `X` of dimension `4` lies
in exactly `4` edges of `X`, it lies in at most `3` edges of a facet `G ∋ w`. If all four
neighbours of `w` lay in `G`, then `{w} ∪ N(w) ⊆ G` would affinely span `aff X`
(`affineSpan_insert_setOf_isEdge`), against `dim G = 3`. -/
private theorem natCard_edges_facet_le (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    {w : E} (hw : w ∈ extremePoints ℝ X)
    (hdeg : Nat.card {K : Face X // K.rank = 2 ∧ w ∈ (K : Set E)} = 4) {G : Face X}
    (hG : G.rank = 4) (hwG : w ∈ (G : Set E)) :
    Nat.card {K : Face (G : Set E) // K.rank = 2 ∧ w ∈ (K : Set E)} ≤ 3 := by
  have hGp : PolytopeSet (G : Set E) := G.isFaceOf.polytopeSet hX
  have hwG' : w ∈ extremePoints ℝ (G : Set E) := G.isFaceOf.extremePoints_eq ▸ ⟨hwG, hw⟩
  rw [hGp.natCard_edges_mem_eq_ncard_isEdge hwG']
  have hN : {u | IsEdge X w u ∧ u ∈ (G : Set E)} = {u | IsEdge (G : Set E) w u} := by
    ext u
    refine ⟨fun ⟨h, hu⟩ ↦ ?_, fun h ↦ ?_⟩
    · exact (isEdge_face_iff G hwG hu).2 h
    · exact ⟨(isEdge_face_iff G hwG h.mem_and_mem.2).1 h, h.mem_and_mem.2⟩
  rw [← hN]
  by_contra hlt
  have hN4 : {u | IsEdge X w u}.ncard = 4 := by
    rw [← hX.natCard_edges_mem_eq_ncard_isEdge hw, hdeg]
  have hfin : {u | IsEdge X w u}.Finite :=
    hX.extremePoints_finite.subset fun u hu ↦ hu.mem_extremePoints_right
  have hsub : {u | IsEdge X w u ∧ u ∈ (G : Set E)} ⊆ {u | IsEdge X w u} := fun u hu ↦ hu.1
  have heq := Set.eq_of_subset_of_ncard_le hsub (by omega) hfin
  have h1 : affineSpan ℝ (insert w {u | IsEdge X w u ∧ u ∈ (G : Set E)}) =
      affineSpan ℝ (G : Set E) := G.isFaceOf.affineSpan_insert_setOf_isEdge hX hw hwG
  rw [heq, hX.affineSpan_insert_setOf_isEdge hw] at h1
  have h2 := finrank_vectorSpan_facet_eq_three hG hwG
  rw [← direction_affineSpan, h1, direction_affineSpan, h2] at h4
  omega

/-- **Step (8d)**: a facet `G ∋ w` of a polytope `X` of dimension `4` at the simple vertex `w`
(`w` in exactly `4` edges, every `2`-face through `w` a triangle, `f₀(G) ≤ 6` and
`f₂(G) = f₀(G)`) is a tetrahedron. -/
theorem ncard_extremePoints_facet_eq_four (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) {w : E} (hw : w ∈ extremePoints ℝ X)
    (hdeg : Nat.card {K : Face X // K.rank = 2 ∧ w ∈ (K : Set E)} = 4)
    (htri : ∀ C : Face X, C.rank = 3 → w ∈ (C : Set E) →
      (extremePoints ℝ (C : Set E)).ncard = 3)
    {G : Face X} (hG : G.rank = 4) (hwG : w ∈ (G : Set E))
    (h6 : (extremePoints ℝ (G : Set E)).ncard ≤ 6)
    (hθ : Nat.card {K : Face (G : Set E) // K.rank = 3} = (extremePoints ℝ (G : Set E)).ncard) :
    (extremePoints ℝ (G : Set E)).ncard = 4 := by
  have hR : PolytopeSet (G : Set E) := G.isFaceOf.polytopeSet hX
  have hwR : w ∈ extremePoints ℝ (G : Set E) := G.isFaceOf.extremePoints_eq ▸ ⟨hwG, hw⟩
  have h3 := finrank_vectorSpan_facet_eq_three hG hwG
  have hge := hR.finrank_vectorSpan_add_one_le_ncard ⟨w, hwG⟩
  by_contra hn4
  rw [h3] at hge
  -- the stacking of `w` on `conv N_R(w)`
  have hsimple : Nat.card {K : Face (G : Set E) // K.rank = 2 ∧ w ∈ (K : Set E)} =
      finrank ℝ (vectorSpan ℝ (G : Set E)) := by
    rw [h3]
    exact le_antisymm (natCard_edges_facet_le hX h4 hw hdeg hG hwG)
      (h3 ▸ finrank_le_natCard_edges_mem hR hwR)
  have hstar : ∀ K : Face (G : Set E), K.rank = finrank ℝ (vectorSpan ℝ (G : Set E)) →
      w ∈ (K : Set E) → ∃ (m : ℕ) (s : Affine.Simplex ℝ E m), (K : Set E) = s.closedInterior := by
    intro K hK hwK
    rw [h3] at hK
    have hKp : PolytopeSet (K : Set E) := K.isFaceOf.polytopeSet hR
    let K' : Face X := ⟨K, K.isFaceOf.trans G.isFaceOf⟩
    have hK' : K'.rank = 3 := hK ▸ Face.rank_eq_of_coe_eq (K := K') (L := K) rfl
    have hcard : (extremePoints ℝ (K : Set E)).ncard = 3 := htri K' hK' hwK
    have hdim := K.rank_eq_finrank_vectorSpan_add_one ⟨w, hwK⟩
    obtain ⟨s, -, hs⟩ := hKp.exists_affineSimplex_of_ncard_extremePoints_eq
      (by omega)
    exact ⟨_, s, hs.symm⟩
  have hst := isStacking_of_simple_vertex hR (by omega) hwR hsimple hstar
  have hdY := hst.finrank_vectorSpan_eq
  rw [h3] at hdY
  have hd2 : 2 ≤ finrank ℝ (vectorSpan ℝ (convexHull ℝ (extremePoints ℝ (G : Set E) \ {w}))) := by
    omega
  have hf0 := hst.ncard_extremePoints hd2
  have hf1 := hst.natCard_rank_eq 2
  have hdeg3 := hst.polytopeSet.finrank_mul_ncard_le_two_mul_natCard
  have hE := euler_three hR h3
  rw [hR.natCard_rank_eq_one, hθ] at hE
  rw [← hdY] at hf1 hdeg3
  norm_num [Nat.choose] at hf1
  omega

/-- **The forbidden nine theorem, face-vector form**: no polytope of dimension `4` has
`(f₀, f₁, f₃) = (9, 21, 9)`, hence none has face vector `(9, 21, 21, 9)` (`f₂ = f₁ - f₀ + f₃` is
not needed). The simple vertex `w` of `exists_simple_vertex_of_nine` has every facet through it a
simplex (8d), so `X` is a stacking of `Y = conv (V(X) \ {w})` (`isStacking_of_simple_vertex`), with
`f₀(Y) = 8` and `f₁(Y) = 21 - 4 = 17` (8e). Then `κ(Y) = 1` and `vertexSurplus Y = 3`, against
`signature_of_charge_eq_one`. -/
theorem not_fvector_nine (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (h0 : (extremePoints ℝ X).ncard = 9) (h1 : Nat.card {K : Face X // K.rank = 2} = 21)
    (h3 : Nat.card {K : Face X // K.rank = 4} = 9) : False := by
  obtain ⟨w, hw, hdeg, htri, hfac⟩ := exists_simple_vertex_of_nine hX h4 h0 h1 h3
  have hstar : ∀ G : Face X, G.rank = finrank ℝ (vectorSpan ℝ X) → w ∈ (G : Set E) →
      ∃ (m : ℕ) (s : Affine.Simplex ℝ E m), (G : Set E) = s.closedInterior := by
    intro G hG hwG
    rw [h4] at hG
    obtain ⟨h6, hθ⟩ := hfac G hG hwG
    have hn := ncard_extremePoints_facet_eq_four hX h4 hw hdeg htri hG hwG h6 hθ
    have hd := finrank_vectorSpan_facet_eq_three hG hwG
    obtain ⟨s, -, hs⟩ := (G.isFaceOf.polytopeSet hX).exists_affineSimplex_of_ncard_extremePoints_eq
      (by
        change (extremePoints ℝ (G : Set E)).ncard = finrank ℝ (vectorSpan ℝ (G : Set E)) + 1
        omega)
    exact ⟨_, s, hs.symm⟩
  have hst := isStacking_of_simple_vertex hX (by omega) hw (by rw [h4]; exact hdeg) hstar
  have hdY := hst.finrank_vectorSpan_eq
  rw [h4] at hdY
  have hf0 := hst.ncard_extremePoints (by omega)
  have hf1 := hst.natCard_rank_eq 2
  rw [← hdY] at hf1
  norm_num [Nat.choose] at hf1
  have hu : charge (convexHull ℝ (extremePoints ℝ X \ {w})) = 1 := by
    unfold charge
    omega
  have hs := signature_of_charge_eq_one hst.polytopeSet hdY.symm hu (by
    unfold vertexSurplus
    omega)
  unfold vertexSurplus at hs
  omega

/-- **The forbidden nine theorem, signature form**: no polytope of dimension `4` has
`(v, u, e) = (4, 3, 4)`, that is `vertexSurplus = 4`, `charge = 3` and `facetSurplus = 4`. These say
`(f₀, f₁, f₃) = (9, 21, 9)`, which `not_fvector_nine` excludes. -/
theorem not_signature_four_three_four (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) :
    ¬ (vertexSurplus X = 4 ∧ charge X = 3 ∧ facetSurplus X = 4) := by
  rintro ⟨hv, hu, he⟩
  unfold vertexSurplus at hv
  unfold charge at hu
  unfold facetSurplus at he
  exact hX.not_fvector_nine h4 (by omega) (by omega) (by omega)

end PolytopeSet

end KalaiD5
