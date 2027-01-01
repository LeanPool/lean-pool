/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.SmallFacets
public import LeanPool.KalaiD5.Geometry.PolygonEdges
public import LeanPool.KalaiD5.Counting.DegreeBounds

/-!
# Square pyramids: the base, the apex and the degrees (Step 0 of the apex argument)

A three-polytope `K` with five vertices and five `2`-faces (a square pyramid) has exactly eight
edges (`five_vertex_counts`), hence a unique square base `B` (`exists_unique_square_of_eight`).
* `PolytopeSet.exists_squarePyramid_base`: the base `B`, the apex `a`, `V K \ B = {a}`, the apex
  lies in every `2`-face other than `B`, the apex has degree `4`, and the base vertices have degree
  `3` in `K` and degree `2` in `B`. All degrees are counts of actual faces of rank `2`.
* `PolytopeSet.not_isEdge_of_ncard_eq_four`: in a quadrilateral no three vertices form a path
  `x - y - z` closed by the edge `x - z`, because every vertex of a polygon has exactly two
  neighbours.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace PolytopeSet

/-- **Step 0 of the square-pyramid apex argument** ((0a)-(0d)): a three-polytope `K` with
five vertices and five `2`-faces has a square base `B` (a `2`-face with four vertices) and an apex
`a`, the unique vertex outside `B`. The apex lies in every other `2`-face, it lies in four edges,
and each vertex of `B` lies in three edges of `K` and two edges of `B`. -/
theorem exists_squarePyramid_base {K : Set E} (hK : PolytopeSet K)
    (h3 : finrank ℝ (vectorSpan ℝ K) = 3) (h5 : (extremePoints ℝ K).ncard = 5)
    (hf5 : Nat.card {L : Face K // L.rank = 3} = 5) :
    ∃ (B : Face K) (a : E), B.rank = 3 ∧ (extremePoints ℝ (B : Set E)).ncard = 4 ∧
      extremePoints ℝ K \ (B : Set E) = {a} ∧
      (∀ L : Face K, L.rank = 3 → L ≠ B → a ∈ (L : Set E)) ∧
      Nat.card {L : Face K // L.rank = 2 ∧ a ∈ (L : Set E)} = 4 ∧
      ∀ b ∈ extremePoints ℝ (B : Set E),
        Nat.card {L : Face K // L.rank = 2 ∧ b ∈ (L : Set E)} = 3 ∧
          Nat.card {L : Face (B : Set E) // L.rank = 2 ∧ b ∈ (L : Set E)} = 2 := by
  classical
  have hdeg := (five_vertex_counts hK h3 h5).2.1
  have h8 : Nat.card {L : Face K // L.rank = 2} = 8 := by
    rcases (five_vertex_counts hK h3 h5).1 with ⟨h, -⟩ | ⟨-, h⟩ <;> omega
  obtain ⟨B, ⟨hB3, hB4⟩, -⟩ := exists_unique_square_of_eight hK h3 h5 h8
  have hBpoly : PolytopeSet (B : Set E) := B.isFaceOf.polytopeSet hK
  have hVB : extremePoints ℝ (B : Set E) = (B : Set E) ∩ extremePoints ℝ K :=
    B.isFaceOf.extremePoints_eq
  obtain ⟨a, ha⟩ : ∃ a, extremePoints ℝ K \ extremePoints ℝ (B : Set E) = {a} := by
    rw [← Set.ncard_eq_one, Set.ncard_sdiff (hVB ▸ inter_subset_right)
      hBpoly.extremePoints_finite, h5, hB4]
  have haK : a ∈ extremePoints ℝ K ∧ a ∉ extremePoints ℝ (B : Set E) := by
    have : a ∈ extremePoints ℝ K \ extremePoints ℝ (B : Set E) := ha ▸ Set.mem_singleton a
    exact this
  have haB : a ∉ (B : Set E) := fun h ↦ haK.2 (hVB ▸ ⟨h, haK.1⟩)
  have hKB : extremePoints ℝ K \ (B : Set E) = {a} := by
    rw [← ha]
    ext x
    simp only [mem_sdiff, hVB, mem_inter_iff, not_and]
    exact ⟨fun h ↦ ⟨h.1, fun h' _ ↦ h.2 h'⟩, fun h ↦ ⟨h.1, fun h' ↦ h.2 h' h.1⟩⟩
  have h8' := fun w (hw : w ∈ extremePoints ℝ K) ↦
    natCard_edges_mem_eq_three_iff_mem_square hK h3 h5 h8 hB3 hB4 hw
  have hB2 : finrank ℝ (vectorSpan ℝ (B : Set E)) = 2 :=
    B.finrank_vectorSpan_of_rank_eq_add_one hB3
  refine ⟨B, a, hB3, hB4, hKB, fun L hL hLB ↦ ?_, ?_, fun b hb ↦ ?_⟩
  · by_contra haL
    have hLpoly : PolytopeSet (L : Set E) := L.isFaceOf.polytopeSet hK
    have hsub : (L : Set E) ⊆ B := by
      rw [← hLpoly.convexHull_extremePoints]
      refine convexHull_min (fun x hx ↦ ?_) B.isFaceOf.convex
      have hx' : x ∈ (L : Set E) ∩ extremePoints ℝ K := L.isFaceOf.extremePoints_eq ▸ hx
      by_contra hxB
      have : x ∈ extremePoints ℝ K \ (B : Set E) := ⟨hx'.2, hxB⟩
      rw [hKB] at this
      exact haL (by rw [← mem_singleton_iff.1 this]; exact hx'.1)
    have hlt : L < B := lt_of_le_of_ne (show L ≤ B from hsub) hLB
    exact absurd (Face.rank_strictMono hK hlt) (by omega)
  · rcases hdeg a haK.1 with h | h
    · exact absurd ((h8' a haK.1).1 h) haB
    · exact h
  · have hb' : b ∈ (B : Set E) ∩ extremePoints ℝ K := hVB ▸ hb
    exact ⟨(h8' b hb'.2).2 hb'.1, hBpoly.natCard_polygon_edges_mem hB2 hb⟩

/-- **Step (0e) of the square-pyramid apex argument**: in a quadrilateral `B`, if `x - y` and `y -
z` are edges for
three distinct vertices `x, y, z`, then `x - z` is not an edge. Every vertex of a polygon has
exactly two neighbours, and the fourth vertex has a neighbour among `x, y, z`; if `x - z` were an
edge, that neighbour would have three distinct neighbours. -/
theorem not_isEdge_of_ncard_eq_four {B : Set E} (hB : PolytopeSet B)
    (h2 : finrank ℝ (vectorSpan ℝ B) = 2) (hB4 : (extremePoints ℝ B).ncard = 4) {x y z : E}
    (hx : x ∈ extremePoints ℝ B) (hy : y ∈ extremePoints ℝ B) (hz : z ∈ extremePoints ℝ B)
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) (hexy : IsEdge B x y) (heyz : IsEdge B y z) :
    ¬ IsEdge B x z := by
  classical
  intro hexz
  -- every vertex has exactly two neighbours
  have hN : ∀ v ∈ extremePoints ℝ B, {u | IsEdge B v u}.ncard = 2 := fun v hv ↦ by
    rw [← natCard_edges_mem_eq_ncard_isEdge hB hv]
    exact hB.natCard_polygon_edges_mem h2 hv
  -- three distinct neighbours are impossible
  have hno : ∀ v ∈ extremePoints ℝ B, ∀ p q r, IsEdge B v p → IsEdge B v q → IsEdge B v r →
      p ≠ q → q ≠ r → p ≠ r → False := fun v hv p q r hp hq hr hpq hqr hpr ↦ by
    have hfin : {u | IsEdge B v u}.Finite := Set.finite_of_ncard_pos (by rw [hN v hv]; norm_num)
    have := (Set.two_lt_ncard hfin).2 ⟨p, hp, q, hq, r, hr, hpq, hpr, hqr⟩
    rw [hN v hv] at this
    omega
  have hxyz : ({x, y, z} : Set E) ⊆ extremePoints ℝ B := by
    intro u hu
    rcases hu with rfl | rfl | rfl <;> assumption
  have h3 : ({x, y, z} : Set E).ncard = 3 := by
    rw [Set.ncard_eq_three]; exact ⟨x, y, z, hxy, hxz, hyz, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, extremePoints ℝ B \ {x, y, z} = {w} := by
    rw [← Set.ncard_eq_one, Set.ncard_sdiff hxyz (Set.toFinite _), hB4, h3]
  have hwB : w ∈ extremePoints ℝ B \ {x, y, z} := hw ▸ Set.mem_singleton w
  -- the fourth vertex has a neighbour, which lies in `{x, y, z}`
  have hne : {u | IsEdge B w u}.Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by rw [hN w hwB.1]; norm_num)
  obtain ⟨u, hu⟩ := hne
  have huB : u ∈ extremePoints ℝ B := by
    obtain ⟨-, hf⟩ := isEdge_iff_isFaceOf_segment.1 hu
    have : u ∈ extremePoints ℝ (segment ℝ w u) := by
      rw [extremePoints_segment]; exact mem_insert_of_mem _ rfl
    exact (hf.extremePoints_eq ▸ this : u ∈ segment ℝ w u ∩ extremePoints ℝ B).2
  have huw : u ≠ w := (isEdge_iff_isFaceOf_segment.1 hu).1.symm
  have huxyz : u ∈ ({x, y, z} : Set E) := by
    by_contra h
    have : u ∈ extremePoints ℝ B \ {x, y, z} := ⟨huB, h⟩
    rw [hw] at this
    exact huw (mem_singleton_iff.1 this)
  have hxw : x ≠ w := fun h ↦ hwB.2 (by simp [← h])
  have hyw : y ≠ w := fun h ↦ hwB.2 (by simp [← h])
  have hzw : z ≠ w := fun h ↦ hwB.2 (by simp [← h])
  have huw' : IsEdge B u w := hu.symm
  rcases huxyz with h | h | h
  · rw [h] at huw'
    exact hno x hx y z w hexy hexz huw' hyz hzw hyw
  · rw [h] at huw'
    exact hno y hy x z w hexy.symm heyz huw' hxz hzw hxw
  · rw [h] at huw'
    exact hno z hz x y w hexz.symm heyz.symm huw' hxy hyw hxw

end PolytopeSet

end KalaiD5
