/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.FaceStructure
public import LeanPool.KalaiD5.Geometry.VertexStar

/-!
# Edges leaving a face, apex edges, and faces of a pyramid-like 3-polytope

Let `K` be a polytope and `G ≠ K` a face of `K`.
* (a) `PolytopeSet.exists_isEdge_notMem_of_mem`: every vertex of `G` is adjacent in `K` to a vertex
  of `K` outside `G`. A functional `φ` exposing `G` (`IsFaceOf.exists_eq_argmax`) has a vertex
  below its maximum (else `K = conv V(K) ⊆ G`), and the neighbour step
  `PolytopeSet.exists_isEdge_lt` for `-φ` gives the neighbour. No dimension hypothesis.
* (b) `PolytopeSet.isEdge_of_diff_eq_singleton`: if `x` is the only vertex of `K` outside `G`, then
  `[x, w]` is an edge for every vertex `w` of `G`.
* (c) `PolytopeSet.ncard_extremePoints_le_three_of_diff_eq_singleton`: if moreover `dim K = 3` and
  `G` has rank `3`, every face `L ≠ K, G` has at most three vertices: `L ∩ G` is a face of `K` in
  `G`, other than `G`, so of rank at most `2`, and `V(L) ⊆ V(L ∩ G) ∪ {x}`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {K : Set E}

namespace PolytopeSet

/-- A nonempty face `G` of a polytope `K` is the level set `{φ = m}` of a functional with `φ ≤ m`
on `K`. -/
private theorem exists_dual_le_mem_iff (hK : PolytopeSet K) {G : Face K}
    (hne : (G : Set E).Nonempty) :
    ∃ (φ : Dual ℝ E) (m : ℝ), (∀ z ∈ K, φ z ≤ m) ∧ ∀ z ∈ K, (z ∈ (G : Set E) ↔ φ z = m) := by
  obtain ⟨ψ, hψ⟩ := IsFaceOf.exists_eq_argmax hK G.isFaceOf hne
  have hmem : ∀ z, z ∈ (G : Set E) ↔ z ∈ K ∧ ∀ w ∈ K, ψ w ≤ ψ z := fun z ↦ by
    change z ∈ G.carrier ↔ _
    rw [hψ]
    rfl
  obtain ⟨r, hr⟩ := hne
  obtain ⟨hrK, hrmax⟩ := (hmem r).1 hr
  refine ⟨ψ, ψ r, hrmax, fun z hz ↦ ⟨fun hzG ↦ ?_, fun h ↦ (hmem z).2 ⟨hz, fun w hw ↦ ?_⟩⟩⟩
  · exact le_antisymm (hrmax z hz) (((hmem z).1 hzG).2 r hrK)
  · rw [h]
    exact hrmax w hw

/-- A vertex of a face `G` of `K` is a vertex of `K` lying in `G`. -/
private theorem mem_extremePoints_face {G : Face K} {w : E} :
    w ∈ extremePoints ℝ (G : Set E) ↔ w ∈ (G : Set E) ∧ w ∈ extremePoints ℝ K := by
  have h : extremePoints ℝ (G : Set E) = (G : Set E) ∩ extremePoints ℝ K :=
    G.isFaceOf.extremePoints_eq
  rw [h]
  rfl

/-- A face of rank at most `2` of a polytope has at most two vertices. -/
private theorem ncard_extremePoints_le_two (hK : PolytopeSet K) (L : Face K) (hL : L.rank ≤ 2) :
    (extremePoints ℝ (L : Set E)).ncard ≤ 2 := by
  rcases (show L.rank = 0 ∨ L.rank = 1 ∨ L.rank = 2 by omega) with h | h | h
  · rw [(Face.rank_eq_zero_iff L).1 h, extremePoints_empty, ncard_empty]
    omega
  · obtain ⟨v, -, hv⟩ := (Face.rank_eq_one_iff hK L).1 h
    rw [hv, extremePoints_singleton, ncard_singleton]
    omega
  · obtain ⟨v, -, w, -, -, hvw⟩ := (Face.rank_eq_two_iff hK L).1 h
    rw [hvw, extremePoints_segment]
    exact (ncard_insert_le _ _).trans (by rw [ncard_singleton])

/-- Every vertex `w` of a face `G ≠ K` of a polytope `K` is adjacent in
`K` to a vertex of `K` outside `G`. By the neighbour step `exists_isEdge_lt` for `-φ`, where
`φ` exposes `G` (`IsFaceOf.exists_eq_argmax`). -/
theorem exists_isEdge_notMem_of_mem (hK : PolytopeSet K) (G : Face K) (hGK : (G : Set E) ≠ K)
    {w : E} (hw : w ∈ extremePoints ℝ (G : Set E)) :
    ∃ w' ∈ extremePoints ℝ K, w' ∉ (G : Set E) ∧ IsEdge K w w' := by
  obtain ⟨hwG, hwK⟩ := mem_extremePoints_face.1 hw
  obtain ⟨φ, m, hle, hiff⟩ := exists_dual_le_mem_iff hK ⟨w, hwG⟩
  have hwm : φ w = m := (hiff w (extremePoints_subset hwK)).1 hwG
  -- some vertex of `K` lies strictly below the maximum, else `K = conv V(K) ⊆ G`
  obtain ⟨y, hyK, hym⟩ : ∃ y ∈ extremePoints ℝ K, φ y < m := by
    by_contra! hall
    refine hGK (subset_antisymm G.isFaceOf.isExtreme.subset ?_)
    refine hK.convexHull_extremePoints.symm.subset.trans
      (convexHull_min (fun v hv ↦ ?_) G.isFaceOf.convex)
    exact (hiff v (extremePoints_subset hv)).2
      (le_antisymm (hle v (extremePoints_subset hv)) (hall v hv))
  obtain ⟨w', hww', hlt⟩ := exists_isEdge_lt hK hwK (-φ) hyK (by
    rw [LinearMap.neg_apply, LinearMap.neg_apply, neg_lt_neg_iff, hwm]
    exact hym)
  have hw'K := hww'.mem_extremePoints_right
  refine ⟨w', hw'K, fun hw'G ↦ ?_, hww'⟩
  rw [LinearMap.neg_apply, LinearMap.neg_apply, hwm,
    (hiff w' (extremePoints_subset hw'K)).1 hw'G] at hlt
  exact lt_irrefl _ hlt

/-- If `x` is the only vertex of the polytope `K` outside a face `G`, then
`[x, w]` is an edge of `K` for every vertex `w` of `G`. From (a), as the neighbour outside `G` is
`x`. If `G = K` there is no vertex outside `G`, so the hypothesis excludes it. -/
theorem isEdge_of_diff_eq_singleton (hK : PolytopeSet K) (G : Face K) {x : E}
    (hx : extremePoints ℝ K \ (G : Set E) = {x}) {w : E}
    (hw : w ∈ extremePoints ℝ (G : Set E)) : IsEdge K x w := by
  have hGK : (G : Set E) ≠ K := fun h ↦ by
    have hxK : x ∈ extremePoints ℝ K \ (G : Set E) := by rw [hx]; rfl
    exact hxK.2 (by rw [h]; exact extremePoints_subset hxK.1)
  obtain ⟨w', hw'K, hw'G, hedge⟩ := exists_isEdge_notMem_of_mem hK G hGK hw
  have : w' ∈ extremePoints ℝ K \ (G : Set E) := ⟨hw'K, hw'G⟩
  rw [hx, mem_singleton_iff] at this
  exact this ▸ hedge.symm

/-- Let `K` be a polytope of dimension `3`, `G` a face of rank `3`, and
`x` the only vertex of `K` outside `G`. Then every face `L` of `K` other than `K` and `G` has at
most three vertices. For `rank L ≤ 2` this follows from the rank-at-most-two vertex bound;
otherwise `rank L = 3`, `L ∩ G` is a face of `K` in `G` and not `G` (the ranks being equal), so it
has rank at most `2` and at most two vertices, and `V(L) ⊆ V(L ∩ G) ∪ {x}`. -/
theorem ncard_extremePoints_le_three_of_diff_eq_singleton (hK : PolytopeSet K)
    (h3 : finrank ℝ (vectorSpan ℝ K) = 3) {G : Face K} (hG : G.rank = 3) {x : E}
    (hx : extremePoints ℝ K \ (G : Set E) = {x}) (L : Face K) (hLK : (L : Set E) ≠ K)
    (hLG : L ≠ G) : (extremePoints ℝ (L : Set E)).ncard ≤ 3 := by
  by_cases hL2 : L.rank ≤ 2
  · exact (ncard_extremePoints_le_two hK L hL2).trans (by omega)
  have hKne : K.Nonempty := by
    obtain ⟨v, hv⟩ := G.nonempty_of_rank_eq_add_one (k := 2) hG
    exact ⟨v, G.isFaceOf.isExtreme.subset hv⟩
  have hL3 : L.rank = 3 := by
    have h1 := Face.rank_le hK L
    have h2 := (Face.coe_eq_iff_rank_eq hK hKne L).not.1 hLK
    omega
  -- `L ∩ G` as a face of `K`, of rank below `3`
  let M : Face K := ⟨(L : Set E) ∩ G, L.isFaceOf.inter G.isFaceOf⟩
  have hMG : M < G := lt_of_le_of_ne (fun _ h ↦ h.2) fun h ↦ hLG <| by
    have hGL : G ≤ L := fun z hz ↦ by
      have : z ∈ (M : Set E) := by rw [h]; exact hz
      exact this.1
    exact (hGL.lt_or_eq.resolve_left fun hlt ↦ by
      have := Face.rank_strictMono hK hlt; omega).symm
  have hM2 : M.rank ≤ 2 := by
    have := Face.rank_strictMono hK hMG; omega
  have hVM : extremePoints ℝ (L : Set E) ⊆ extremePoints ℝ (M : Set E) ∪ {x} := fun v hv ↦ by
    obtain ⟨hvL, hvK⟩ := mem_extremePoints_face.1 hv
    by_cases hvG : v ∈ (G : Set E)
    · left
      exact (L.isFaceOf.extremePoints_inter G.isFaceOf).symm ▸
        ⟨hv, mem_extremePoints_face.2 ⟨hvG, hvK⟩⟩
    · right
      have : v ∈ extremePoints ℝ K \ (G : Set E) := ⟨hvK, hvG⟩
      rwa [hx] at this
  have hfin : (extremePoints ℝ (M : Set E)).Finite :=
    ((M.isFaceOf.polytopeSet hK).extremePoints_finite)
  calc (extremePoints ℝ (L : Set E)).ncard
      ≤ (extremePoints ℝ (M : Set E) ∪ {x}).ncard :=
        ncard_le_ncard hVM (hfin.union (finite_singleton x))
    _ ≤ (extremePoints ℝ (M : Set E)).ncard + ({x} : Set E).ncard := ncard_union_le _ _
    _ ≤ 3 := by rw [ncard_singleton]; have := ncard_extremePoints_le_two hK M hM2; omega

end PolytopeSet

end KalaiD5
