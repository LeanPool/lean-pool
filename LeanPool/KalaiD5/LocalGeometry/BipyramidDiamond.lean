/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.LocalGeometry.BipyramidVertex
public import LeanPool.KalaiD5.Geometry.PolygonEdges
public import LeanPool.KalaiD5.Geometry.VertexStar

/-!
# The bipyramid diamond

Let `X` be a four-polytope and `p, q` vertices with label `(α, β) = (1, 2)` (bipyramid vertex
figures) whose equatorial neighbours, the neighbours `w` with edge defect `δ_{pw} = 1`, are
`{q, a, b}` and `{p, a, b}`. These are the hypotheses (D), taken in full by every
main theorem below; distinctness of `p, q, a, b` is a conclusion.
* `PolytopeSet.nodup_of_diamond`: `p, q, a, b` are distinct; `mem_extremePoints_of_diamond`: they
  are vertices of `X`.
* (a) `PolytopeSet.isEdge_of_diamond`: `[a, b]` is an edge, so all six pairs span edges.
* (b) `PolytopeSet.exists_triangle_of_diamond`: every three of the four points are the vertex set
  of a triangular 2-face.
* (c) `PolytopeSet.eq_of_diamond_subset`: a face containing all four points is `X`.

(a) and (b) use that a vertex of a polygon lies in exactly two edges (`natCard_polygon_edges_mem`).
Parts (d) and (e), the tetrahedral section and the barycentre, are in
`KalaiD5.LocalGeometry.BipyramidDiamondSection`.
-/

@[expose] public section

open Set Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}

namespace PolytopeSet

/-- A vertex of `X` lying in a face `T` is a vertex of `T`. -/
private theorem mem_extremePoints_face {T : Face X} {v : E} (hv : v ∈ extremePoints ℝ X)
    (hvT : v ∈ (T : Set E)) : v ∈ extremePoints ℝ (T : Set E) := by
  have h : extremePoints ℝ (T : Set E) = (T : Set E) ∩ extremePoints ℝ X :=
    T.isFaceOf.extremePoints_eq
  rw [h]
  exact ⟨hvT, hv⟩

/-- In a face `T` of rank `3` of a polytope `X`, at most two edges of `X` lying in `T` end at a
given vertex `v ∈ T` of `X`: a vertex of a polygon lies in exactly two of its edges. -/
private theorem ncard_le_two_of_rank_eq_three (hX : PolytopeSet X) (T : Face X)
    (hT : T.rank = 3) {v : E} (hv : v ∈ extremePoints ℝ X) (hvT : v ∈ (T : Set E)) {W : Set E}
    (hW : ∀ w ∈ W, IsEdge X v w ∧ w ∈ (T : Set E)) : W.ncard ≤ 2 := by
  have hTp : PolytopeSet (T : Set E) := T.isFaceOf.polytopeSet hX
  have h2 : finrank ℝ (vectorSpan ℝ (T : Set E)) = 2 := by
    have := Face.rank_eq_finrank_vectorSpan_add_one T ⟨v, hvT⟩
    omega
  have hvT' := mem_extremePoints_face hv hvT
  have hcard := hTp.natCard_polygon_edges_mem h2 hvT'
  rw [hTp.natCard_edges_mem_eq_ncard_isEdge hvT'] at hcard
  calc W.ncard ≤ {w | IsEdge (T : Set E) v w}.ncard :=
        Set.ncard_le_ncard (fun w hw ↦ (isEdge_face_iff T hvT (hW w hw).2).2 (hW w hw).1)
          (Set.finite_of_ncard_ne_zero (by omega))
    _ = 2 := hcard

section Diamond

variable {p q a b : E}

/-! ### Distinctness and edges -/

/-- The six inequalities behind `nodup_of_diamond`: `p ∉ {q, a, b}` since an edge has distinct
endpoints, and `q, a, b` are distinct since there are three equatorial neighbours. -/
private theorem ne_of_diamond (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (hp : p ∈ extremePoints ℝ X) (hlp : degreeExcess X p = 1 ∧ facetExcess X p = 2)
    (hEp : {w | IsEdge X p w ∧ edgeDefect X (segment ℝ p w) = 1} = {q, a, b}) :
    p ≠ q ∧ p ≠ a ∧ p ≠ b ∧ q ≠ a ∧ q ≠ b ∧ a ≠ b := by
  have h3 := hX.ncard_equatorial_eq_three h4 hp hlp.1 hlp.2
  rw [hEp] at h3
  have hpE : p ∉ ({q, a, b} : Set E) := fun h ↦ by
    rw [← hEp] at h
    exact (isEdge_iff_isFaceOf_segment.1 h.1).1 rfl
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hpE
  have hle : ∀ x y : E, ({x, y} : Set E).ncard ≤ 2 := fun x y ↦
    (Set.ncard_insert_le x {y}).trans (by rw [Set.ncard_singleton])
  refine ⟨hpE.1, hpE.2.1, hpE.2.2, ?_, ?_, ?_⟩
  · rintro rfl
    rw [Set.insert_idem] at h3
    have := hle q b
    omega
  · rintro rfl
    rw [Set.insert_comm, Set.pair_eq_singleton] at h3
    have := hle a q
    omega
  · rintro rfl
    rw [Set.pair_eq_singleton] at h3
    have := hle q a
    omega

/-- **The diamond lemma**, distinctness: under (D) the points `p, q, a, b` are pairwise distinct.
The hypotheses at `q` are not needed. -/
theorem nodup_of_diamond (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (hp : p ∈ extremePoints ℝ X) (_hq : q ∈ extremePoints ℝ X)
    (hlp : degreeExcess X p = 1 ∧ facetExcess X p = 2)
    (_hlq : degreeExcess X q = 1 ∧ facetExcess X q = 2)
    (hEp : {w | IsEdge X p w ∧ edgeDefect X (segment ℝ p w) = 1} = {q, a, b})
    (_hEq : {w | IsEdge X q w ∧ edgeDefect X (segment ℝ q w) = 1} = {p, a, b}) :
    [p, q, a, b].Nodup := by
  obtain ⟨hpq, hpa, hpb, hqa, hqb, hab⟩ := ne_of_diamond hX h4 hp hlp hEp
  simp [hpq, hpa, hpb, hqa, hqb, hab]

/-- Under the hypotheses of (D) at `p`, the members of `{p, q, a, b}` are vertices of `X`. -/
theorem mem_extremePoints_of_diamond (hp : p ∈ extremePoints ℝ X)
    (hq : q ∈ extremePoints ℝ X)
    (hEp : {w | IsEdge X p w ∧ edgeDefect X (segment ℝ p w) = 1} = {q, a, b}) {x : E}
    (hx : x ∈ ({p, q, a, b} : Set E)) : x ∈ extremePoints ℝ X := by
  have hpw : ∀ w ∈ ({q, a, b} : Set E), IsEdge X p w := fun w hw ↦ by
    rw [← hEp] at hw
    exact hw.1
  rcases hx with rfl | rfl | rfl | rfl
  · exact hp
  · exact hq
  · exact (hpw x (by simp)).mem_extremePoints_right
  · exact (hpw x (by simp)).mem_extremePoints_right

/-- **Part (a)**: under (D), `[a, b]` is an edge of `X`. Otherwise the 2-faces through
`[p, a] ∪ [p, b]` and through `[q, a] ∪ [q, b]` (`exists_twoFace_of_equatorial`) are equal
(`Face.eq_of_not_isEdge`), and this polygon contains the three edges `[p, q], [p, a], [p, b]` at
`p`. -/
theorem isEdge_of_diamond (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (hp : p ∈ extremePoints ℝ X) (hq : q ∈ extremePoints ℝ X)
    (hlp : degreeExcess X p = 1 ∧ facetExcess X p = 2)
    (hlq : degreeExcess X q = 1 ∧ facetExcess X q = 2)
    (hEp : {w | IsEdge X p w ∧ edgeDefect X (segment ℝ p w) = 1} = {q, a, b})
    (hEq : {w | IsEdge X q w ∧ edgeDefect X (segment ℝ q w) = 1} = {p, a, b}) :
    IsEdge X a b := by
  obtain ⟨-, -, -, -, -, hab⟩ := ne_of_diamond hX h4 hp hlp hEp
  have hEp' : ∀ w ∈ ({q, a, b} : Set E), IsEdge X p w ∧ edgeDefect X (segment ℝ p w) = 1 :=
    fun w hw ↦ by rw [← hEp] at hw; exact hw
  have hEq' : ∀ w ∈ ({p, a, b} : Set E), IsEdge X q w ∧ edgeDefect X (segment ℝ q w) = 1 :=
    fun w hw ↦ by rw [← hEq] at hw; exact hw
  have hV : ∀ x ∈ ({p, q, a, b} : Set E), x ∈ extremePoints ℝ X :=
    fun x hx ↦ mem_extremePoints_of_diamond hp hq hEp hx
  by_contra hnot
  obtain ⟨T, hT, hpaT, hpbT⟩ := hX.exists_twoFace_of_equatorial h4 hp hlp.1 hlp.2
    (hEp' a (by simp)) (hEp' b (by simp)) hab
  obtain ⟨T', hT', hqaT', hqbT'⟩ := hX.exists_twoFace_of_equatorial h4 hq hlq.1 hlq.2
    (hEq' a (by simp)) (hEq' b (by simp)) hab
  have haT := hpaT (right_mem_segment ℝ p a)
  have hbT := hpbT (right_mem_segment ℝ p b)
  have haT' := hqaT' (right_mem_segment ℝ q a)
  have hbT' := hqbT' (right_mem_segment ℝ q b)
  have hTT' : T = T' := Face.eq_of_not_isEdge hX hT hT'
    (mem_extremePoints_face (hV a (by simp)) haT) (mem_extremePoints_face (hV b (by simp)) hbT)
    (mem_extremePoints_face (hV a (by simp)) haT') (mem_extremePoints_face (hV b (by simp)) hbT')
    hab hnot
  have hqT : q ∈ (T : Set E) := hTT' ▸ hqaT' (left_mem_segment ℝ q a)
  have hW : ∀ w ∈ ({q, a, b} : Set E), IsEdge X p w ∧ w ∈ (T : Set E) := by
    rintro w (rfl | rfl | rfl)
    · exact ⟨(hEp' w (by simp)).1, hqT⟩
    · exact ⟨(hEp' w (by simp)).1, haT⟩
    · exact ⟨(hEp' w (by simp)).1, hbT⟩
  have hle := ncard_le_two_of_rank_eq_three hX T hT hp (hpaT (left_mem_segment ℝ p a)) hW
  rw [← hEp, hX.ncard_equatorial_eq_three h4 hp hlp.1 hlp.2] at hle
  omega

/-- Any two distinct members of `{p, q, a, b}` span an edge of `X`. -/
private theorem isEdge_of_mem_diamond
    (hEp : {w | IsEdge X p w ∧ edgeDefect X (segment ℝ p w) = 1} = {q, a, b})
    (hEq : {w | IsEdge X q w ∧ edgeDefect X (segment ℝ q w) = 1} = {p, a, b})
    (hab : IsEdge X a b) {u v : E} (hu : u ∈ ({p, q, a, b} : Set E))
    (hv : v ∈ ({p, q, a, b} : Set E)) (huv : u ≠ v) : IsEdge X u v := by
  have hpw : ∀ w ∈ ({q, a, b} : Set E), IsEdge X p w := fun w hw ↦ by
    rw [← hEp] at hw
    exact hw.1
  have hqw : ∀ w ∈ ({p, a, b} : Set E), IsEdge X q w := fun w hw ↦ by
    rw [← hEq] at hw
    exact hw.1
  simp only [mem_insert_iff, mem_singleton_iff] at hu hv
  rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl huv
    | exact hpw _ (by simp)
    | exact (hpw _ (by simp)).symm
    | exact hqw _ (by simp)
    | exact (hqw _ (by simp)).symm
    | exact hab
    | exact hab.symm

/-! ### Triangles -/

/-- Three of the four points `p, q, a, b` lie in a common face of rank `3`: for a triple
`{p, x, y}` the 2-face through `[p, x] ∪ [p, y]`, and for `{q, a, b}` the 2-face through
`[q, a] ∪ [q, b]` (`exists_twoFace_of_equatorial`). -/
private theorem exists_rank_eq_three_superset (hX : PolytopeSet X)
    (h4 : finrank ℝ (vectorSpan ℝ X) = 4) (hp : p ∈ extremePoints ℝ X)
    (hq : q ∈ extremePoints ℝ X) (hlp : degreeExcess X p = 1 ∧ facetExcess X p = 2)
    (hlq : degreeExcess X q = 1 ∧ facetExcess X q = 2)
    (hEp : {w | IsEdge X p w ∧ edgeDefect X (segment ℝ p w) = 1} = {q, a, b})
    (hEq : {w | IsEdge X q w ∧ edgeDefect X (segment ℝ q w) = 1} = {p, a, b}) {S : Set E}
    (hS : S ⊆ {p, q, a, b}) (hS3 : S.ncard = 3) :
    ∃ T : Face X, T.rank = 3 ∧ S ⊆ (T : Set E) := by
  by_cases hpS : p ∈ S
  · obtain ⟨x, y, hxy, hSxy⟩ : ∃ x y, x ≠ y ∧ S \ {p} = {x, y} := by
      refine Set.ncard_eq_two.1 ?_
      rw [Set.ncard_sdiff_singleton_of_mem hpS, hS3]
    have hE : ∀ z ∈ S \ {p}, IsEdge X p z ∧ edgeDefect X (segment ℝ p z) = 1 := fun z hz ↦ by
      have hz' : z ∈ ({q, a, b} : Set E) := (hS hz.1).resolve_left hz.2
      rw [← hEp] at hz'
      exact hz'
    obtain ⟨T, hT, hxT, hyT⟩ := hX.exists_twoFace_of_equatorial h4 hp hlp.1 hlp.2
      (hE x (hSxy ▸ by simp)) (hE y (hSxy ▸ by simp)) hxy
    refine ⟨T, hT, fun s hs ↦ ?_⟩
    by_cases hsp : s = p
    · exact hsp ▸ hxT (left_mem_segment ℝ p x)
    · have hs' : s ∈ S \ {p} := ⟨hs, hsp⟩
      rw [hSxy] at hs'
      rcases hs' with rfl | rfl
      · exact hxT (right_mem_segment ℝ p s)
      · exact hyT (right_mem_segment ℝ p s)
  · obtain ⟨-, -, -, -, -, hab⟩ := ne_of_diamond hX h4 hp hlp hEp
    have hE : ∀ z ∈ ({p, a, b} : Set E), IsEdge X q z ∧ edgeDefect X (segment ℝ q z) = 1 :=
      fun z hz ↦ by rw [← hEq] at hz; exact hz
    obtain ⟨T, hT, haT, hbT⟩ := hX.exists_twoFace_of_equatorial h4 hq hlq.1 hlq.2
      (hE a (by simp)) (hE b (by simp)) hab
    refine ⟨T, hT, fun s hs ↦ ?_⟩
    rcases (hS hs).resolve_left fun h ↦ hpS (h ▸ hs) with rfl | rfl | rfl
    · exact haT (left_mem_segment ℝ s a)
    · exact haT (right_mem_segment ℝ q s)
    · exact hbT (right_mem_segment ℝ q s)

/-- **Part (b)**: under (D), every three-element subset `S` of `{p, q, a, b}` is the
vertex set of a face of rank `3` (a triangular 2-face), namely `conv S`. A 2-face `T ⊇ S` exists
(`exists_twoFace_of_equatorial`); the three sides of `S` are edges of `X` by (a), hence of `T`,
and they are the two edges of `T` at each point of `S` (`natCard_polygon_edges_mem`). So no edge of
`T` leaves `S`, and since the edge graph of `T` is connected (`reflTransGen_isEdge`), `V(T) = S`. -/
theorem exists_triangle_of_diamond (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (hp : p ∈ extremePoints ℝ X) (hq : q ∈ extremePoints ℝ X)
    (hlp : degreeExcess X p = 1 ∧ facetExcess X p = 2)
    (hlq : degreeExcess X q = 1 ∧ facetExcess X q = 2)
    (hEp : {w | IsEdge X p w ∧ edgeDefect X (segment ℝ p w) = 1} = {q, a, b})
    (hEq : {w | IsEdge X q w ∧ edgeDefect X (segment ℝ q w) = 1} = {p, a, b}) {S : Set E}
    (hS : S ⊆ {p, q, a, b}) (hS3 : S.ncard = 3) :
    ∃ T : Face X, T.rank = 3 ∧ (T : Set E) = convexHull ℝ S ∧ extremePoints ℝ (T : Set E) = S := by
  obtain ⟨T, hT, hST⟩ := exists_rank_eq_three_superset hX h4 hp hq hlp hlq hEp hEq hS hS3
  have hab := isEdge_of_diamond hX h4 hp hq hlp hlq hEp hEq
  have hTp : PolytopeSet (T : Set E) := T.isFaceOf.polytopeSet hX
  have hV : ∀ s ∈ S, s ∈ extremePoints ℝ X :=
    fun s hs ↦ mem_extremePoints_of_diamond hp hq hEp (hS hs)
  -- every edge of `T` at a point of `S` ends in `S`
  have hstep : ∀ s ∈ S, ∀ v, IsEdge (T : Set E) s v → v ∈ S := by
    intro s hs v hsv
    by_contra hvS
    have hW : ∀ w ∈ insert v (S \ {s}), IsEdge X s w ∧ w ∈ (T : Set E) := by
      rintro w (rfl | ⟨hwS, hws⟩)
      · obtain ⟨hsT, hwT⟩ := hsv.mem_and_mem
        exact ⟨(isEdge_face_iff T hsT hwT).1 hsv, hwT⟩
      · exact ⟨isEdge_of_mem_diamond hEp hEq hab (hS hs) (hS hwS) (Ne.symm hws), hST hwS⟩
    have hle := ncard_le_two_of_rank_eq_three hX T hT (hV s hs) (hST hs) hW
    have hfin : (S \ {s}).Finite := ((toFinite _).subset hS).subset sdiff_subset
    rw [Set.ncard_insert_of_notMem (s := S \ {s}) (fun h ↦ hvS h.1) hfin,
      Set.ncard_sdiff_singleton_of_mem hs,
      hS3] at hle
    omega
  have hext : extremePoints ℝ (T : Set E) = S := by
    refine Subset.antisymm (fun v hv ↦ ?_) fun s hs ↦ mem_extremePoints_face (hV s hs) (hST hs)
    obtain ⟨s₀, hs₀⟩ := Set.nonempty_of_ncard_ne_zero (by omega : S.ncard ≠ 0)
    have hpath := hTp.reflTransGen_isEdge (mem_extremePoints_face (hV s₀ hs₀) (hST hs₀)) hv
    clear hv
    induction hpath with
    | refl => exact hs₀
    | tail _ hbc ih => exact hstep _ ih _ hbc
  exact ⟨T, hT, by rw [← hext, hTp.convexHull_extremePoints], hext⟩

/-- **Part (c)**: under (D), every face of `X` containing `p, q, a, b` is `X`
(`eq_of_equatorial_mem` at `p`). In particular no facet contains all four. The hypotheses at `q`
are not needed. -/
theorem eq_of_diamond_subset (hX : PolytopeSet X) (h4 : finrank ℝ (vectorSpan ℝ X) = 4)
    (hp : p ∈ extremePoints ℝ X) (_hq : q ∈ extremePoints ℝ X)
    (hlp : degreeExcess X p = 1 ∧ facetExcess X p = 2)
    (_hlq : degreeExcess X q = 1 ∧ facetExcess X q = 2)
    (hEp : {w | IsEdge X p w ∧ edgeDefect X (segment ℝ p w) = 1} = {q, a, b})
    (_hEq : {w | IsEdge X q w ∧ edgeDefect X (segment ℝ q w) = 1} = {p, a, b}) (K : Face X)
    (hK : {p, q, a, b} ⊆ (K : Set E)) : (K : Set E) = X := by
  obtain ⟨-, -, -, hqa, hqb, hab⟩ := ne_of_diamond hX h4 hp hlp hEp
  have hE : ∀ z ∈ ({q, a, b} : Set E), IsEdge X p z ∧ edgeDefect X (segment ℝ p z) = 1 :=
    fun z hz ↦ by rw [← hEp] at hz; exact hz
  exact hX.eq_of_equatorial_mem h4 hp hlp.1 hlp.2 (hE q (by simp)) (hE a (by simp))
    (hE b (by simp)) hqa hqb hab K (hK (by simp)) (hK (by simp)) (hK (by simp)) (hK (by simp))

end Diamond

end PolytopeSet

end KalaiD5
