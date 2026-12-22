/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Rigidity.Skeleton

/-!
# Fan diagonals determine their 2-face; induced frameworks

* `Face.coe_subset_of_not_isEdge`: a face of a polytope containing two vertices `x ≠ y` of a
  2-face `C` that do not span an edge contains `C`.
* `Face.eq_of_not_isEdge`: two 2-faces sharing such a pair are equal, i.e. `D_C ∩ D_C' = ∅`.
* `twoSkeleton_restrict`: `B_F = B_P ∩ binom(F, 2)` for the induced apex choice.
* `twoSkeleton_restrict_inter`: `B_F ∩ B_G = B_{F ∩ G}`.

That no fan diagonal is the vertex pair of an edge holds by definition: it is the clause
`¬ IsEdge P x y` of `twoSkeleton`.
-/

@[expose] public section

open Set

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

namespace Face

/-- A face `F` of a polytope `P` containing two distinct vertices
`x, y` of a 2-face `C` of `P` such that `[x, y]` is not an edge of `P` contains `C`. -/
theorem coe_subset_of_not_isEdge {P : Set E} (hP : PolytopeSet P) (C : Face P) (hC : C.rank = 3)
    {x y : E} (hx : x ∈ Set.extremePoints ℝ (C : Set E))
    (hy : y ∈ Set.extremePoints ℝ (C : Set E)) (hxy : x ≠ y) (hnot : ¬ IsEdge P x y) {F : Set E}
    (hF : IsFaceOf F P) (hxF : x ∈ F) (hyF : y ∈ F) : (C : Set E) ⊆ F := by
  have hCpoly : PolytopeSet (C : Set E) := C.isFaceOf.polytopeSet hP
  have hFC : IsFaceOf (F ∩ (C : Set E)) P := hF.inter C.isFaceOf
  let D : Face (C : Set E) := ⟨F ∩ C, hFC.of_subset C.isFaceOf inter_subset_right⟩
  have hxD : x ∈ (D : Set E) := ⟨hxF, hx.1⟩
  have hyD : y ∈ (D : Set E) := ⟨hyF, hy.1⟩
  have hCne : (C : Set E).Nonempty := ⟨x, hx.1⟩
  have hCrank : C.rank = Module.finrank ℝ (vectorSpan ℝ (C : Set E)) + 1 :=
    rank_eq_finrank_vectorSpan_add_one C hCne
  have hle : D.rank ≤ 3 := by
    have := rank_le hCpoly D
    omega
  have hxe : x ∈ Set.extremePoints ℝ (D : Set E) :=
    inter_extremePoints_subset_extremePoints_of_subset
      (show (D : Set E) ⊆ C from inter_subset_right) ⟨hxD, hx⟩
  have hye : y ∈ Set.extremePoints ℝ (D : Set E) :=
    inter_extremePoints_subset_extremePoints_of_subset
      (show (D : Set E) ⊆ C from inter_subset_right) ⟨hyD, hy⟩
  have hD3 : D.rank = 3 := by
    have h0 : D.rank ≠ 0 := fun h ↦ by
      rw [rank_eq_zero_iff] at h
      rw [h] at hxD
      exact hxD
    have h1 : D.rank ≠ 1 := fun h ↦ by
      obtain ⟨v, -, hv⟩ := (rank_eq_one_iff hCpoly D).1 h
      rw [hv, mem_singleton_iff] at hxD hyD
      exact hxy (hxD.trans hyD.symm)
    have h2 : D.rank ≠ 2 := fun h ↦ by
      obtain ⟨v, -, w, -, -, hvw⟩ := (rank_eq_two_iff hCpoly D).1 h
      have hxe' := hxe
      have hye' := hye
      rw [hvw, extremePoints_segment] at hxe' hye'
      have hseg : (D : Set E) = segment ℝ x y := by
        rw [hvw]
        rcases hxe' with rfl | rfl <;> rcases hye' with rfl | rfl
        · exact absurd rfl hxy
        · rfl
        · exact segment_symm ℝ _ _
        · exact absurd rfl hxy
      exact hnot (isEdge_iff_isFaceOf_segment.2 ⟨hxy, hseg ▸ hFC⟩)
    omega
  have hDC : (D : Set E) = C :=
    (coe_eq_iff_rank_eq hCpoly hCne D).2 (by omega)
  intro z hz
  rw [← hDC] at hz
  exact hz.1

/-- Two 2-faces of a polytope sharing two distinct vertices that do not span an edge are equal
(the diagonal-smallest-face lemma: `D_C ∩ D_C' = ∅` for distinct 2-faces). -/
theorem eq_of_not_isEdge {P : Set E} (hP : PolytopeSet P) {C C' : Face P} (hC : C.rank = 3)
    (hC' : C'.rank = 3) {x y : E} (hx : x ∈ Set.extremePoints ℝ (C : Set E))
    (hy : y ∈ Set.extremePoints ℝ (C : Set E)) (hx' : x ∈ Set.extremePoints ℝ (C' : Set E))
    (hy' : y ∈ Set.extremePoints ℝ (C' : Set E)) (hxy : x ≠ y) (hnot : ¬ IsEdge P x y) :
    C = C' :=
  le_antisymm
    (coe_subset_of_not_isEdge hP C hC hx hy hxy hnot C'.isFaceOf hx'.1 hy'.1)
    (coe_subset_of_not_isEdge hP C' hC' hx' hy' hxy hnot C.isFaceOf hx.1 hy.1)

end Face

/-- For `x, y ∈ F`, `[x, y]` is an edge of the face `F` iff it is an edge of `P`. -/
theorem isEdge_face_iff {P : Set E} (F : Face P) {x y : E} (hx : x ∈ (F : Set E))
    (hy : y ∈ (F : Set E)) : IsEdge (F : Set E) x y ↔ IsEdge P x y := by
  rw [isEdge_iff_isFaceOf_segment, isEdge_iff_isFaceOf_segment]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ h.trans F.isFaceOf, fun h ↦ ?_⟩
  exact h.of_subset F.isFaceOf (F.isFaceOf.convex.segment_subset hx hy)

/-- Both endpoints of an edge of `P` lie in `P`. -/
theorem IsEdge.mem_and_mem {P : Set E} {x y : E} (h : IsEdge P x y) :
    x ∈ P ∧ y ∈ P := by
  obtain ⟨-, hf⟩ := isEdge_iff_isFaceOf_segment.1 h
  exact ⟨hf.isExtreme.subset (left_mem_segment ℝ x y),
    hf.isExtreme.subset (right_mem_segment ℝ x y)⟩

/-- With the induced apex choice, `B_F` consists of the bars of `B_P`
with both endpoints in `F`. -/
theorem twoSkeleton_restrict {P : Set E} (hP : PolytopeSet P) (a : ApexChoice P) (F : Face P) :
    twoSkeleton (F : Set E) (a.restrict F) =
      twoSkeleton P a ∩ {e | ∀ z ∈ e, z ∈ (F : Set E)} := by
  ext e
  constructor
  · rintro ⟨x, y, rfl, h | ⟨C', hC', hxa, hy, hyx, hnot⟩⟩
    · obtain ⟨hxF, hyF⟩ := h.mem_and_mem
      refine ⟨⟨x, y, rfl, Or.inl ((isEdge_face_iff F hxF hyF).1 h)⟩, ?_⟩
      intro z hz
      rw [Sym2.mem_iff] at hz
      rcases hz with rfl | rfl <;> assumption
    · have hxC := a.apex_mem (F.ofFace C') hC'
      change x = a.apex (F.ofFace C') at hxa
      rw [← hxa] at hxC
      have hxF : x ∈ (F : Set E) := C'.isFaceOf.isExtreme.subset hxC.1
      have hyF : y ∈ (F : Set E) := C'.isFaceOf.isExtreme.subset hy.1
      refine ⟨⟨x, y, rfl, Or.inr ⟨F.ofFace C', hC', hxa, hy, hyx,
        fun h ↦ hnot ((isEdge_face_iff F hxF hyF).2 h)⟩⟩, ?_⟩
      intro z hz
      rw [Sym2.mem_iff] at hz
      rcases hz with rfl | rfl <;> assumption
  · rintro ⟨⟨x, y, rfl, h | ⟨C, hC, hxa, hy, hyx, hnot⟩⟩, hF⟩
    · have hxF := hF x (Sym2.mem_mk_left x y)
      have hyF := hF y (Sym2.mem_mk_right x y)
      exact ⟨x, y, rfl, Or.inl ((isEdge_face_iff F hxF hyF).2 h)⟩
    · have hxF := hF x (Sym2.mem_mk_left x y)
      have hyF := hF y (Sym2.mem_mk_right x y)
      have hxC : x ∈ Set.extremePoints ℝ (C : Set E) := hxa ▸ a.apex_mem C hC
      have hCF : (C : Set E) ⊆ F :=
        Face.coe_subset_of_not_isEdge hP C hC hxC hy hyx.symm hnot F.isFaceOf hxF hyF
      let C' : Face (F : Set E) := ⟨C, C.isFaceOf.of_subset F.isFaceOf hCF⟩
      have hCC' : F.ofFace C' = C := SetLike.ext' rfl
      refine ⟨x, y, rfl, Or.inr ⟨C', hC, ?_, hy, hyx,
        fun h ↦ hnot ((isEdge_face_iff F hxF hyF).1 h)⟩⟩
      change x = a.apex (F.ofFace C')
      rw [hCC']
      exact hxa

/-- The induced-framework lemma, "consequently" clause: `B_F ∩ B_G = B_{F ∩ G}`, for faces `F, G, H`
of `P` with `H = F ∩ G`. -/
theorem twoSkeleton_restrict_inter {P : Set E} (hP : PolytopeSet P) (a : ApexChoice P)
    (F G H : Face P) (hH : (H : Set E) = (F : Set E) ∩ (G : Set E)) :
    twoSkeleton (F : Set E) (a.restrict F) ∩ twoSkeleton (G : Set E) (a.restrict G) =
      twoSkeleton (H : Set E) (a.restrict H) := by
  rw [twoSkeleton_restrict hP a F, twoSkeleton_restrict hP a G, twoSkeleton_restrict hP a H, hH]
  ext e
  simp only [mem_inter_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hF1, hF2⟩, hG1, hG2⟩
    exact ⟨hF1, fun z hz ↦ ⟨hF2 z hz, hG2 z hz⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, fun z hz ↦ (h2 z hz).1⟩, h1, fun z hz ↦ (h2 z hz).2⟩

end KalaiD5
